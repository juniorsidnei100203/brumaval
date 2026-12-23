// Brumaval — servidor de arquivo único (plano B), versão anti-lag preparada localmente.
// Anti-lag: passo 170ms, broadcast coalescido em 10ms, ack/reconciliação no cliente.
// HTML, CSS, JS do cliente e mapa embutidos neste arquivo.
// Só precisa de package.json ao lado (dependência ws). HTTP + WebSocket em /ws.

// Mapa compartilhado entre servidor (Node) e navegador.
// Tiles: . grama, : caminho, # cerca/parede, H casa, T árvore, ~ água, G portão, V chão da vila
const LARGURA = 40;
const ALTURA = 30;
const MUNDO_ID = 'mundo-1';
const SPAWN = { x: 5, y: 14 };

function criarMapa() {
  const g = Array.from({ length: ALTURA }, () => Array(LARGURA).fill('.'));

  // Lago 6x5 no alto à direita.
  for (let y = 2; y < 7; y++) for (let x = 32; x < 38; x++) g[y][x] = '~';

  // Vila do Lampião: 12x10 no canto esquerdo (x 0..11, y 10..19), cercada.
  for (let y = 10; y < 20; y++) {
    for (let x = 0; x < 12; x++) {
      const borda = x === 0 || x === 11 || y === 10 || y === 19;
      g[y][x] = borda ? '#' : 'V';
    }
  }
  // Portão de 2 tiles na cerca leste.
  g[14][11] = 'G';
  g[15][11] = 'G';
  // Casas (blocos 3x2) e barraca.
  for (const [hx, hy] of [[2, 11], [7, 11], [2, 16]]) {
    for (let y = hy; y < hy + 2; y++) for (let x = hx; x < hx + 3; x++) g[y][x] = 'H';
  }
  // Caminho da vila até o bosque, 2 tiles de altura.
  for (let x = 12; x < 30; x++) { g[14][x] = ':'; g[15][x] = ':'; }
  for (let y = 7; y < 15; y++) { g[y][28] = ':'; g[y][29] = ':'; }

  // Árvores em grupos, determinísticas, fora da vila/caminho/lago.
  let semente = 1234567;
  const rand = () => (semente = (semente * 1103515245 + 12345) % 2147483648) / 2147483648;
  let plantadas = 0;
  while (plantadas < 90) {
    const x = 13 + Math.floor(rand() * 26);
    const y = Math.floor(rand() * ALTURA);
    if (g[y][x] !== '.') continue;
    // Mantém respiro ao redor do portão.
    if (x < 15 && y >= 12 && y <= 17) continue;
    g[y][x] = 'T';
    plantadas++;
    if (rand() < 0.5 && x + 1 < LARGURA && g[y][x + 1] === '.') { g[y][x + 1] = 'T'; plantadas++; }
  }
  return g.map((linha) => linha.join(''));
}

const MAPA = criarMapa();
const BLOQUEADOS = new Set(['#', 'H', 'T', '~']);

function tileEm(x, y) {
  if (x < 0 || y < 0 || x >= LARGURA || y >= ALTURA) return '#';
  return MAPA[y][x];
}

function bloqueado(x, y) {
  return BLOQUEADOS.has(tileEm(x, y));
}

function dentroDaVila(x, y) {
  return x >= 0 && x < 12 && y >= 10 && y < 20;
}

import http from 'node:http';
import { fileURLToPath } from 'node:url';
import { randomUUID } from 'node:crypto';
import { WebSocketServer, WebSocket } from 'ws';

const PORTA = Number(process.env.PORT) || 3000;
const MAX_JOGADORES = 16;
const PASSO_MS = 170; // mesmo ritmo do cliente; crédito abaixo absorve oscilação sem liberar velocidade extra no longo prazo
const CREDITO_PASSO_MAX_MS = PASSO_MS * 2; // permite recuperar até 2 passos após jitter, sem virar speed-hack
const GRACA_RECONEXAO_MS = 15000;
const DIRS = { N: [0, -1], S: [0, 1], L: [1, 0], O: [-1, 0] };

const jogadores = new Map(); // id -> jogador
const porToken = new Map(); // token -> id
const sujos = new Set(); // ids alterados aguardando broadcast
const saidas = []; // ids removidos aguardando broadcast
let proximoId = 1;

function publico(j) {
  return { id: j.id, apelido: j.apelido, x: j.x, y: j.y, dir: j.dir, online: j.online, ack: j.ultimoSeqAceito || 0 };
}

function enviar(ws, obj) {
  if (ws && ws.readyState === WebSocket.OPEN) ws.send(JSON.stringify(obj));
}

function broadcast(obj) {
  const texto = JSON.stringify(obj);
  for (const j of jogadores.values()) {
    if (j.ws && j.ws.readyState === WebSocket.OPEN) j.ws.send(texto);
  }
}

// Broadcast quase imediato: coalesce só 10ms para juntar mudanças do mesmo instante.
// Antes eram até 100ms de espera, que somavam direto no lag percebido do outro jogador.
let timerBroadcast = null;
function enviarEstado() {
  timerBroadcast = null;
  if (!sujos.size && !saidas.length) return;
  const mudancas = [...sujos].map((id) => jogadores.get(id)).filter(Boolean).map(publico);
  broadcast({ t: 'estado', mudancas, saidas: [...saidas] });
  sujos.clear();
  saidas.length = 0;
}
function agendarEstado() {
  if (!timerBroadcast) timerBroadcast = setTimeout(enviarEstado, 10);
}

function limparApelido(bruto) {
  const limpo = String(bruto ?? '').replace(/[^\p{L}\p{N} _-]/gu, '').trim().slice(0, 12);
  return limpo || 'Viajante';
}

function spawnLivre() {
  for (let dy = 0; dy < 4; dy++) {
    for (let dx = -3; dx <= 3; dx++) {
      const x = SPAWN.x + dx, y = SPAWN.y + dy;
      if (!bloqueado(x, y) && ![...jogadores.values()].some((j) => j.x === x && j.y === y)) return { x, y };
    }
  }
  return { ...SPAWN };
}

function entrar(ws, msg) {
  // Reconexão com token: retoma o mesmo jogador, sem duplicar.
  const idExistente = typeof msg.token === 'string' ? porToken.get(msg.token) : undefined;
  const existente = idExistente ? jogadores.get(idExistente) : undefined;
  if (existente) {
    if (existente.ws && existente.ws !== ws) existente.ws.close(4000, 'reconectou');
    clearTimeout(existente.timerSaida);
    existente.ws = ws;
    existente.online = true;
    existente.apelido = limparApelido(msg.apelido) || existente.apelido;
    existente.ultimoSeqAceito = 0;
    existente.creditoPassoMs = CREDITO_PASSO_MAX_MS;
    existente.ultimoCredito = Date.now();
    ws.jogadorId = existente.id;
    sujos.add(existente.id);
    agendarEstado();
    enviar(ws, { t: 'ola', mundo: MUNDO_ID, id: existente.id, token: existente.token, jogadores: [...jogadores.values()].map(publico) });
    return;
  }

  if (jogadores.size >= MAX_JOGADORES) {
    enviar(ws, { t: 'erro', texto: 'Mundo cheio (16 jogadores). Tente de novo em instantes.' });
    ws.close(4001, 'mundo cheio');
    return;
  }

  const pos = spawnLivre();
  const jogador = {
    id: proximoId++,
    token: randomUUID(),
    apelido: limparApelido(msg.apelido),
    x: pos.x, y: pos.y, dir: 'S', online: true,
    ws, ultimoChat: 0, timerSaida: null, ultimoSeqAceito: 0, creditoPassoMs: CREDITO_PASSO_MAX_MS, ultimoCredito: Date.now(),
  };
  jogadores.set(jogador.id, jogador);
  porToken.set(jogador.token, jogador.id);
  ws.jogadorId = jogador.id;
  sujos.add(jogador.id);
  agendarEstado();
  enviar(ws, { t: 'ola', mundo: MUNDO_ID, id: jogador.id, token: jogador.token, jogadores: [...jogadores.values()].map(publico) });
}

function andar(ws, msg) {
  const j = jogadores.get(ws.jogadorId);
  if (!j || !DIRS[msg.d]) return;
  const agora = Date.now();
  // Crédito de movimento: recarrega 1 passo a cada PASSO_MS, com teto de 2 passos.
  // Jitter de rede (pacotes chegando juntos) não gera correção, mas a velocidade
  // média máxima continua sendo a do cliente — anti-cheat básico preservado.
  j.creditoPassoMs = Math.min(CREDITO_PASSO_MAX_MS, (j.creditoPassoMs ?? CREDITO_PASSO_MAX_MS) + (agora - (j.ultimoCredito ?? agora)));
  j.ultimoCredito = agora;
  const [dx, dy] = DIRS[msg.d];
  const nx = j.x + dx, ny = j.y + dy;
  if (bloqueado(nx, ny)) {
    j.dir = msg.d;
    enviar(ws, { t: 'corrigir', x: j.x, y: j.y, n: msg.n, ack: j.ultimoSeqAceito || 0 });
    sujos.add(j.id);
    agendarEstado();
    return;
  }
  if (j.creditoPassoMs < PASSO_MS) {
    enviar(ws, { t: 'corrigir', x: j.x, y: j.y, n: msg.n, ack: j.ultimoSeqAceito || 0 });
    return;
  }
  j.creditoPassoMs -= PASSO_MS;
  j.dir = msg.d;
  j.x = nx; j.y = ny;
  if (typeof msg.n === 'number') j.ultimoSeqAceito = Math.max(j.ultimoSeqAceito || 0, msg.n);
  sujos.add(j.id);
  agendarEstado();
}

function chat(ws, msg) {
  const j = jogadores.get(ws.jogadorId);
  if (!j) return;
  const agora = Date.now();
  if (agora - j.ultimoChat < 1000) return;
  const texto = String(msg.texto ?? '').trim().slice(0, 80);
  if (!texto) return;
  j.ultimoChat = agora;
  broadcast({ t: 'chat', id: j.id, apelido: j.apelido, texto });
}

const PAGINA = "<!DOCTYPE html>\n<html lang=\"pt-BR\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no\">\n<title>Brumaval — MMORPG 2D</title>\n<style>\n  * { box-sizing: border-box; margin: 0; padding: 0; }\n  html, body { height: 100dvh; overflow: hidden; background: #101820; color: #eef3f0; font-family: system-ui, sans-serif; }\n  #app { height: 100dvh; display: flex; flex-direction: column; }\n  #hud { display: flex; gap: 12px; align-items: center; padding: 8px 12px; background: #16222c; font-size: 14px; flex-wrap: wrap; }\n  #hud b { color: #ffd97a; }\n  #online { color: #9fd8b4; }\n  #erro { color: #ff9a8a; }\n  #palco { flex: 1; position: relative; min-height: 0; }\n  canvas { position: absolute; inset: 0; width: 100%; height: 100%; display: block; touch-action: none; }\n  #aviso { position: absolute; inset: 0; display: none; align-items: center; justify-content: center; background: rgba(10,16,22,.72); font-size: 20px; text-align: center; padding: 16px; }\n  #entrada { position: absolute; inset: 0; display: flex; flex-direction: column; gap: 14px; align-items: center; justify-content: center; background: rgba(10,16,22,.86); padding: 16px; text-align: center; }\n  #entrada h1 { color: #ffd97a; font-size: 34px; }\n  #entrada p { max-width: 420px; color: #c8d6cf; }\n  #apelido { font-size: 18px; padding: 12px; border-radius: 10px; border: 2px solid #3a5a4a; width: min(300px, 90vw); text-align: center; }\n  #jogar { font-size: 18px; padding: 12px 34px; border: 0; border-radius: 10px; background: #2e9e5b; color: #fff; cursor: pointer; }\n  #chatbar { display: flex; gap: 8px; padding: 8px; background: #16222c; }\n  #chatlog { flex: 1; min-width: 0; height: 64px; overflow-y: auto; font-size: 13px; line-height: 1.35; }\n  #chatform { display: flex; gap: 8px; align-items: stretch; }\n  #chattexto { font-size: 16px; padding: 10px; border-radius: 8px; border: 1px solid #3a5a4a; width: min(260px, 45vw); }\n  #chatform button { padding: 10px 16px; border: 0; border-radius: 8px; background: #2e9e5b; color: #fff; font-size: 16px; }\n</style>\n</head>\n<body>\n<div id=\"app\">\n  <div id=\"hud\">\n    <span><b>Brumaval</b></span>\n    <span id=\"mundo\">mundo: —</span>\n    <span id=\"meuid\">id: —</span>\n    <span id=\"online\">online: 0</span>\n    <span id=\"ping\">ping: —</span>\n    <span id=\"erro\"></span>\n  </div>\n  <div id=\"palco\">\n    <canvas id=\"tela\"></canvas>\n    <div id=\"aviso\">Reconectando ao mundo…</div>\n    <div id=\"entrada\">\n      <h1>Brumaval</h1>\n      <p>MMORPG 2D de navegador. Entre com um apelido e ande pela Vila do Lampião. Abra no celular e no notebook ao mesmo tempo para se verem.</p>\n      <input id=\"apelido\" maxlength=\"12\" placeholder=\"Seu apelido\" autocomplete=\"off\">\n      <button id=\"jogar\">Jogar</button>\n    </div>\n  </div>\n  <div id=\"chatbar\">\n    <div id=\"chatlog\"></div>\n    <form id=\"chatform\">\n      <input id=\"chattexto\" maxlength=\"80\" placeholder=\"Mensagem…\" autocomplete=\"off\">\n      <button type=\"submit\">Enviar</button>\n    </form>\n  </div>\n</div>\n<script type=\"module\">\n// Mapa compartilhado entre servidor (Node) e navegador.\n// Tiles: . grama, : caminho, # cerca/parede, H casa, T árvore, ~ água, G portão, V chão da vila\nconst LARGURA = 40;\nconst ALTURA = 30;\nconst MUNDO_ID = 'mundo-1';\nconst SPAWN = { x: 5, y: 14 };\n\nfunction criarMapa() {\n  const g = Array.from({ length: ALTURA }, () => Array(LARGURA).fill('.'));\n\n  // Lago 6x5 no alto à direita.\n  for (let y = 2; y < 7; y++) for (let x = 32; x < 38; x++) g[y][x] = '~';\n\n  // Vila do Lampião: 12x10 no canto esquerdo (x 0..11, y 10..19), cercada.\n  for (let y = 10; y < 20; y++) {\n    for (let x = 0; x < 12; x++) {\n      const borda = x === 0 || x === 11 || y === 10 || y === 19;\n      g[y][x] = borda ? '#' : 'V';\n    }\n  }\n  // Portão de 2 tiles na cerca leste.\n  g[14][11] = 'G';\n  g[15][11] = 'G';\n  // Casas (blocos 3x2) e barraca.\n  for (const [hx, hy] of [[2, 11], [7, 11], [2, 16]]) {\n    for (let y = hy; y < hy + 2; y++) for (let x = hx; x < hx + 3; x++) g[y][x] = 'H';\n  }\n  // Caminho da vila até o bosque, 2 tiles de altura.\n  for (let x = 12; x < 30; x++) { g[14][x] = ':'; g[15][x] = ':'; }\n  for (let y = 7; y < 15; y++) { g[y][28] = ':'; g[y][29] = ':'; }\n\n  // Árvores em grupos, determinísticas, fora da vila/caminho/lago.\n  let semente = 1234567;\n  const rand = () => (semente = (semente * 1103515245 + 12345) % 2147483648) / 2147483648;\n  let plantadas = 0;\n  while (plantadas < 90) {\n    const x = 13 + Math.floor(rand() * 26);\n    const y = Math.floor(rand() * ALTURA);\n    if (g[y][x] !== '.') continue;\n    // Mantém respiro ao redor do portão.\n    if (x < 15 && y >= 12 && y <= 17) continue;\n    g[y][x] = 'T';\n    plantadas++;\n    if (rand() < 0.5 && x + 1 < LARGURA && g[y][x + 1] === '.') { g[y][x + 1] = 'T'; plantadas++; }\n  }\n  return g.map((linha) => linha.join(''));\n}\n\nconst MAPA = criarMapa();\nconst BLOQUEADOS = new Set(['#', 'H', 'T', '~']);\n\nfunction tileEm(x, y) {\n  if (x < 0 || y < 0 || x >= LARGURA || y >= ALTURA) return '#';\n  return MAPA[y][x];\n}\n\nfunction bloqueado(x, y) {\n  return BLOQUEADOS.has(tileEm(x, y));\n}\n\nfunction dentroDaVila(x, y) {\n  return x >= 0 && x < 12 && y >= 10 && y < 20;\n}\n\n// Conexão WebSocket com reconexão automática. Sem modo offline:\n// se cair, avisa a tela e tenta de novo com espera crescente.\nclass Rede {\n  constructor({ aoMensagem, aoEstado }) {\n    this.aoMensagem = aoMensagem;\n    this.aoEstado = aoEstado;\n    this.ws = null;\n    this.apelido = '';\n    this.espera = 500;\n    this.timerPing = null;\n    this.pingMs = null;\n  }\n\n  conectar(apelido) {\n    this.apelido = apelido;\n    this.abrir();\n  }\n\n  abrir() {\n    const proto = location.protocol === 'https:' ? 'wss:' : 'ws:';\n    this.ws = new WebSocket(`${proto}//${location.host}/ws`);\n    this.ws.onopen = () => {\n      this.espera = 500;\n      this.aoEstado('conectado');\n      this.enviar({ t: 'entrar', versao: 1, apelido: this.apelido, token: sessionStorage.getItem('brumaval-token') || undefined });\n      clearInterval(this.timerPing);\n      this.timerPing = setInterval(() => this.enviar({ t: 'ping', h: performance.now() }), 1000);\n      this.enviar({ t: 'ping', h: performance.now() });\n    };\n    this.ws.onmessage = (ev) => {\n      let msg;\n      try { msg = JSON.parse(ev.data); } catch { return; }\n      if (msg.t === 'pong') {\n        this.pingMs = Math.round(performance.now() - msg.h);\n        this.aoEstado('ping', this.pingMs);\n        return;\n      }\n      if (msg.t === 'ola' && msg.token) sessionStorage.setItem('brumaval-token', msg.token);\n      this.aoMensagem(msg);\n    };\n    this.ws.onclose = () => {\n      clearInterval(this.timerPing);\n      this.aoEstado('reconectando');\n      setTimeout(() => this.abrir(), this.espera);\n      this.espera = Math.min(this.espera * 2, 5000);\n    };\n    this.ws.onerror = () => { try { this.ws.close(); } catch { /* reconecta no onclose */ } };\n  }\n\n  enviar(obj) {\n    if (this.ws && this.ws.readyState === WebSocket.OPEN) this.ws.send(JSON.stringify(obj));\n  }\n\n  get conectado() {\n    return this.ws && this.ws.readyState === WebSocket.OPEN;\n  }\n}\n\n\nconst TILE = 32;\nconst PASSO_MS = 170; // antes 220: andar era lento e cada passo atrasado pesava mais\nconst canvas = document.getElementById('tela');\nconst ctx = canvas.getContext('2d');\nconst el = (id) => document.getElementById(id);\n\nlet meuId = null;\nlet mundo = '—';\nlet conectado = false;\nconst jogadores = new Map(); // id -> {apelido,x,y,dir,online,rx,ry} rx/ry = posição desenhada\nlet caminho = [];\nlet destinoCaminho = null;\nlet proximoPasso = 0;\nlet seq = 0;\nlet pendentes = []; // passos previstos localmente ainda não confirmados (ack) pelo servidor\nlet ultimoAck = 0;\nconst teclas = new Set();\n\n// ---------- Mapa pré-renderizado uma vez ----------\nconst CORES = { '.': '#2c4a34', ':': '#7a5c3e', '#': '#5b4632', H: '#8a6a4a', T: '#1d3a28', '~': '#1d4e5e', G: '#9a7b4f', V: '#6b5a43' };\nconst mapaCanvas = document.createElement('canvas');\nmapaCanvas.width = LARGURA * TILE;\nmapaCanvas.height = ALTURA * TILE;\n{\n  const m = mapaCanvas.getContext('2d');\n  for (let y = 0; y < ALTURA; y++) {\n    for (let x = 0; x < LARGURA; x++) {\n      const t = MAPA[y][x];\n      m.fillStyle = CORES[t] || '#333';\n      m.fillRect(x * TILE, y * TILE, TILE, TILE);\n      if (t === 'T') {\n        m.fillStyle = '#2f6b45';\n        m.beginPath(); m.arc(x * TILE + 16, y * TILE + 14, 13, 0, 7); m.fill();\n        m.fillStyle = '#4a3520'; m.fillRect(x * TILE + 14, y * TILE + 24, 4, 7);\n      } else if (t === 'H') {\n        m.fillStyle = '#a4552f'; m.fillRect(x * TILE + 2, y * TILE + 2, TILE - 4, 12);\n        m.fillStyle = '#ffd97a'; m.fillRect(x * TILE + 13, y * TILE + 18, 6, 6);\n      } else if (t === '~') {\n        m.strokeStyle = 'rgba(160,220,240,.5)';\n        m.beginPath(); m.moveTo(x * TILE + 5, y * TILE + 16); m.lineTo(x * TILE + 27, y * TILE + 16); m.stroke();\n      } else if (t === '#') {\n        m.fillStyle = '#3d2c1e'; m.fillRect(x * TILE + 3, y * TILE + 3, 4, TILE - 6); m.fillRect(x * TILE + TILE - 7, y * TILE + 3, 4, TILE - 6);\n      }\n    }\n  }\n  // Lampiões da vila.\n  for (const [lx, ly] of [[1, 11], [10, 11], [1, 18], [10, 18], [10, 13], [10, 16]]) {\n    m.fillStyle = 'rgba(255,217,122,.28)';\n    m.beginPath(); m.arc(lx * TILE + 16, ly * TILE + 16, 26, 0, 7); m.fill();\n    m.fillStyle = '#ffd97a'; m.fillRect(lx * TILE + 13, ly * TILE + 10, 6, 9);\n  }\n}\n\nfunction redimensionar() {\n  const palco = el('palco');\n  // Resolução interna limitada: leve no notebook fraco e no celular.\n  canvas.width = Math.min(palco.clientWidth, 960);\n  canvas.height = Math.min(palco.clientHeight, 640);\n}\naddEventListener('resize', redimensionar);\nredimensionar();\n\n// ---------- Rede ----------\nconst rede = new Rede({\n  aoEstado(estado, valor) {\n    if (estado === 'ping') { el('ping').textContent = `ping: ${valor} ms`; return; }\n    conectado = estado === 'conectado';\n    el('aviso').style.display = conectado ? 'none' : 'flex';\n    if (!conectado) el('erro').textContent = 'sem conexão — reconectando…';\n    else el('erro').textContent = '';\n  },\n  aoMensagem(msg) {\n    if (msg.t === 'ola') {\n      meuId = msg.id;\n      mundo = msg.mundo;\n      jogadores.clear();\n      const agora = performance.now();\n      for (const j of msg.jogadores) jogadores.set(j.id, { ...j, rx: j.x, ry: j.y, ultimoEstado: agora, passosSeguidos: 0, movendo: false });\n      pendentes = [];\n      ultimoAck = 0;\n      seq = 0;\n      proximoPasso = 0;\n      caminho = [];\n      destinoCaminho = null;\n      el('entrada').style.display = 'none';\n      atualizarHud();\n    } else if (msg.t === 'estado') {\n      const agora = performance.now();\n      for (const j of msg.mudancas) {\n        if (j.id === meuId) { reconciliar(j); continue; }\n        const atual = jogadores.get(j.id);\n        if (!atual) {\n          jogadores.set(j.id, { ...j, rx: j.x, ry: j.y, ultimoEstado: agora, passosSeguidos: 0, movendo: false });\n          continue;\n        }\n        const moveu = atual.x !== j.x || atual.y !== j.y;\n        const mesmaDir = atual.dir === j.dir;\n        const salto = Math.hypot(j.x - atual.rx, j.y - atual.ry);\n        Object.assign(atual, j);\n        atual.ultimoEstado = agora;\n        if (moveu) {\n          atual.passosSeguidos = mesmaDir ? (atual.passosSeguidos || 0) + 1 : 1;\n          atual.movendo = true;\n          if (salto > 2) { atual.rx = j.x; atual.ry = j.y; } // teleporte/spawn: aí sim encaixa\n        } else {\n          atual.movendo = false;\n          atual.passosSeguidos = 0;\n        }\n      }\n      for (const id of msg.saidas) jogadores.delete(id);\n      atualizarHud();\n    } else if (msg.t === 'corrigir') {\n      // Correção antiga (de passo já confirmado) não mexe em nada, nem apaga o caminho.\n      if (typeof msg.n === 'number' && msg.n <= ultimoAck) return;\n      const eu = jogadores.get(meuId);\n      if (!eu) return;\n      if (typeof msg.ack === 'number') ultimoAck = Math.max(ultimoAck, msg.ack);\n      // Descarta o passo recusado e os previstos depois dele; mantém os anteriores ao ack.\n      pendentes = pendentes.filter((p) => p.n > ultimoAck && (typeof msg.n !== 'number' || p.n < msg.n));\n      eu.x = msg.x; eu.y = msg.y;\n      for (const p of pendentes) {\n        const [dx, dy] = DIRS[p.d];\n        if (bloqueado(eu.x + dx, eu.y + dy)) break;\n        eu.x += dx; eu.y += dy;\n      }\n      // Sem snap: rx/ry deslizam até a posição certa na interpolação (só encaixa se for longe).\n      if (Math.hypot(eu.x - eu.rx, eu.y - eu.ry) > 2) { eu.rx = eu.x; eu.ry = eu.y; }\n      // Caminho não é apagado: recalcula a partir da posição corrigida, se havia destino.\n      if (destinoCaminho && (destinoCaminho.x !== eu.x || destinoCaminho.y !== eu.y)) buscarCaminho(destinoCaminho);\n    } else if (msg.t === 'chat') {\n      const linha = document.createElement('div');\n      const nome = document.createElement('b');\n      nome.textContent = `${msg.apelido}: `;\n      linha.append(nome, document.createTextNode(msg.texto));\n      const log = el('chatlog');\n      log.append(linha);\n      log.scrollTop = log.scrollHeight;\n    } else if (msg.t === 'erro') {\n      el('erro').textContent = msg.texto;\n    }\n  },\n});\n\n// Reconciliação: a posição do servidor é a base, mas os passos previstos que ele\n// ainda não confirmou são reaplicados por cima. Antes, o 'estado' sobrescrevia a\n// previsão com posição velha e o personagem voltava para trás (rubber-banding).\nfunction reconciliar(j) {\n  const eu = jogadores.get(meuId);\n  if (!eu) return;\n  if (typeof j.ack === 'number') ultimoAck = Math.max(ultimoAck, j.ack);\n  pendentes = pendentes.filter((p) => p.n > ultimoAck);\n  eu.apelido = j.apelido;\n  eu.online = j.online;\n  if (!pendentes.length) eu.dir = j.dir;\n  eu.x = j.x; eu.y = j.y;\n  const restantes = [];\n  for (const p of pendentes) {\n    const [dx, dy] = DIRS[p.d];\n    if (bloqueado(eu.x + dx, eu.y + dy)) break;\n    eu.x += dx; eu.y += dy;\n    restantes.push(p);\n  }\n  pendentes = restantes;\n  if (Math.hypot(eu.x - eu.rx, eu.y - eu.ry) > 2) { eu.rx = eu.x; eu.ry = eu.y; }\n}\n\nfunction atualizarHud() {\n  const online = [...jogadores.values()].filter((j) => j.online);\n  el('mundo').textContent = `mundo: ${mundo}`;\n  el('meuid').textContent = `id: ${meuId ?? '—'}`;\n  el('online').textContent = `online: ${online.length} (${online.map((j) => j.apelido).join(', ')})`;\n}\n\nel('jogar').addEventListener('click', () => {\n  const apelido = el('apelido').value.trim().slice(0, 12) || 'Viajante';\n  rede.conectar(apelido);\n});\nel('apelido').addEventListener('keydown', (e) => { if (e.key === 'Enter') el('jogar').click(); });\n\nel('chatform').addEventListener('submit', (e) => {\n  e.preventDefault();\n  const texto = el('chattexto').value.trim().slice(0, 80);\n  if (texto && conectado) rede.enviar({ t: 'chat', texto });\n  el('chattexto').value = '';\n});\n\n// ---------- Movimento com previsão local ----------\nconst DIRS = { N: [0, -1], S: [0, 1], L: [1, 0], O: [-1, 0] };\n\nfunction tentarAndar(d) {\n  const eu = jogadores.get(meuId);\n  if (!eu || !conectado) return false;\n  const agora = performance.now();\n  if (agora < proximoPasso) return false;\n  const [dx, dy] = DIRS[d];\n  eu.dir = d;\n  if (bloqueado(eu.x + dx, eu.y + dy)) return false;\n  eu.x += dx; eu.y += dy; // previsão local: anda na hora, servidor confirma via ack\n  const n = ++seq;\n  pendentes.push({ n, d });\n  if (pendentes.length > 24) pendentes.shift();\n  // Cadência estável mesmo com frame atrasado, sem rajada de recuperação.\n  proximoPasso = (!proximoPasso || proximoPasso < agora - PASSO_MS) ? agora + PASSO_MS : proximoPasso + PASSO_MS;\n  rede.enviar({ t: 'andar', d, n });\n  return true;\n}\n\nfunction buscarCaminho(destino) {\n  const eu = jogadores.get(meuId);\n  if (!eu || bloqueado(destino.x, destino.y)) return;\n  destinoCaminho = destino;\n  const chave = (x, y) => y * LARGURA + x;\n  const fila = [[eu.x, eu.y]];\n  const veio = new Map([[chave(eu.x, eu.y), null]]);\n  while (fila.length) {\n    const [x, y] = fila.shift();\n    if (x === destino.x && y === destino.y) break;\n    for (const [d, [dx, dy]] of Object.entries(DIRS)) {\n      const nx = x + dx, ny = y + dy;\n      if (!bloqueado(nx, ny) && !veio.has(chave(nx, ny))) {\n        veio.set(chave(nx, ny), { x, y, d });\n        fila.push([nx, ny]);\n      }\n    }\n  }\n  if (!veio.has(chave(destino.x, destino.y))) return;\n  const passos = [];\n  let atual = destino;\n  while (veio.get(chave(atual.x, atual.y))) {\n    const passo = veio.get(chave(atual.x, atual.y));\n    passos.unshift(passo.d);\n    atual = passo;\n  }\n  caminho = passos;\n  if (!passos.length) destinoCaminho = null;\n}\n\naddEventListener('keydown', (e) => {\n  if (e.target.tagName === 'INPUT') return;\n  const mapa = { w: 'N', arrowup: 'N', s: 'S', arrowdown: 'S', d: 'L', arrowright: 'L', a: 'O', arrowleft: 'O' };\n  const d = mapa[e.key.toLowerCase()];\n  if (d) { teclas.add(d); caminho = []; destinoCaminho = null; e.preventDefault(); }\n});\naddEventListener('keyup', (e) => {\n  const mapa = { w: 'N', arrowup: 'N', s: 'S', arrowdown: 'S', d: 'L', arrowright: 'L', a: 'O', arrowleft: 'O' };\n  const d = mapa[e.key.toLowerCase()];\n  if (d) teclas.delete(d);\n});\n\nlet camera = { x: 0, y: 0 };\ncanvas.addEventListener('pointerdown', (e) => {\n  const rect = canvas.getBoundingClientRect();\n  const px = (e.clientX - rect.left) * (canvas.width / rect.width);\n  const py = (e.clientY - rect.top) * (canvas.height / rect.height);\n  buscarCaminho({ x: Math.floor((px + camera.x) / TILE), y: Math.floor((py + camera.y) / TILE) });\n});\n\n// ---------- Desenho ----------\nconst CAPAS = ['#2e9e5b', '#3a7bd5', '#c94f6d', '#e0a32e', '#7a5fd0', '#2aa8a0'];\nfunction desenharJogador(j) {\n  const px = j.rx * TILE - camera.x;\n  const py = j.ry * TILE - camera.y;\n  ctx.fillStyle = 'rgba(0,0,0,.35)';\n  ctx.beginPath(); ctx.ellipse(px + 16, py + 29, 10, 4, 0, 0, 7); ctx.fill();\n  ctx.fillStyle = CAPAS[j.id % CAPAS.length];\n  ctx.beginPath(); ctx.arc(px + 16, py + 17, 11, 0, 7); ctx.fill();\n  ctx.fillStyle = '#f2d5b8';\n  ctx.beginPath(); ctx.arc(px + 16, py + 10, 7, 0, 7); ctx.fill();\n  ctx.fillStyle = '#ffd97a';\n  ctx.fillRect(px + 24, py + 18, 5, 7); // lampião\n  ctx.font = 'bold 11px system-ui';\n  ctx.textAlign = 'center';\n  ctx.fillStyle = '#000';\n  ctx.fillText(j.apelido, px + 17, py - 1);\n  ctx.fillStyle = j.id === meuId ? '#ffd97a' : '#fff';\n  ctx.fillText(j.apelido, px + 16, py - 2);\n}\n\n// Alvo desenhado: o outro jogador é extrapolado um pouco na direção em que já\n// vinha andando (a posição recebida já nasce velha pelo ping), sem atravessar\n// parede e com teto de meio tile. Parou de andar, a extrapolação desliga.\nfunction alvoDesenho(j, agora) {\n  if (j.id === meuId || !j.movendo || (j.passosSeguidos || 0) < 2) return { x: j.x, y: j.y };\n  const idade = agora - (j.ultimoEstado || agora);\n  if (idade > 320) return { x: j.x, y: j.y };\n  const [dx, dy] = DIRS[j.dir] || [0, 0];\n  if (bloqueado(j.x + dx, j.y + dy)) return { x: j.x, y: j.y };\n  const atrasoRede = Math.min(90, (rede.pingMs || 0) / 2);\n  const extra = Math.min(0.5, (idade + atrasoRede) / PASSO_MS);\n  return { x: j.x + dx * extra, y: j.y + dy * extra };\n}\n\nlet ultimoQuadro = 0;\nfunction quadro(agora = performance.now()) {\n  requestAnimationFrame(quadro);\n  const dt = Math.min(100, ultimoQuadro ? agora - ultimoQuadro : 16.7);\n  ultimoQuadro = agora;\n  const eu = jogadores.get(meuId);\n  if (eu && conectado) {\n    const d = [...teclas].at(-1);\n    if (d) tentarAndar(d);\n    else if (caminho.length) {\n      const [dx, dy] = DIRS[caminho[0]];\n      if (bloqueado(eu.x + dx, eu.y + dy)) { caminho = []; destinoCaminho = null; }\n      else if (tentarAndar(caminho[0])) {\n        caminho.shift();\n        if (!caminho.length) destinoCaminho = null;\n      }\n    }\n  }\n  // Interpolação baseada em tempo (tau), igual a 30, 60 ou 120 fps.\n  // Antes era k fixo por frame: em notebook/celular fraco o desenho ficava mais atrasado.\n  for (const j of jogadores.values()) {\n    const alvo = alvoDesenho(j, agora);\n    const tau = j.id === meuId ? 55 : 85;\n    const k = 1 - Math.exp(-dt / tau);\n    j.rx += (alvo.x - j.rx) * k;\n    j.ry += (alvo.y - j.ry) * k;\n  }\n  const foco = eu || { rx: 5, ry: 14 };\n  camera.x = Math.max(0, Math.min(LARGURA * TILE - canvas.width, foco.rx * TILE + 16 - canvas.width / 2));\n  camera.y = Math.max(0, Math.min(ALTURA * TILE - canvas.height, foco.ry * TILE + 16 - canvas.height / 2));\n  ctx.fillStyle = '#101820';\n  ctx.fillRect(0, 0, canvas.width, canvas.height);\n  ctx.drawImage(mapaCanvas, camera.x, camera.y, canvas.width, canvas.height, 0, 0, canvas.width, canvas.height);\n  for (const j of [...jogadores.values()].sort((a, b) => a.ry - b.ry)) {\n    if (j.online) desenharJogador(j);\n  }\n}\nquadro();\n\n</script>\n</body>\n</html>\n";

const servidor = http.createServer((req, res) => {
  const url = new URL(req.url, 'http://localhost');
  if (url.pathname === '/' || url.pathname === '/index.html') {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
    res.end(PAGINA);
    return;
  }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' }).end('Não encontrado');
});

const wss = new WebSocketServer({ noServer: true, maxPayload: 1024 });

servidor.on('upgrade', (req, socket, head) => {
  socket.setNoDelay(true); // pacotes pequenos do jogo sem esperar o Nagle
  const url = new URL(req.url, 'http://localhost');
  if (url.pathname !== '/ws') { socket.destroy(); return; }
  wss.handleUpgrade(req, socket, head, (ws) => wss.emit('connection', ws, req));
});

wss.on('connection', (ws) => {
  ws.on('message', (dados) => {
    let msg;
    try { msg = JSON.parse(dados.toString()); } catch { return; }
    if (!msg || typeof msg.t !== 'string') return;
    if (msg.t === 'entrar') entrar(ws, msg);
    else if (msg.t === 'andar') andar(ws, msg);
    else if (msg.t === 'chat') chat(ws, msg);
    else if (msg.t === 'ping') enviar(ws, { t: 'pong', h: msg.h });
  });

  ws.on('close', () => {
    const j = jogadores.get(ws.jogadorId);
    if (!j || j.ws !== ws) return;
    j.online = false;
    j.ws = null;
    sujos.add(j.id);
    agendarEstado();
    // Graça para reconectar com o mesmo token sem duplicar personagem.
    j.timerSaida = setTimeout(() => {
      jogadores.delete(j.id);
      porToken.delete(j.token);
      sujos.delete(j.id);
      saidas.push(j.id);
      agendarEstado();
    }, GRACA_RECONEXAO_MS);
  });
});

servidor.listen(PORTA, () => {
  console.log(`Brumaval no ar: http://localhost:${PORTA} (mundo ${MUNDO_ID})`);
});
