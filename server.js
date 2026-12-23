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

const PAGINA = "<!DOCTYPE html>\n<html lang=\"pt-BR\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no\">\n<title>Brumaval — MMORPG 2D</title>\n<style>\n  * { box-sizing: border-box; margin: 0; padding: 0; }\n  html, body { height: 100dvh; overflow: hidden; background: #101820; color: #eef3f0; font-family: system-ui, sans-serif; }\n  #app { height: 100dvh; display: flex; flex-direction: column; }\n  #hud { display: flex; gap: 12px; align-items: center; padding: 8px 12px; background: #16222c; font-size: 14px; flex-wrap: wrap; }\n  #hud b { color: #ffd97a; }\n  #online { color: #9fd8b4; }\n  #erro { color: #ff9a8a; }\n  #palco { flex: 1; position: relative; min-height: 0; }\n  canvas { position: absolute; inset: 0; width: 100%; height: 100%; display: block; touch-action: none; }\n  #aviso { position: absolute; inset: 0; display: none; align-items: center; justify-content: center; background: rgba(10,16,22,.72); font-size: 20px; text-align: center; padding: 16px; }\n  #entrada { position: absolute; inset: 0; display: flex; flex-direction: column; gap: 14px; align-items: center; justify-content: center; background: rgba(10,16,22,.86); padding: 16px; text-align: center; }\n  #entrada h1 { color: #ffd97a; font-size: 34px; }\n  #entrada p { max-width: 420px; color: #c8d6cf; }\n  #apelido { font-size: 18px; padding: 12px; border-radius: 10px; border: 2px solid #3a5a4a; width: min(300px, 90vw); text-align: center; }\n  #jogar { font-size: 18px; padding: 12px 34px; border: 0; border-radius: 10px; background: #2e9e5b; color: #fff; cursor: pointer; }\n  #chatbar { display: flex; gap: 8px; padding: 8px; background: #16222c; }\n  #chatlog { flex: 1; min-width: 0; height: 64px; overflow-y: auto; font-size: 13px; line-height: 1.35; }\n  #chatform { display: flex; gap: 8px; align-items: stretch; }\n  #chattexto { font-size: 16px; padding: 10px; border-radius: 8px; border: 1px solid #3a5a4a; width: min(260px, 45vw); }\n  #chatform button { padding: 10px 16px; border: 0; border-radius: 8px; background: #2e9e5b; color: #fff; font-size: 16px; }\n  #hud { flex-wrap: nowrap; white-space: nowrap; padding: 6px 12px; background: #3a2a20; }\n  #mundo, #meuid { display: none; }\n  #online { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; color: #f4e7c8; }\n  #erro:empty { display: none; }\n  #chatbar { background: #3a2a20; }\n  @media (max-width: 600px) {\n    #chatbar { flex-direction: column; gap: 4px; }\n    #chatlog { flex: none; height: 36px; }\n    #chattexto { flex: 1; width: auto; min-width: 0; }\n  }\n</style>\n</head>\n<body>\n<div id=\"app\">\n  <div id=\"hud\">\n    <span><b>Brumaval</b></span>\n    <span id=\"mundo\">mundo: —</span>\n    <span id=\"meuid\">id: —</span>\n    <span id=\"online\">online: 0</span>\n    <span id=\"ping\">ping: —</span>\n    <span id=\"erro\"></span>\n  </div>\n  <div id=\"palco\">\n    <canvas id=\"tela\"></canvas>\n    <div id=\"aviso\">Reconectando ao mundo…</div>\n    <div id=\"entrada\">\n      <h1>Brumaval</h1>\n      <p>MMORPG 2D de navegador. Entre com um apelido e ande pela Vila do Lampião. Abra no celular e no notebook ao mesmo tempo para se verem.</p>\n      <input id=\"apelido\" maxlength=\"12\" placeholder=\"Seu apelido\" autocomplete=\"off\">\n      <button id=\"jogar\">Jogar</button>\n    </div>\n  </div>\n  <div id=\"chatbar\">\n    <div id=\"chatlog\"></div>\n    <form id=\"chatform\">\n      <input id=\"chattexto\" maxlength=\"80\" placeholder=\"Mensagem…\" autocomplete=\"off\">\n      <button type=\"submit\">Enviar</button>\n    </form>\n  </div>\n</div>\n<script type=\"module\">\n// Mapa compartilhado entre servidor (Node) e navegador.\n// Tiles: . grama, : caminho, # cerca/parede, H casa, T árvore, ~ água, G portão, V chão da vila\nconst LARGURA = 40;\nconst ALTURA = 30;\nconst MUNDO_ID = 'mundo-1';\nconst SPAWN = { x: 5, y: 14 };\n\nfunction criarMapa() {\n  const g = Array.from({ length: ALTURA }, () => Array(LARGURA).fill('.'));\n\n  // Lago 6x5 no alto à direita.\n  for (let y = 2; y < 7; y++) for (let x = 32; x < 38; x++) g[y][x] = '~';\n\n  // Vila do Lampião: 12x10 no canto esquerdo (x 0..11, y 10..19), cercada.\n  for (let y = 10; y < 20; y++) {\n    for (let x = 0; x < 12; x++) {\n      const borda = x === 0 || x === 11 || y === 10 || y === 19;\n      g[y][x] = borda ? '#' : 'V';\n    }\n  }\n  // Portão de 2 tiles na cerca leste.\n  g[14][11] = 'G';\n  g[15][11] = 'G';\n  // Casas (blocos 3x2) e barraca.\n  for (const [hx, hy] of [[2, 11], [7, 11], [2, 16]]) {\n    for (let y = hy; y < hy + 2; y++) for (let x = hx; x < hx + 3; x++) g[y][x] = 'H';\n  }\n  // Caminho da vila até o bosque, 2 tiles de altura.\n  for (let x = 12; x < 30; x++) { g[14][x] = ':'; g[15][x] = ':'; }\n  for (let y = 7; y < 15; y++) { g[y][28] = ':'; g[y][29] = ':'; }\n\n  // Árvores em grupos, determinísticas, fora da vila/caminho/lago.\n  let semente = 1234567;\n  const rand = () => (semente = (semente * 1103515245 + 12345) % 2147483648) / 2147483648;\n  let plantadas = 0;\n  while (plantadas < 90) {\n    const x = 13 + Math.floor(rand() * 26);\n    const y = Math.floor(rand() * ALTURA);\n    if (g[y][x] !== '.') continue;\n    // Mantém respiro ao redor do portão.\n    if (x < 15 && y >= 12 && y <= 17) continue;\n    g[y][x] = 'T';\n    plantadas++;\n    if (rand() < 0.5 && x + 1 < LARGURA && g[y][x + 1] === '.') { g[y][x + 1] = 'T'; plantadas++; }\n  }\n  return g.map((linha) => linha.join(''));\n}\n\nconst MAPA = criarMapa();\nconst BLOQUEADOS = new Set(['#', 'H', 'T', '~']);\n\nfunction tileEm(x, y) {\n  if (x < 0 || y < 0 || x >= LARGURA || y >= ALTURA) return '#';\n  return MAPA[y][x];\n}\n\nfunction bloqueado(x, y) {\n  return BLOQUEADOS.has(tileEm(x, y));\n}\n\nfunction dentroDaVila(x, y) {\n  return x >= 0 && x < 12 && y >= 10 && y < 20;\n}\n\n// Conexão WebSocket com reconexão automática. Sem modo offline:\n// se cair, avisa a tela e tenta de novo com espera crescente.\nclass Rede {\n  constructor({ aoMensagem, aoEstado }) {\n    this.aoMensagem = aoMensagem;\n    this.aoEstado = aoEstado;\n    this.ws = null;\n    this.apelido = '';\n    this.espera = 500;\n    this.timerPing = null;\n    this.pingMs = null;\n  }\n\n  conectar(apelido) {\n    this.apelido = apelido;\n    this.abrir();\n  }\n\n  abrir() {\n    const proto = location.protocol === 'https:' ? 'wss:' : 'ws:';\n    this.ws = new WebSocket(`${proto}//${location.host}/ws`);\n    this.ws.onopen = () => {\n      this.espera = 500;\n      this.aoEstado('conectado');\n      this.enviar({ t: 'entrar', versao: 1, apelido: this.apelido, token: sessionStorage.getItem('brumaval-token') || undefined });\n      clearInterval(this.timerPing);\n      this.timerPing = setInterval(() => this.enviar({ t: 'ping', h: performance.now() }), 1000);\n      this.enviar({ t: 'ping', h: performance.now() });\n    };\n    this.ws.onmessage = (ev) => {\n      let msg;\n      try { msg = JSON.parse(ev.data); } catch { return; }\n      if (msg.t === 'pong') {\n        this.pingMs = Math.round(performance.now() - msg.h);\n        this.aoEstado('ping', this.pingMs);\n        return;\n      }\n      if (msg.t === 'ola' && msg.token) sessionStorage.setItem('brumaval-token', msg.token);\n      this.aoMensagem(msg);\n    };\n    this.ws.onclose = () => {\n      clearInterval(this.timerPing);\n      this.aoEstado('reconectando');\n      setTimeout(() => this.abrir(), this.espera);\n      this.espera = Math.min(this.espera * 2, 5000);\n    };\n    this.ws.onerror = () => { try { this.ws.close(); } catch { /* reconecta no onclose */ } };\n  }\n\n  enviar(obj) {\n    if (this.ws && this.ws.readyState === WebSocket.OPEN) this.ws.send(JSON.stringify(obj));\n  }\n\n  get conectado() {\n    return this.ws && this.ws.readyState === WebSocket.OPEN;\n  }\n}\n\n\nconst TILE = 32;\nconst PASSO_MS = 170; // antes 220: andar era lento e cada passo atrasado pesava mais\nconst canvas = document.getElementById('tela');\nconst ctx = canvas.getContext('2d');\nconst el = (id) => document.getElementById(id);\n\nlet meuId = null;\nlet mundo = '—';\nlet conectado = false;\nconst jogadores = new Map(); // id -> {apelido,x,y,dir,online,rx,ry} rx/ry = posição desenhada\nlet caminho = [];\nlet destinoCaminho = null;\nlet proximoPasso = 0;\nlet seq = 0;\nlet pendentes = []; // passos previstos localmente ainda não confirmados (ack) pelo servidor\nlet ultimoAck = 0;\nconst teclas = new Set();\n\n// ---------- Mapa pré-renderizado uma vez ----------\n// Brumaval: visual B \"Tarde na Vila\" elevado — pixel art procedural original.\n// Inspiração apenas no capricho de MMORPG 2D top-down; nenhum asset externo/copiado.\n// Só desenho em canvas: não toca em rede, colisão, spawn, chat ou anti-lag.\nconst PAL = {\n  grama:'#69a653', grama2:'#62a04e', grama3:'#7ab65f', gramaEscura:'#477a38', flor:'#ffe9a8', flor2:'#f6a8c1',\n  terra:'#cfa76d', terra2:'#bd9257', terraBorda:'#9c7443', pedra:'#b9aa8e', pedraLuz:'#d8cbb0', pedraSombra:'#8d7d63',\n  vila:'#cdbb98', vila2:'#c2ab84', junta:'#a98f68', musgo:'#7fa45e',\n  cerca:'#7c4f2d', cercaLuz:'#a87445', cercaEscura:'#57351f',\n  parede:'#f2e2bd', paredeSombra:'#dcc49a', telhado:'#b64b38', telhado2:'#933826', telhadoLuz:'#cd6750',\n  madeira:'#5d3b26', madeiraLuz:'#7b5133', janela:'#ffd166', janelaLuz:'#fff0ae',\n  copa:'#2e6b3e', copa2:'#3d834c', copaLuz:'#5da864', copaEscura:'#1f4d2d', tronco:'#6b4429', troncoLuz:'#8a5a36',\n  agua:'#3588ad', agua2:'#2b7399', aguaLuz:'#a9e0ea', espuma:'#e8fbff', margem:'#dfc98f', margem2:'#c9ae6f',\n  luz:'255,205,95', contorno:'#2a1f1a', sombra:'rgba(35,45,25,.30)', pele:'#f2cfaa', peleSombra:'#dda87d'\n};\n\nfunction pintarMapa(m, MAPA, TILE, P = PAL) {\n  const H = MAPA.length, W = MAPA[0].length;\n  const em = (x, y) => (MAPA[y] && MAPA[y][x]) || '';\n  const hash = (x, y, s = 0) => {\n    let n = (x + 101) * 374761393 + (y + 57) * 668265263 + s * 1442695041;\n    n = (n ^ (n >> 13)) * 1274126177;\n    return ((n ^ (n >> 16)) >>> 0) % 1000 / 1000;\n  };\n  const r = (c, x, y, w, h) => { m.fillStyle = c; m.fillRect(Math.round(x), Math.round(y), Math.round(w), Math.round(h)); };\n  const bola = (c, x, y, rx, ry = rx) => { m.fillStyle = c; m.beginPath(); m.ellipse(x, y, rx, ry, 0, 0, 7); m.fill(); };\n  const poligono = (c, pontos) => { m.fillStyle = c; m.beginPath(); m.moveTo(pontos[0][0], pontos[0][1]); for (let i = 1; i < pontos.length; i++) m.lineTo(pontos[i][0], pontos[i][1]); m.closePath(); m.fill(); };\n  const naVila = (x, y) => x < 12 && y >= 10 && y < 20;\n\n  function grama(px, py, x, y) {\n    r((x + y) % 2 ? P.grama : P.grama2, px, py, 32, 32);\n    if (hash(x, y, 1) < .45) r(P.grama3, px + 3 + hash(x, y, 2) * 22, py + 4 + hash(x, y, 3) * 20, 7, 3);\n    for (let i = 0; i < 4; i++) {\n      const gx = px + 3 + hash(x, y, 10 + i) * 25, gy = py + 7 + hash(x, y, 20 + i) * 21;\n      r(P.gramaEscura, gx, gy, 2, 5); r(P.grama3, gx + 2, gy - 2, 2, 6); r(P.gramaEscura, gx + 4, gy, 2, 4);\n    }\n    const f = hash(x, y, 30);\n    if (f < .10) {\n      const fx = px + 6 + hash(x, y, 31) * 18, fy = py + 7 + hash(x, y, 32) * 17;\n      r(P.gramaEscura, fx + 2, fy + 3, 2, 5);\n      r(f < .05 ? P.flor2 : P.flor, fx, fy, 3, 3); r(P.flor, fx + 4, fy, 3, 3);\n      r(P.flor, fx + 2, fy - 2, 3, 3); r('#e8a13c', fx + 2, fy + 1, 3, 3);\n    } else if (f > .93) {\n      bola(P.pedraSombra, px + 10, py + 22, 6, 3); bola(P.pedra, px + 9, py + 20, 5, 3); r(P.pedraLuz, px + 6, py + 18, 4, 2);\n    }\n  }\n\n  function chaoVila(px, py, x, y) {\n    r((x + y) % 2 ? P.vila : P.vila2, px, py, 32, 32);\n    r(P.junta, px, py + 15, 32, 2); r(P.junta, px + (y % 2 ? 8 : 22), py, 2, 15); r(P.junta, px + (y % 2 ? 23 : 9), py + 17, 2, 15);\n    r('rgba(255,255,255,.16)', px + 2, py + 2, 10, 2);\n    if (hash(x, y, 40) < .35) r(P.junta, px + 5 + hash(x, y, 41) * 18, py + 6 + hash(x, y, 42) * 18, 5, 2);\n    if (hash(x, y, 43) < .16) { r(P.musgo, px + 2, py + 27, 7, 3); r(P.musgo, px + 24, py + 3, 5, 3); }\n  }\n\n  function caminho(px, py, x, y) {\n    r(P.terra, px, py, 32, 32);\n    r(P.terra2, px + hash(x, y, 50) * 18, py + hash(x, y, 51) * 20, 11, 6);\n    for (let i = 0; i < 3; i++) {\n      const sx = px + 5 + hash(x, y, 52 + i) * 21, sy = py + 6 + hash(x, y, 56 + i) * 20;\n      bola(P.pedraSombra, sx + 1, sy + 2, 5, 3); bola(P.pedra, sx, sy, 5, 3); r(P.pedraLuz, sx - 3, sy - 2, 5, 2);\n    }\n    const aberto = (a, b) => ![':', 'G', 'V'].includes(em(a, b));\n    if (aberto(x, y - 1)) { r(P.terraBorda, px, py, 32, 4); r(P.gramaEscura, px + 3, py, 2, 5); r(P.grama3, px + 24, py, 2, 6); }\n    if (aberto(x, y + 1)) { r(P.terraBorda, px, py + 28, 32, 4); r(P.gramaEscura, px + 18, py + 27, 2, 5); }\n    if (aberto(x - 1, y)) r(P.terraBorda, px, py, 4, 32);\n    if (aberto(x + 1, y)) r(P.terraBorda, px + 28, py, 4, 32);\n  }\n\n  function agua(px, py, x, y) {\n    r((x + y) % 2 ? P.agua : P.agua2, px, py, 32, 32);\n    r('rgba(255,255,255,.10)', px, py + 5 + hash(x, y, 60) * 8, 32, 3);\n    for (let i = 0; i < 3; i++) {\n      const wx = px + 4 + hash(x, y, 61 + i) * 17, wy = py + 7 + hash(x, y, 64 + i) * 19;\n      r(P.aguaLuz, wx, wy, 8, 2); r(P.espuma, wx + 2, wy - 1, 4, 1);\n    }\n    if (hash(x, y, 67) < .14) {\n      bola('#2f7d4a', px + 16, py + 17, 8, 5); bola('#48a35e', px + 13, py + 15, 5, 3);\n      r(P.flor2, px + 19, py + 11, 4, 4); r(P.flor, px + 20, py + 12, 2, 2);\n    }\n    const margem = (lado) => {\n      if (lado === 'N') { r(P.margem, px, py, 32, 6); r(P.espuma, px, py + 6, 32, 2); r(P.margem2, px + 4, py + 2, 5, 2); r(P.margem2, px + 22, py + 3, 6, 2); }\n      if (lado === 'S') { r(P.margem, px, py + 26, 32, 6); r(P.espuma, px, py + 24, 32, 2); r(P.margem2, px + 8, py + 29, 6, 2); }\n      if (lado === 'O') { r(P.margem, px, py, 6, 32); r(P.espuma, px + 6, py, 2, 32); }\n      if (lado === 'L') { r(P.margem, px + 26, py, 6, 32); r(P.espuma, px + 24, py, 2, 32); }\n    };\n    if (em(x, y - 1) !== '~') margem('N');\n    if (em(x, y + 1) !== '~') margem('S');\n    if (em(x - 1, y) !== '~') margem('O');\n    if (em(x + 1, y) !== '~') margem('L');\n  }\n\n  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {\n    const t = em(x, y), px = x * TILE, py = y * TILE;\n    grama(px, py, x, y);\n    if (naVila(x, y) && t !== ':' && t !== 'G') chaoVila(px, py, x, y);\n    if (t === ':' || t === 'G') caminho(px, py, x, y);\n    if (t === '~') agua(px, py, x, y);\n  }\n\n  function cerca(px, py, x, y) {\n    const vert = em(x, y - 1) === '#' || em(x, y + 1) === '#';\n    const horiz = em(x - 1, y) === '#' || em(x + 1, y) === '#';\n    bola(P.sombra, px + 17, py + 29, 14, 4);\n    if (horiz) for (const ry of [11, 20]) { r(P.cercaEscura, px, py + ry + 3, 32, 3); r(P.cerca, px, py + ry, 32, 4); r(P.cercaLuz, px, py + ry, 32, 1); }\n    if (vert) { r(P.cercaEscura, px + 12, py, 8, 32); r(P.cerca, px + 13, py, 5, 32); r(P.cercaLuz, px + 13, py, 2, 32); }\n    poligono(P.cercaEscura, [[px + 10, py + 8], [px + 16, py + 3], [px + 22, py + 8], [px + 22, py + 29], [px + 10, py + 29]]);\n    r(P.cerca, px + 12, py + 8, 8, 20); r(P.cercaLuz, px + 12, py + 8, 3, 20);\n    r(P.contorno, px + 15, py + 13, 2, 2); r(P.contorno, px + 15, py + 22, 2, 2);\n  }\n\n  function arvore(px, py, x, y) {\n    const pinheiro = hash(x, y, 70) < .28;\n    bola(P.sombra, px + 19, py + 29, 16, 5);\n    poligono(P.tronco, [[px + 13, py + 29], [px + 15, py + 17], [px + 19, py + 17], [px + 21, py + 29], [px + 24, py + 31], [px + 18, py + 30], [px + 11, py + 31]]);\n    r(P.troncoLuz, px + 15, py + 18, 2, 11); r(P.cercaEscura, px + 19, py + 20, 2, 8);\n    if (pinheiro) {\n      for (const [larg, topo] of [[30, 15], [24, 7], [16, -2]]) {\n        poligono(P.copaEscura, [[px + 16 - larg / 2, py + topo + 13], [px + 16, py + topo - 5], [px + 16 + larg / 2, py + topo + 13], [px + 16 + larg / 2 - 5, py + topo + 13], [px + 16, py + topo + 8], [px + 16 - larg / 2 + 5, py + topo + 13]]);\n        poligono(P.copa, [[px + 16 - larg / 2 + 3, py + topo + 11], [px + 16, py + topo - 3], [px + 16 + larg / 2 - 3, py + topo + 11]]);\n      }\n      r(P.copaLuz, px + 12, py + 4, 3, 7); r(P.copaLuz, px + 9, py + 14, 4, 3);\n      return;\n    }\n    for (const [cx, cy, rx, ry] of [[16, 13, 18, 16], [7, 17, 10, 9], [25, 17, 10, 9], [16, 5, 12, 10]]) bola(P.copaEscura, px + cx, py + cy + 2, rx, ry);\n    for (const [cx, cy, rx, ry] of [[16, 12, 17, 15], [7, 16, 9, 8], [25, 16, 9, 8], [16, 4, 11, 9]]) bola(P.copa, px + cx, py + cy, rx, ry);\n    for (const [cx, cy, rx, ry] of [[11, 5, 8, 6], [6, 13, 6, 5], [18, 10, 7, 5]]) bola(P.copa2, px + cx, py + cy, rx, ry);\n    for (let i = 0; i < 9; i++) {\n      const lx = px + 3 + hash(x, y, 71 + i) * 25, ly = py + hash(x, y, 80 + i) * 20;\n      r(i % 3 ? P.copaLuz : P.copa2, lx, ly, 4, 3);\n    }\n    if (hash(x, y, 89) < .35) for (let i = 0; i < 4; i++) { const ax = px + 6 + hash(x, y, 90 + i) * 20, ay = py + 5 + hash(x, y, 94 + i) * 15; bola('#d94f3d', ax, ay, 2.5); r('#ffb09a', ax - 1, ay - 1, 1.5, 1.5); }\n  }\n\n  function casa(px, py, x, y) {\n    bola('rgba(35,45,25,.35)', px + 52, py + 64, 50, 8);\n    r(P.pedraSombra, px + 3, py + 55, 90, 9); r(P.pedra, px + 3, py + 53, 90, 5);\n    for (let i = 0; i < 7; i++) r(P.pedraLuz, px + 8 + i * 13, py + 55, 7, 2);\n    r(P.parede, px + 5, py + 27, 86, 29); r(P.paredeSombra, px + 76, py + 27, 15, 29);\n    for (let i = 0; i < 12; i++) if (hash(x, y, 100 + i) < .6) r('rgba(190,155,105,.35)', px + 9 + hash(x, y, 112 + i) * 74, py + 31 + hash(x, y, 124 + i) * 20, 5, 2);\n    for (const vx of [5, 30, 62, 87]) { r(P.madeira, px + vx, py + 27, 4, 29); r(P.madeiraLuz, px + vx, py + 27, 1, 29); }\n    r(P.madeira, px + 5, py + 27, 86, 4);\n    r(P.pedraSombra, px + 70, py - 13, 13, 20); r(P.pedra, px + 70, py - 13, 10, 20); r(P.contorno, px + 68, py - 16, 17, 5);\n    bola('rgba(255,255,255,.55)', px + 78, py - 22, 5, 4); bola('rgba(255,255,255,.38)', px + 84, py - 29, 7, 5);\n    poligono(P.telhado2, [[px - 2, py + 34], [px + 15, py - 8], [px + 81, py - 8], [px + 98, py + 34]]);\n    poligono(P.telhado, [[px + 2, py + 31], [px + 17, py - 5], [px + 79, py - 5], [px + 94, py + 31]]);\n    r(P.telhadoLuz, px + 15, py - 7, 66, 5); r(P.telhado2, px - 2, py + 30, 100, 6);\n    for (let linha = 0; linha < 4; linha++) {\n      const ty = py + 3 + linha * 7, recuo = 10 - linha * 3;\n      r(P.telhado2, px + recuo, ty, 96 - recuo * 2, 2);\n      for (let i = 0; i < 9; i++) r(linha % 2 ? P.telhadoLuz : P.telhado2, px + recuo + 5 + i * 10, ty - 3, 2, 4);\n    }\n    r(P.madeira, px + 39, py + 36, 18, 20); r(P.madeiraLuz, px + 41, py + 38, 14, 18);\n    for (const dx of [45, 50]) r(P.madeira, px + dx, py + 38, 2, 18);\n    r(P.madeira, px + 41, py + 43, 14, 2); bola('#e8b84b', px + 53, py + 48, 2);\n    r(P.pedra, px + 36, py + 56, 24, 4); r(P.pedraLuz, px + 38, py + 56, 20, 2);\n    for (const jx of [13, 66]) {\n      r(P.madeira, px + jx, py + 37, 17, 16); r(P.janela, px + jx + 2, py + 39, 13, 12);\n      r(P.janelaLuz, px + jx + 3, py + 40, 5, 4); r('#c96a5a', px + jx + 2, py + 39, 4, 12); r('#c96a5a', px + jx + 11, py + 39, 4, 12);\n      r(P.madeira, px + jx + 8, py + 39, 2, 12); r(P.madeira, px + jx + 2, py + 44, 13, 2);\n      r(P.madeira, px + jx - 1, py + 53, 19, 4);\n      for (let i = 0; i < 4; i++) { r(P.copa2, px + jx + 1 + i * 5, py + 50, 4, 4); r(i % 2 ? P.flor2 : P.flor, px + jx + 2 + i * 5, py + 49, 3, 3); }\n    }\n  }\n\n  function decoracao(px, py, x, y) {\n    const d = hash(x, y, 140);\n    if (d < .07) {\n      bola(P.sombra, px + 17, py + 27, 13, 4);\n      for (const [cx, cy, rx, ry] of [[11, 20, 9, 7], [21, 19, 10, 8], [16, 14, 9, 7]]) bola(P.copaEscura, px + cx, py + cy + 2, rx, ry);\n      for (const [cx, cy, rx, ry] of [[11, 19, 8, 6], [21, 18, 9, 7], [16, 13, 8, 6]]) bola(P.copa2, px + cx, py + cy, rx, ry);\n      for (let i = 0; i < 5; i++) r(i % 2 ? P.flor2 : P.flor, px + 6 + hash(x, y, 141 + i) * 20, py + 10 + hash(x, y, 146 + i) * 12, 3, 3);\n    } else if (d > .985) {\n      for (const [mx, my] of [[10, 22], [19, 25]]) { r('#f4e7c8', px + mx, py + my, 4, 6); bola('#c94f43', px + mx + 2, py + my, 6, 4); r('#fff', px + mx, py + my - 2, 2, 2); r('#fff', px + mx + 4, py + my - 1, 2, 2); }\n    }\n  }\n\n  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {\n    const t = em(x, y), px = x * TILE, py = y * TILE;\n    if (t === '.' && !naVila(x, y)) decoracao(px, py, x, y);\n    if (t === '#') cerca(px, py, x, y);\n    else if (t === 'T') arvore(px, py, x, y);\n    else if (t === 'H' && em(x - 1, y) !== 'H' && em(x, y - 1) !== 'H') casa(px, py, x, y);\n  }\n\n  for (const [lx, ly] of [[1, 11], [10, 11], [1, 18], [10, 18], [10, 13], [10, 16]]) {\n    const cx = lx * TILE + 16, py = ly * TILE;\n    for (const [raio, a] of [[34, .08], [24, .12], [14, .18]]) bola(`rgba(${P.luz},${a})`, cx, py + 7, raio);\n    bola(P.sombra, cx + 2, py + 30, 9, 3);\n    r(P.contorno, cx - 2, py + 10, 5, 20); r('#4a3a30', cx - 1, py + 10, 2, 20);\n    r(P.contorno, cx - 7, py + 27, 15, 4);\n    poligono(P.contorno, [[cx - 9, py + 1], [cx, py - 7], [cx + 9, py + 1], [cx + 7, py + 13], [cx - 7, py + 13]]);\n    r(P.janela, cx - 5, py + 1, 10, 10); r(P.janelaLuz, cx - 3, py + 2, 4, 7);\n    bola('#fff3b0', cx + 1, py + 6, 2.5, 3.5); r('#e8912d', cx, py + 7, 2, 3);\n    r(P.contorno, cx - 1, py - 10, 3, 4);\n  }\n}\n\nconst CORES_CAPA = ['#2f7fd0', '#c9416a', '#e8a21f', '#7a55c7', '#3f9e6e', '#d9532c'];\nconst CORES_CABELO = ['#4a2c1a', '#1f1a17', '#8a5a2b', '#d9a441', '#6b3f2a', '#33302e'];\nconst CORES_ROUPA = ['#3b6ea5', '#a53b57', '#c98a2d', '#5f4aa5', '#2f7d5c', '#b5502f'];\n\n// Personagem maior e legível: cabelo, rosto, túnica, cinto, braços, botas, capa e lampião.\n// j.dir: N, S, L (direita), O (esquerda). passo: 0 parado; 1..4 andando.\nfunction desenharPersonagem(ctx, x, y, j, passo, souEu, P = PAL) {\n  const r = (c, a, b, w, h) => { ctx.fillStyle = c; ctx.fillRect(Math.round(x + a), Math.round(y + b), Math.round(w), Math.round(h)); };\n  const bola = (c, a, b, rx, ry = rx) => { ctx.fillStyle = c; ctx.beginPath(); ctx.ellipse(x + a, y + b, rx, ry, 0, 0, 7); ctx.fill(); };\n  const poli = (c, pts) => { ctx.fillStyle = c; ctx.beginPath(); ctx.moveTo(x + pts[0][0], y + pts[0][1]); for (let i = 1; i < pts.length; i++) ctx.lineTo(x + pts[i][0], y + pts[i][1]); ctx.closePath(); ctx.fill(); };\n  const lado = j.dir === 'L' ? 1 : j.dir === 'O' ? -1 : 0;\n  const balanco = passo === 1 ? 1 : passo === 3 ? -1 : 0;\n  const sobe = passo === 2 || passo === 4 ? -1 : 0;\n  const capa = CORES_CAPA[j.id % CORES_CAPA.length];\n  const roupa = CORES_ROUPA[j.id % CORES_ROUPA.length];\n  const cabelo = CORES_CABELO[j.id % CORES_CABELO.length];\n\n  bola(P.sombra, 16, 30, 12, 4);\n  if (souEu) { ctx.strokeStyle = '#fff2b0'; ctx.lineWidth = 2; ctx.beginPath(); ctx.ellipse(x + 16, y + 30, 14, 5, 0, 0, 7); ctx.stroke(); }\n\n  if (j.dir === 'N') poli(capa, [[7, 10 + sobe], [25, 10 + sobe], [27, 27], [21, 24], [16, 28], [11, 24], [5, 27]]);\n  else if (lado) poli(capa, [[16 - lado * 5, 10 + sobe], [16 + lado * 2, 12 + sobe], [16 - lado * 13, 25], [16 - lado * 7, 23], [16 - lado * 10, 27]]);\n  else poli(capa, [[8, 11 + sobe], [24, 11 + sobe], [26, 25], [20, 23], [16, 26], [12, 23], [6, 25]]);\n\n  const peE = passo === 1 ? -2 : passo === 3 ? 2 : 0;\n  const peD = -peE;\n  r(P.contorno, 10 + (lado ? peE : 0), 23, 5, 6 + Math.min(0, peE));\n  r(P.contorno, 17 + (lado ? peD : 0), 23, 5, 6 + Math.min(0, peD));\n  r('#3a2a1e', 9 + (lado ? peE : 0), 28 + Math.max(0, peE), 7, 3);\n  r('#3a2a1e', 16 + (lado ? peD : 0), 28 + Math.max(0, peD), 7, 3);\n  r('#6b4a2f', 9 + (lado ? peE : 0), 28 + Math.max(0, peE), 7, 1);\n  r('#6b4a2f', 16 + (lado ? peD : 0), 28 + Math.max(0, peD), 7, 1);\n\n  poli(P.contorno, [[8, 12 + sobe], [24, 12 + sobe], [25, 24], [7, 24]]);\n  poli(roupa, [[10, 13 + sobe], [22, 13 + sobe], [23, 23], [9, 23]]);\n  r('rgba(0,0,0,.18)', 19, 13 + sobe, 4, 10);\n  r('rgba(255,255,255,.20)', 11, 13 + sobe, 3, 9);\n  poli(P.pele, [[13, 12 + sobe], [19, 12 + sobe], [16, 16 + sobe]]);\n  r('#4a2f1d', 9, 20 + sobe, 14, 3); r('#e8b84b', 14, 20 + sobe, 4, 3); r('#fff0ae', 15, 21 + sobe, 2, 1);\n\n  const bracoE = 13 + sobe + balanco * 2, bracoD = 13 + sobe - balanco * 2;\n  if (!lado) {\n    r(P.contorno, 5, bracoE, 5, 9); r(roupa, 6, bracoE + 1, 3, 6); r(P.pele, 6, bracoE + 7, 3, 3);\n    r(P.contorno, 22, bracoD, 5, 9); r(roupa, 23, bracoD + 1, 3, 6); r(P.pele, 23, bracoD + 7, 3, 3);\n  } else {\n    r(P.contorno, 16 + lado * 4 - 2, bracoD, 5, 9); r(roupa, 16 + lado * 4 - 1, bracoD + 1, 3, 6); r(P.pele, 16 + lado * 4 - 1, bracoD + 7, 3, 3);\n  }\n  if (j.dir !== 'N') {\n    const lx = lado < 0 ? 1 : 25, ly = 19 + sobe + (lado ? -balanco : balanco);\n    bola(`rgba(${P.luz},.20)`, lx + 3, ly + 4, 8);\n    r(P.contorno, lx, ly, 7, 9); r(P.janela, lx + 2, ly + 2, 3, 5); r(P.janelaLuz, lx + 2, ly + 2, 1, 3);\n    r(P.contorno, lx + 2, ly - 2, 3, 2);\n  }\n\n  bola(P.contorno, 16, 6 + sobe, 9, 9);\n  bola(P.pele, 16, 7 + sobe, 7.5, 7.5);\n  r(P.peleSombra, 20, 10 + sobe, 3, 4);\n  if (j.dir === 'N') {\n    bola(cabelo, 16, 6 + sobe, 8, 8);\n    r(cabelo, 8, 6 + sobe, 16, 7);\n    for (const mx of [9, 13, 18, 22]) poli(cabelo, [[mx, 11 + sobe], [mx + 4, 11 + sobe], [mx + 2, 16 + sobe]]);\n    r('rgba(255,255,255,.18)', 11, 1 + sobe, 6, 3);\n  } else if (lado) {\n    bola(cabelo, 16 - lado * 1, 4 + sobe, 8, 6);\n    r(cabelo, lado > 0 ? 8 : 18, 3 + sobe, 6, 10);\n    poli(cabelo, [[lado > 0 ? 9 : 23, 12 + sobe], [lado > 0 ? 14 : 18, 12 + sobe], [lado > 0 ? 10 : 22, 17 + sobe]]);\n    r(P.contorno, 16 + lado * 4, 7 + sobe, 2, 3);\n    r('rgba(240,140,120,.55)', 16 + lado * 5, 10 + sobe, 3, 2);\n    r(P.contorno, 16 + lado * 6, 11 + sobe, 2, 1);\n  } else {\n    bola(cabelo, 16, 2 + sobe, 8.5, 5.5);\n    r(cabelo, 8, 3 + sobe, 3, 7); r(cabelo, 21, 3 + sobe, 3, 7);\n    poli(cabelo, [[10, 5 + sobe], [14, 1 + sobe], [15, 6 + sobe], [18, 2 + sobe], [22, 5 + sobe], [20, 7 + sobe], [12, 7 + sobe]]);\n    r('rgba(255,255,255,.20)', 11, 0 + sobe, 6, 2);\n    r(P.contorno, 12, 8 + sobe, 2, 3); r(P.contorno, 18, 8 + sobe, 2, 3);\n    r('#fff', 12, 8 + sobe, 1, 1); r('#fff', 18, 8 + sobe, 1, 1);\n    r('rgba(240,140,120,.50)', 10, 11 + sobe, 3, 2); r('rgba(240,140,120,.50)', 19, 11 + sobe, 3, 2);\n    r('#a85a4a', 15, 12 + sobe, 3, 1);\n  }\n}\n\nfunction desenharNome(ctx, x, y, texto, souEu) {\n  ctx.font = 'bold 12px system-ui, sans-serif'; ctx.textAlign = 'center';\n  ctx.lineWidth = 3; ctx.lineJoin = 'round'; ctx.strokeStyle = '#1c1612';\n  ctx.strokeText(texto, x + 16, y - 8);\n  ctx.fillStyle = souEu ? '#ffe27a' : '#ffffff';\n  ctx.fillText(texto, x + 16, y - 8);\n}\n\nconst mapaCanvas = document.createElement('canvas');\nmapaCanvas.width = LARGURA * TILE; mapaCanvas.height = ALTURA * TILE;\npintarMapa(mapaCanvas.getContext('2d'), MAPA, TILE);\n\nlet vistaL = 0, vistaA = 0, escala = 1;\nfunction redimensionar() {\n  const palco = el('palco');\n  const cw = palco.clientWidth, ch = palco.clientHeight;\n  const zoom = Math.max(1, cw / 960, ch / 640); // mesma escala nos dois eixos\n  vistaL = Math.round(cw / zoom); vistaA = Math.round(ch / zoom);\n  escala = Math.min(window.devicePixelRatio || 1, 1.5);\n  canvas.width = Math.round(vistaL * escala); canvas.height = Math.round(vistaA * escala);\n}\naddEventListener('resize', redimensionar);\nredimensionar();\n\n// ---------- Rede ----------\nconst rede = new Rede({\n  aoEstado(estado, valor) {\n    if (estado === 'ping') { el('ping').textContent = `ping: ${valor} ms`; return; }\n    conectado = estado === 'conectado';\n    el('aviso').style.display = conectado ? 'none' : 'flex';\n    if (!conectado) el('erro').textContent = 'sem conexão — reconectando…';\n    else el('erro').textContent = '';\n  },\n  aoMensagem(msg) {\n    if (msg.t === 'ola') {\n      meuId = msg.id;\n      mundo = msg.mundo;\n      jogadores.clear();\n      const agora = performance.now();\n      for (const j of msg.jogadores) jogadores.set(j.id, { ...j, rx: j.x, ry: j.y, ultimoEstado: agora, passosSeguidos: 0, movendo: false });\n      pendentes = [];\n      ultimoAck = 0;\n      seq = 0;\n      proximoPasso = 0;\n      caminho = [];\n      destinoCaminho = null;\n      el('entrada').style.display = 'none';\n      atualizarHud();\n    } else if (msg.t === 'estado') {\n      const agora = performance.now();\n      for (const j of msg.mudancas) {\n        if (j.id === meuId) { reconciliar(j); continue; }\n        const atual = jogadores.get(j.id);\n        if (!atual) {\n          jogadores.set(j.id, { ...j, rx: j.x, ry: j.y, ultimoEstado: agora, passosSeguidos: 0, movendo: false });\n          continue;\n        }\n        const moveu = atual.x !== j.x || atual.y !== j.y;\n        const mesmaDir = atual.dir === j.dir;\n        const salto = Math.hypot(j.x - atual.rx, j.y - atual.ry);\n        Object.assign(atual, j);\n        atual.ultimoEstado = agora;\n        if (moveu) {\n          atual.passosSeguidos = mesmaDir ? (atual.passosSeguidos || 0) + 1 : 1;\n          atual.movendo = true;\n          if (salto > 2) { atual.rx = j.x; atual.ry = j.y; } // teleporte/spawn: aí sim encaixa\n        } else {\n          atual.movendo = false;\n          atual.passosSeguidos = 0;\n        }\n      }\n      for (const id of msg.saidas) jogadores.delete(id);\n      atualizarHud();\n    } else if (msg.t === 'corrigir') {\n      // Correção antiga (de passo já confirmado) não mexe em nada, nem apaga o caminho.\n      if (typeof msg.n === 'number' && msg.n <= ultimoAck) return;\n      const eu = jogadores.get(meuId);\n      if (!eu) return;\n      if (typeof msg.ack === 'number') ultimoAck = Math.max(ultimoAck, msg.ack);\n      // Descarta o passo recusado e os previstos depois dele; mantém os anteriores ao ack.\n      pendentes = pendentes.filter((p) => p.n > ultimoAck && (typeof msg.n !== 'number' || p.n < msg.n));\n      eu.x = msg.x; eu.y = msg.y;\n      for (const p of pendentes) {\n        const [dx, dy] = DIRS[p.d];\n        if (bloqueado(eu.x + dx, eu.y + dy)) break;\n        eu.x += dx; eu.y += dy;\n      }\n      // Sem snap: rx/ry deslizam até a posição certa na interpolação (só encaixa se for longe).\n      if (Math.hypot(eu.x - eu.rx, eu.y - eu.ry) > 2) { eu.rx = eu.x; eu.ry = eu.y; }\n      // Caminho não é apagado: recalcula a partir da posição corrigida, se havia destino.\n      if (destinoCaminho && (destinoCaminho.x !== eu.x || destinoCaminho.y !== eu.y)) buscarCaminho(destinoCaminho);\n    } else if (msg.t === 'chat') {\n      const linha = document.createElement('div');\n      const nome = document.createElement('b');\n      nome.textContent = `${msg.apelido}: `;\n      linha.append(nome, document.createTextNode(msg.texto));\n      const log = el('chatlog');\n      log.append(linha);\n      log.scrollTop = log.scrollHeight;\n    } else if (msg.t === 'erro') {\n      el('erro').textContent = msg.texto;\n    }\n  },\n});\n\n// Reconciliação: a posição do servidor é a base, mas os passos previstos que ele\n// ainda não confirmou são reaplicados por cima. Antes, o 'estado' sobrescrevia a\n// previsão com posição velha e o personagem voltava para trás (rubber-banding).\nfunction reconciliar(j) {\n  const eu = jogadores.get(meuId);\n  if (!eu) return;\n  if (typeof j.ack === 'number') ultimoAck = Math.max(ultimoAck, j.ack);\n  pendentes = pendentes.filter((p) => p.n > ultimoAck);\n  eu.apelido = j.apelido;\n  eu.online = j.online;\n  if (!pendentes.length) eu.dir = j.dir;\n  eu.x = j.x; eu.y = j.y;\n  const restantes = [];\n  for (const p of pendentes) {\n    const [dx, dy] = DIRS[p.d];\n    if (bloqueado(eu.x + dx, eu.y + dy)) break;\n    eu.x += dx; eu.y += dy;\n    restantes.push(p);\n  }\n  pendentes = restantes;\n  if (Math.hypot(eu.x - eu.rx, eu.y - eu.ry) > 2) { eu.rx = eu.x; eu.ry = eu.y; }\n}\n\nfunction atualizarHud() {\n  const online = [...jogadores.values()].filter((j) => j.online);\n  el('mundo').textContent = `mundo: ${mundo}`;\n  el('meuid').textContent = `id: ${meuId ?? '—'}`;\n  el('online').textContent = `online: ${online.length} (${online.map((j) => j.apelido).join(', ')})`;\n}\n\nel('jogar').addEventListener('click', () => {\n  const apelido = el('apelido').value.trim().slice(0, 12) || 'Viajante';\n  rede.conectar(apelido);\n});\nel('apelido').addEventListener('keydown', (e) => { if (e.key === 'Enter') el('jogar').click(); });\n\nel('chatform').addEventListener('submit', (e) => {\n  e.preventDefault();\n  const texto = el('chattexto').value.trim().slice(0, 80);\n  if (texto && conectado) rede.enviar({ t: 'chat', texto });\n  el('chattexto').value = '';\n});\n\n// ---------- Movimento com previsão local ----------\nconst DIRS = { N: [0, -1], S: [0, 1], L: [1, 0], O: [-1, 0] };\n\nfunction tentarAndar(d) {\n  const eu = jogadores.get(meuId);\n  if (!eu || !conectado) return false;\n  const agora = performance.now();\n  if (agora < proximoPasso) return false;\n  const [dx, dy] = DIRS[d];\n  eu.dir = d;\n  if (bloqueado(eu.x + dx, eu.y + dy)) return false;\n  eu.x += dx; eu.y += dy; // previsão local: anda na hora, servidor confirma via ack\n  const n = ++seq;\n  pendentes.push({ n, d });\n  if (pendentes.length > 24) pendentes.shift();\n  // Cadência estável mesmo com frame atrasado, sem rajada de recuperação.\n  proximoPasso = (!proximoPasso || proximoPasso < agora - PASSO_MS) ? agora + PASSO_MS : proximoPasso + PASSO_MS;\n  rede.enviar({ t: 'andar', d, n });\n  return true;\n}\n\nfunction buscarCaminho(destino) {\n  const eu = jogadores.get(meuId);\n  if (!eu || bloqueado(destino.x, destino.y)) return;\n  destinoCaminho = destino;\n  const chave = (x, y) => y * LARGURA + x;\n  const fila = [[eu.x, eu.y]];\n  const veio = new Map([[chave(eu.x, eu.y), null]]);\n  while (fila.length) {\n    const [x, y] = fila.shift();\n    if (x === destino.x && y === destino.y) break;\n    for (const [d, [dx, dy]] of Object.entries(DIRS)) {\n      const nx = x + dx, ny = y + dy;\n      if (!bloqueado(nx, ny) && !veio.has(chave(nx, ny))) {\n        veio.set(chave(nx, ny), { x, y, d });\n        fila.push([nx, ny]);\n      }\n    }\n  }\n  if (!veio.has(chave(destino.x, destino.y))) return;\n  const passos = [];\n  let atual = destino;\n  while (veio.get(chave(atual.x, atual.y))) {\n    const passo = veio.get(chave(atual.x, atual.y));\n    passos.unshift(passo.d);\n    atual = passo;\n  }\n  caminho = passos;\n  if (!passos.length) destinoCaminho = null;\n}\n\naddEventListener('keydown', (e) => {\n  if (e.target.tagName === 'INPUT') return;\n  const mapa = { w: 'N', arrowup: 'N', s: 'S', arrowdown: 'S', d: 'L', arrowright: 'L', a: 'O', arrowleft: 'O' };\n  const d = mapa[e.key.toLowerCase()];\n  if (d) { teclas.add(d); caminho = []; destinoCaminho = null; e.preventDefault(); }\n});\naddEventListener('keyup', (e) => {\n  const mapa = { w: 'N', arrowup: 'N', s: 'S', arrowdown: 'S', d: 'L', arrowright: 'L', a: 'O', arrowleft: 'O' };\n  const d = mapa[e.key.toLowerCase()];\n  if (d) teclas.delete(d);\n});\n\nlet camera = { x: 0, y: 0 };\ncanvas.addEventListener('pointerdown', (e) => {\n  const rect = canvas.getBoundingClientRect();\n  const px = (e.clientX - rect.left) * (vistaL / rect.width);\n  const py = (e.clientY - rect.top) * (vistaA / rect.height);\n  buscarCaminho({ x: Math.floor((px + camera.x) / TILE), y: Math.floor((py + camera.y) / TILE) });\n});\n\n// ---------- Desenho ----------\nfunction desenharJogador(j) {\n  const px = Math.round(j.rx * TILE - camera.x), py = Math.round(j.ry * TILE - camera.y);\n  const passo = performance.now() < (j.andandoAte || 0) ? 1 + Math.floor((j.fase || 0) * 4) % 4 : 0;\n  desenharPersonagem(ctx, px, py, j, passo, j.id === meuId);\n}\n\n// Alvo desenhado: o outro jogador é extrapolado um pouco na direção em que já\n// vinha andando (a posição recebida já nasce velha pelo ping), sem atravessar\n// parede e com teto de meio tile. Parou de andar, a extrapolação desliga.\nfunction alvoDesenho(j, agora) {\n  if (j.id === meuId || !j.movendo || (j.passosSeguidos || 0) < 2) return { x: j.x, y: j.y };\n  const idade = agora - (j.ultimoEstado || agora);\n  if (idade > 320) return { x: j.x, y: j.y };\n  const [dx, dy] = DIRS[j.dir] || [0, 0];\n  if (bloqueado(j.x + dx, j.y + dy)) return { x: j.x, y: j.y };\n  const atrasoRede = Math.min(90, (rede.pingMs || 0) / 2);\n  const extra = Math.min(0.5, (idade + atrasoRede) / PASSO_MS);\n  return { x: j.x + dx * extra, y: j.y + dy * extra };\n}\n\nlet ultimoQuadro = 0;\nfunction quadro(agora = performance.now()) {\n  requestAnimationFrame(quadro);\n  const dt = Math.min(100, ultimoQuadro ? agora - ultimoQuadro : 16.7);\n  ultimoQuadro = agora;\n  const eu = jogadores.get(meuId);\n  if (eu && conectado) {\n    const d = [...teclas].at(-1);\n    if (d) tentarAndar(d);\n    else if (caminho.length) {\n      const [dx, dy] = DIRS[caminho[0]];\n      if (bloqueado(eu.x + dx, eu.y + dy)) { caminho = []; destinoCaminho = null; }\n      else if (tentarAndar(caminho[0])) {\n        caminho.shift();\n        if (!caminho.length) destinoCaminho = null;\n      }\n    }\n  }\n  // Interpolação baseada em tempo (tau), igual a 30, 60 ou 120 fps.\n  // Antes era k fixo por frame: em notebook/celular fraco o desenho ficava mais atrasado.\n  for (const j of jogadores.values()) {\n    const alvo = alvoDesenho(j, agora);\n    const tau = j.id === meuId ? 55 : 85;\n    const k = 1 - Math.exp(-dt / tau);\n    const mx = (alvo.x - j.rx) * k, my = (alvo.y - j.ry) * k;\n    j.rx += mx; j.ry += my;\n    if (Math.hypot(alvo.x - j.rx, alvo.y - j.ry) > 0.02) j.andandoAte = agora + 100;\n    j.fase = ((j.fase || 0) + Math.hypot(mx, my)) % 1;\n  }\n  const foco = eu || { rx: 5, ry: 14 };\n  camera.x = Math.round(Math.max(0, Math.min(LARGURA * TILE - vistaL, foco.rx * TILE + 16 - vistaL / 2)));\n  camera.y = Math.round(Math.max(0, Math.min(ALTURA * TILE - vistaA, foco.ry * TILE + 16 - vistaA / 2)));\n  ctx.setTransform(escala, 0, 0, escala, 0, 0);\n  ctx.imageSmoothingEnabled = false;\n  ctx.fillStyle = '#101820';\n  ctx.fillRect(0, 0, vistaL, vistaA);\n  ctx.drawImage(mapaCanvas, -camera.x, -camera.y);\n  for (const j of [...jogadores.values()].sort((a, b) => a.ry - b.ry)) {\n    if (j.online) desenharJogador(j);\n  }\n  // nomes por último: ninguém tampa o nome de ninguém com o corpo\n  for (const j of jogadores.values()) {\n    if (j.online) desenharNome(ctx, Math.round(j.rx * TILE - camera.x), Math.round(j.ry * TILE - camera.y), j.apelido, j.id === meuId);\n  }\n}\nquadro();\n\n</script>\n</body>\n</html>\n";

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
