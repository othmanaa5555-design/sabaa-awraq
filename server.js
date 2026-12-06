// سبع ورقات — خادم اللعب الجماعي (Node.js + WebSocket)
// الخادم هو المرجع: يسحب البطاقات ويحسب النقاط، والعملاء يرسلون الأوامر فقط.
import http from 'http';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { fileURLToPath } from 'url';
import { WebSocketServer } from 'ws';

const PORT = process.env.PORT || 3000;
const TARGET = 200;           // نقاط الفوز
const MAX_PLAYERS = 8;
const MAX_ROOMS = 2000;
const MAX_SPECS = 8;
const MAX_CONN_PER_IP = 20;
const BUCKET_CAP = 80, BUCKET_RATE = 40;       // رسائل: رشقة 80 ثم 40/ث لكل مقبس
const JOIN_FAILS_MAX = 8, JOIN_BLOCK_MS = 60000; // محاولات انضمام فاشلة لكل IP
const MAX_BUFFERED = 1 << 20;                    // لا نُرسل لمقبس بطيء متراكم
const ipConns = new Map(), joinFails = new Map();
const joinBlocked = ip => { const f = joinFails.get(ip); return !!f && f.n >= JOIN_FAILS_MAX && Date.now() < f.until; };
function joinFail(ip) {
  const now = Date.now(); let f = joinFails.get(ip);
  if (!f || now > f.reset) f = { n: 0, reset: now + 60000, until: 0 };
  if (++f.n >= JOIN_FAILS_MAX) f.until = now + JOIN_BLOCK_MS;
  joinFails.set(ip, f);
}
setInterval(() => { const t = Date.now(); for (const [k, f] of joinFails) if (t > f.reset && t > f.until) joinFails.delete(k); }, 60000).unref();
const validRtc = d => {
  if (!d || typeof d !== 'object' || Array.isArray(d)) return null;
  if (d.d !== undefined) {
    const x = d.d;
    if (!x || typeof x !== 'object' || (x.type !== 'offer' && x.type !== 'answer') || typeof x.sdp !== 'string' || x.sdp.length > 12000) return null;
    return { d: { type: x.type, sdp: x.sdp } };
  }
  if (d.c !== undefined) {
    const x = d.c;
    if (!x || typeof x !== 'object' || typeof x.candidate !== 'string' || x.candidate.length > 600) return null;
    return { c: { candidate: x.candidate, sdpMid: typeof x.sdpMid === 'string' ? x.sdpMid.slice(0, 32) : null, sdpMLineIndex: Number.isInteger(x.sdpMLineIndex) && x.sdpMLineIndex >= 0 && x.sdpMLineIndex < 8 ? x.sdpMLineIndex : 0 } };
  }
  return null;
};
const HUMAN_TURN_MS = 45000;  // مهلة الدور للاعب البشري قبل اللعب التلقائي
const BOT_DELAY_MS = 1000;
const __dirname = path.dirname(fileURLToPath(import.meta.url));

const rooms = new Map();   // code -> room
const sessions = new Map(); // token -> { room, pid }

/* ---------- أدوات ---------- */
const shuffle = a => { for (let i = a.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const uid = () => crypto.randomBytes(6).toString('hex');
const ACTION_AR = { freeze: 'تجميد', triple: 'اسحب ثلاثاً', sc: 'فرصة ثانية' };
const ACTION_EN = { freeze: 'Ice', triple: 'Triple Draw', sc: 'Shield' };

function buildDeck() {
  const d = [{ k: 'n', v: 0 }];
  for (let v = 1; v <= 12; v++) for (let i = 0; i < v; i++) d.push({ k: 'n', v });
  for (const m of [2, 4, 6, 8, 10, 'x2']) d.push({ k: 'm', v: m });
  for (const a of ['freeze', 'triple', 'sc']) for (let i = 0; i < 3; i++) d.push({ k: 'a', v: a });
  return shuffle(d); // 94 بطاقة
}
const cardName = (c, en) => c.k === 'n' ? String(c.v) : c.k === 'm' ? (c.v === 'x2' ? '×2' : '+' + c.v) : (en ? ACTION_EN : ACTION_AR)[c.v];

function genCode() {
  const L = 'ABCDEFGHJKMNPQRSTUVWXYZ';
  for (let n = 0; n < 200; n++) { let c = ''; for (let i = 0; i < 4; i++) c += L[crypto.randomInt(L.length)]; if (!rooms.has(c)) return c; }
  return null;   // الأكواد شبه ممتلئة: لا حلقة لا نهائية
}

function roundScore(p) {
  if (p.status === 'busted') return 0;
  let s = p.nums.reduce((a, b) => a + b, 0);
  if (p.mods.includes('x2')) s *= 2;
  for (const m of p.mods) if (typeof m === 'number') s += m;
  if (p.nums.length >= 7) s += 15;
  return s;
}

/* ---------- الغرف ---------- */
function makeRoom() {
  const code = genCode(); if (!code) return null;
  const room = {
    code, players: [], phase: 'lobby', stage: 'deal', deck: [], discard: [],
    turn: 0, dealer: -1, round: 0, pending: null, queue: [], over: null, lucky: null,
    hostId: null, log: [], events: [], evId: 0, timer: null, deadline: null, lastRound: null, winner: null, cleanup: null,
    specs: [], locked: false, specAllow: true, votes: { again: new Set(), lobby: new Set() }, target: TARGET, turnMs: HUMAN_TURN_MS, chatOn: true, chat: [],
  };
  rooms.set(room.code, room);
  return room;
}
const byId = (room, id) => room.players.find(p => p.id === id);
const humans = room => room.players.filter(p => !p.bot);
const HOST_GRACE_MS = 15000;   // مهلة إعادة اتصال المضيف قبل نقل الصلاحية
function hostOf(room) {
  const cur = byId(room, room.hostId);
  if (cur && !cur.bot && (cur.connected || Date.now() - (cur.discAt || 0) < HOST_GRACE_MS)) return cur;
  const n = humans(room).find(p => p.connected);
  if (n) {
    if (room.hostId !== n.id) {
      if (room.hostId) { log(room, `👑 ${n.name} أصبح المضيف`, `👑 ${n.name} is now the host`); emit(room, { k: 'host', actor: n.id }); }
      room.hostId = n.id;
    }
    return n;
  }
  return cur && !cur.bot ? cur : humans(room)[0];
}
const isAuto = p => p.bot || !p.connected;
const emit = (room, ev) => { room.events.push({ id: ++room.evId, ...ev }); if (room.events.length > 12) room.events.shift(); };
const log = (room, ar, en) => { room.log.push([ar, en || ar]); if (room.log.length > 30) room.log.shift(); };
const isEn = x => !!(x && x.ws && x.ws.lang === 'en');

const newSt = () => ({ busts: 0, lucky7s: 0, freezes: 0, best: 0 });
function addPlayer(room, name, bot = false) {
  const p = { id: uid(), token: uid() + uid(), name, bot, ws: null, connected: !bot, total: 0, wins: 0, wasHuman: false, nums: [], mods: [], sc: false, status: 'out', voice: false, muted: false, forced: false, st: newSt(), lastReact: 0, lastChat: 0 };
  room.players.push(p);
  if (!bot) sessions.set(p.token, { room, pid: p.id });
  return p;
}

const voters = room => humans(room).filter(p => p.connected && !p.removed);
function voteInfo(room, me) {
  const vs = voters(room), cnt = k => vs.filter(p => room.votes[k].has(p.id)).length;
  return { again: cnt('again'), lobby: cnt('lobby'), need: Math.floor(vs.length / 2) + 1, mine: room.votes.again.has(me.id) ? 'again' : room.votes.lobby.has(me.id) ? 'lobby' : null };
}
// تصويت اللاعبين المتصلين: الأغلبية تقرر لعبة جديدة أو العودة إلى اللوبي
function checkVotes(room) {
  if (room.phase !== 'gameEnd') return false;
  const vs = voters(room); if (!vs.length) return false;
  const need = Math.floor(vs.length / 2) + 1, cnt = k => vs.filter(p => room.votes[k].has(p.id)).length;
  const k = cnt('again') >= need ? 'again' : cnt('lobby') >= need ? 'lobby' : null;
  if (!k) return false;
  room.votes = { again: new Set(), lobby: new Set() };
  prepareNext(room);
  if (k === 'again' && room.players.length >= 2) { room.log = []; startGame(room); } else toLobby(room);
  broadcast(room); return true;
}
function publicState(room, me) {
  const actor = room.phase === 'playing' ? (room.pending ? byId(room, room.pending.actor) : room.players[room.turn]) : null;
  return {
    code: room.code, phase: room.phase, round: room.round, target: room.target, turnMs: room.turnMs, chatOn: room.chatOn,
    you: me.id, spectator: !!me.spec, locked: room.locked, hostId: hostOf(room)?.id,
    specAllow: room.specAllow, votes: room.phase === 'gameEnd' ? voteInfo(room, me) : null,
    specs: room.specs.filter(x => x.connected).map(x => ({ id: x.id, name: x.name, voice: !!x.voice, allow: x.allowVoice !== false })), turn: actor?.id || null,
    deckCount: room.deck.length, discardCount: room.discard.length,
    pending: room.pending, deadline: room.deadline, winner: room.winner,
    players: room.players.map(p => ({
      id: p.id, name: p.name, bot: p.bot, connected: p.connected, total: p.total, wins: p.wins || 0,
      nums: p.nums, mods: p.mods, sc: p.sc, status: p.status, score: roundScore(p), voice: p.voice, muted: p.muted, forced: p.forced, removed: !!p.removed, st: room.phase === 'gameEnd' ? p.st : undefined,
    })),
    log: room.log.slice(-30).map(l => l[isEn(me) ? 1 : 0]), events: room.events.slice(-8), lastRound: room.lastRound,
  };
}
function broadcast(room) {
  for (const p of room.players) if (!p.bot && p.ws && p.ws.readyState === 1 && p.ws.bufferedAmount < MAX_BUFFERED) p.ws.send(JSON.stringify({ t: 'state', s: publicState(room, p) }));
  for (const sp of room.specs) if (sp.connected && sp.ws && sp.ws.readyState === 1 && sp.ws.bufferedAmount < MAX_BUFFERED) sp.ws.send(JSON.stringify({ t: 'state', s: publicState(room, sp) }));
}

/* ---------- منطق اللعبة ---------- */
function draw(room) {
  if (!room.deck.length && room.discard.length) { room.deck = shuffle(room.discard); room.discard = []; log(room, '🔀 أُعيد خلط المكدس', '🔀 Deck reshuffled'); }
  return room.deck.pop() || null;
}

function discardHand(room, p) {
  for (const v of p.nums) room.discard.push({ k: 'n', v });
  for (const v of p.mods) room.discard.push({ k: 'm', v });
  if (p.sc) room.discard.push({ k: 'a', v: 'sc' });
  p.nums = []; p.mods = []; p.sc = false;
}

function applyCard(room, p, c) {
  if (c.k === 'n') {
    if (p.nums.includes(c.v)) {
      if (p.sc) {
        p.sc = false; room.discard.push({ k: 'a', v: 'sc' }, c);
        log(room, `🛡️ ${p.name} سحب ${c.v} مكرراً لكن «فرصة ثانية» أنقذته`, `🛡️ ${p.name} drew a duplicate ${c.v} but Shield saved them`); emit(room, { k: 'scsave', actor: p.id });
      } else {
        log(room, `💥 ${p.name} سحب ${c.v} مكرراً وخسر الجولة`, `💥 ${p.name} drew a duplicate ${c.v} and busted`); emit(room, { k: 'bust', actor: p.id }); p.st.busts++;
        room.discard.push(c);
        discardHand(room, p);
        p.status = 'busted';
      }
    } else {
      p.nums.push(c.v);
      if (p.nums.length >= 7) { room.over = 'lucky7'; room.lucky = p.id; log(room, `🎉 ${p.name} حقق سبعة كاملة!`, `🎉 ${p.name} got Lucky Seven!`); emit(room, { k: 'lucky7', actor: p.id }); p.st.lucky7s++; }
    }
  } else if (c.k === 'm') {
    p.mods.push(c.v);
  } else if (c.v === 'sc') {
    if (!p.sc) p.sc = true;
    else {
      const other = room.players.find(q => q.id !== p.id && q.status === 'active' && !q.sc);
      if (other) { other.sc = true; log(room, `🛡️ ${p.name} أعطى «فرصة ثانية» إلى ${other.name}`, `🛡️ ${p.name} gave Shield to ${other.name}`); emit(room, { k: 'scgive', actor: p.id, target: other.id }); }
      else room.discard.push(c);
    }
  } else {
    room.queue.push({ actor: p.id, card: c.v }); // تجميد / اسحب ثلاثاً: تُحلّ بعد الحدث الحالي
  }
}

function drawFor(room, p) {
  const c = draw(room);
  if (!c) { room.over = 'nodeck'; return false; }
  log(room, `${p.name} سحب ${cardName(c)}`, `${p.name} drew ${cardName(c, true)}`);
  applyCard(room, p, c);
  return true;
}

function resolveAction(room, card, target, actorId) {
  room.discard.push({ k: 'a', v: card });
  emit(room, { k: card, actor: actorId, target: target.id });
  if (card === 'freeze') {
    target.status = 'frozen'; if (target.id !== actorId) { const a = byId(room, actorId); if (a) a.st.freezes++; }
    log(room, `🧊 ${target.name} تم تجميده وحفظ نقاطه`, `🧊 ${target.name} was frozen and banked their points`);
  } else {
    log(room, `🃏 ${target.name} يسحب ثلاث بطاقات`, `🃏 ${target.name} draws three cards`);
    for (let i = 0; i < 3; i++) {
      if (target.status !== 'active' || room.over) break;
      if (!drawFor(room, target)) break;
    }
  }
}

function nextActive(room, from) {
  const n = room.players.length;
  for (let i = 1; i <= n; i++) { const idx = (from + i) % n; if (room.players[idx].status === 'active') return idx; }
  return from;
}

// يحلّ البطاقات المعلّقة ثم يمرّر الدور أو ينهي الجولة
function settle(room, moveTurn) {
  for (;;) {
    if (room.over) return endRound(room);
    while (room.queue.length) {
      const q = room.queue[0];
      if (byId(room, q.actor).status === 'active') break;
      room.queue.shift(); room.discard.push({ k: 'a', v: q.card });
    }
    if (!room.queue.length) break;
    const q = room.queue[0];
    const targets = room.players.filter(p => p.status === 'active');
    if (targets.length === 1) { room.queue.shift(); resolveAction(room, q.card, targets[0], q.actor); continue; }
    room.pending = { actor: q.actor, card: q.card, targets: targets.map(p => p.id) };
    return schedule(room);
  }
  room.pending = null;
  if (room.stage === 'deal') { room.stage = 'turns'; room.turn = room.dealer; moveTurn = true; }
  if (!room.players.some(p => p.status === 'active')) return endRound(room);
  if (moveTurn || room.players[room.turn].status !== 'active') room.turn = nextActive(room, room.turn);
  schedule(room);
}

// يزيل المطرودين قبل جولة جديدة؛ يرجع true إذا انتهت اللعبة لقلّة اللاعبين
function purgeRemoved(room) {
  if (room.players.some(p => p.removed)) {
    let kept = 0;
    for (let i = 0; i <= room.dealer && i < room.players.length; i++) if (!room.players[i].removed) kept++;
    room.players = room.players.filter(p => !p.removed);
    room.dealer = kept - 1;
  }
  if (room.phase === 'roundEnd' && room.players.length < 2) { room.phase = 'gameEnd'; room.votes = { again: new Set(), lobby: new Set() }; room.winner = room.players[0]?.id || null; return true; }
  return false;
}
function startGame(room) {
  room.deck = buildDeck(); room.discard = []; room.dealer = -1; room.round = 0;
  room.queue = []; room.pending = null;
  room.players.forEach(p => { p.nums = []; p.mods = []; p.sc = false; });   // أوراق اللعبة السابقة لا تُنقل إلى المكدس الجديد (كانت تُكرِّر البطاقات)
  room.players.forEach(p => { p.total = 0; p.st = newSt(); }); room.winner = null;
  startRound(room);
}
// تجهيز لعبة/لوبي جديد: إزالة المطرودين ومقاعد من غادر، ثم ضم المشاهدين
function prepareNext(room) {
  purgeRemoved(room);
  room.players = room.players.filter(p => !(p.bot && p.wasHuman));
  room.dealer = -1;
  promoteSpecs(room);
}
function toLobby(room) {
  clearTimeout(room.timer);
  room.phase = 'lobby'; room.winner = null; room.log = []; room.lastRound = null; room.pending = null; room.queue = [];
  room.players.forEach(p => { p.total = 0; p.nums = []; p.mods = []; p.sc = false; p.status = 'out'; });
}
function startRound(room) {
  for (const p of room.players) discardHand(room, p);
  for (const q of room.queue) room.discard.push({ k: 'a', v: q.card });   // بطاقات أكشن معلّقة عند انتهاء الجولة لا تضيع
  room.round++; room.over = null; room.lucky = null; room.queue = []; room.pending = null;
  room.stage = 'deal'; room.phase = 'playing'; room.lastRound = null;
  if (room.deck.length < 20 && room.discard.length) { room.deck = shuffle(room.deck.concat(room.discard)); room.discard = []; }
  room.dealer = (room.dealer + 1) % room.players.length;
  for (const p of room.players) p.status = 'active';
  log(room, `— الجولة ${room.round} —`, `— Round ${room.round} —`);
  const n = room.players.length;
  for (let i = 1; i <= n && !room.over; i++) {
    const p = room.players[(room.dealer + i) % n];
    if (!drawFor(room, p)) break;
  }
  settle(room, false);
}

function endRound(room) {
  clearTimeout(room.timer); room.timer = null; room.deadline = null; room.pending = null;
  const scores = room.players.map(p => {
    const s = roundScore(p);
    p.total += s; if (s > p.st.best) p.st.best = s;
    return { id: p.id, score: s, busted: p.status === 'busted', lucky7: room.lucky === p.id };
  });
  room.lastRound = { reason: room.over || 'done', lucky: room.lucky, scores };
  const top = Math.max(...room.players.map(p => p.total));
  const leaders = room.players.filter(p => p.total === top);
  if (top >= room.target && leaders.length === 1) { room.phase = 'gameEnd'; room.votes = { again: new Set(), lobby: new Set() }; room.winner = leaders[0].id; leaders[0].wins = (leaders[0].wins || 0) + 1; }
  else room.phase = 'roundEnd';
  broadcast(room);
}

/* ---------- الأوامر ---------- */
function actHit(room, p) { drawFor(room, p); settle(room, true); broadcast(room); }
function actStay(room, p) { p.status = 'stayed'; log(room, `✋ ${p.name} توقف`, `✋ ${p.name} stayed`); settle(room, true); broadcast(room); }
function actTarget(room, targetId) {
  const q = room.queue.shift();
  resolveAction(room, q.card, byId(room, targetId), q.actor);
  settle(room, room.stage === 'turns'); broadcast(room);
}

/* ---------- اللاعب الآلي ---------- */
function botWantsHit(room, p) {
  if (p.nums.length === 0) return true;
  const pot = roundScore(p);
  const dups = room.deck.filter(c => c.k === 'n' && p.nums.includes(c.v)).length;
  const risk = p.sc ? 0 : dups / Math.max(1, room.deck.length);
  if (p.nums.length >= 6) return risk < 0.25 || p.sc;
  if (pot < 14) return risk < 0.5;
  if (pot < 26) return risk < 0.2;
  return p.sc && risk === 0 && pot < 34;
}
function botTarget(room, actor, pend) {
  const opp = pend.targets.filter(id => id !== actor.id).map(id => byId(room, id));
  const top = list => list.sort((a, b) => b.nums.length - a.nums.length || roundScore(b) - roundScore(a))[0];
  if (pend.card === 'freeze') return roundScore(actor) >= 20 || !opp.length ? actor.id : top(opp).id;
  return opp.length ? top(opp).id : actor.id;
}
function botMove(room) {
  if (room.phase !== 'playing') return;
  if (room.pending) {
    const a = byId(room, room.pending.actor);
    return actTarget(room, botTarget(room, a, room.pending));
  }
  const p = room.players[room.turn];
  if (botWantsHit(room, p)) actHit(room, p); else actStay(room, p);
}
function schedule(room) {
  clearTimeout(room.timer);
  if (room.phase !== 'playing') return;
  const actor = room.pending ? byId(room, room.pending.actor) : room.players[room.turn];
  const delay = isAuto(actor) ? BOT_DELAY_MS : room.turnMs;
  room.deadline = isAuto(actor) ? null : Date.now() + delay;
  room.timer = setTimeout(() => botMove(room), delay);
}

/* ---------- الشبكة ---------- */
const send = (ws, o) => ws.readyState === 1 && ws.bufferedAmount < MAX_BUFFERED && ws.send(JSON.stringify(o));
const ERR = {
  busy: ['الخادم مشغول حالياً، حاول بعد قليل', 'Server is busy, try again shortly'],
  many: ['محاولات كثيرة، انتظر دقيقة ثم أعد المحاولة', 'Too many attempts, wait a minute and retry'],
  nojoin: ['تعذّر الانضمام: الغرفة غير موجودة أو مقفلة', 'Could not join: room not found or locked'],
  seat: ['المقعد لم يعد متاحاً', 'That seat is no longer available'],
  specfull: ['امتلأت أماكن المشاهدة', 'Spectator slots are full'],
};
const err = (ws, k) => send(ws, { t: 'err', m: ERR[k][ws.lang === 'en' ? 1 : 0] });
const cleanName = n => String(n || '').replace(/[<>&"']/g, '').trim().slice(0, 14) || 'لاعب';

// مقبس واحد = عضوية واحدة: نفصل العضوية السابقة بهدوء قبل الربط الجديد
function detach(ws, room, pid) {
  const c = ws.ctx;
  if (!c || (c.room === room && c.pid === pid)) return;
  if (c.spec) { const sp = c.room.specs.find(x => x.id === c.pid); if (sp && sp.ws === ws) dropSpec(c.room, sp); }
  else { const old = byId(c.room, c.pid); if (old && old.ws === ws) leave(ws, c.room, old, true); }
  ws.ctx = null;
}
function dropSpec(room, sp) {
  sessions.delete(sp.token);
  room.specs.splice(room.specs.indexOf(sp), 1);
  if (sp.ws && sp.ws.ctx && sp.ws.ctx.pid === sp.id) sp.ws.ctx = null;
}
function pruneSpecs(room) {
  const now = Date.now();
  for (const sp of room.specs.slice()) if (!sp.connected && now - sp.discAt > 5 * 60 * 1000) dropSpec(room, sp);
}
function attachSpec(ws, room, sp) {
  detach(ws, room, sp.id);
  if (sp.ws && sp.ws !== ws) { try { sp.ws.close(); } catch {} }
  sp.ws = ws; sp.connected = true; sp.discAt = 0; ws.ctx = { room, pid: sp.id, spec: true };
  send(ws, { t: 'joined', token: sp.token, code: room.code });
  send(ws, { t: 'chathist', list: room.chat.slice(-30) });
  broadcast(room);
}
// الانتقال من مشاهد إلى لاعب في لعبة جديدة أو اللوبي
function promoteSpecs(room) {
  pruneSpecs(room);
  for (const sp of room.specs.slice()) {
    if (room.players.length >= MAX_PLAYERS) break;
    if (!sp.connected || !sp.ws) continue;
    const ws = sp.ws; dropSpec(room, sp);
    const p = addPlayer(room, sp.name);
    p.ws = ws; p.connected = true; ws.ctx = { room, pid: p.id };
    send(ws, { t: 'joined', token: p.token, code: room.code });
  }
}
const seatOffer = room => room.players.filter(p => p.bot && !p.removed).map(p => ({ id: p.id, name: p.name.replace(/ \((آلي|bot)\)$/, ''), total: p.total, cards: p.nums.length + p.mods.length + (p.sc ? 1 : 0), busted: p.status === 'busted' }));

function attach(ws, room, p) {
  detach(ws, room, p.id);
  if (p.ws && p.ws !== ws) { try { p.ws.close(); } catch {} }
  p.ws = ws; p.connected = true; p.discAt = 0; ws.ctx = { room, pid: p.id };
  clearTimeout(room.cleanup);
  send(ws, { t: 'joined', token: p.token, code: room.code });
  send(ws, { t: 'chathist', list: room.chat.slice(-30) });
  broadcast(room);
}

function onMessage(ws, raw) {
  let m; try { m = JSON.parse(raw); } catch { return; }
  if (m && (m.lang === 'en' || m.lang === 'ar')) ws.lang = m.lang;
  if (m.t === 'ping') return send(ws, { t: 'pong' });
  if (m.t === 'lang') { if (ws.ctx) broadcast(ws.ctx.room); return; }
  if (m.t === 'create') {
    if (rooms.size >= MAX_ROOMS) return err(ws, 'busy');
    const room = makeRoom(); if (!room) return err(ws, 'busy');
    const p = addPlayer(room, cleanName(m.name)); room.hostId = p.id;
    return attach(ws, room, p);
  }
  if (m.t === 'join') {
    if (joinBlocked(ws.ip)) return err(ws, 'many');
    const room = rooms.get(String(m.code || '').toUpperCase().trim());
    if (!room || room.locked) {
      joinFail(ws.ip);   // رسالة موحّدة: لا تكشف وجود الغرفة أو قفلها
      return err(ws, 'nojoin');
    }
    if (room.phase === 'lobby' && room.players.length < MAX_PLAYERS) return attach(ws, room, addPlayer(room, cleanName(m.name)));
    joinFail(ws.ip);   // عرض: مقاعد شاغرة أو مشاهدة
    return send(ws, { t: 'offer', code: room.code, seats: room.phase === 'lobby' ? [] : seatOffer(room), name: cleanName(m.name) });
  }
  if (m.t === 'take' || m.t === 'spectate') {
    if (joinBlocked(ws.ip)) return err(ws, 'many');
    const room = rooms.get(String(m.code || '').toUpperCase().trim());
    if (!room || room.locked) { joinFail(ws.ip); return err(ws, 'nojoin'); }
    if (m.t === 'take') {
      const p = room.phase !== 'lobby' && byId(room, m.seat);
      if (!p || !p.bot || p.removed) return err(ws, 'seat');
      p.bot = false; p.wasHuman = false; p.name = cleanName(m.name); p.wins = 0; p.token = uid() + uid();
      p.connected = true; p.voice = false; p.muted = false; p.forced = false;
      sessions.set(p.token, { room, pid: p.id });
      log(room, `👤 ${p.name} أخذ مقعداً وأكمل اللعب`, `👤 ${p.name} took a seat and kept playing`);
      attach(ws, room, p);
      if (room.phase === 'playing') schedule(room);
      return;
    }
    pruneSpecs(room);
    if (room.specs.filter(x => x.connected).length >= MAX_SPECS) return err(ws, 'specfull');
    const sp = { id: uid(), token: uid() + uid(), name: cleanName(m.name), spec: true, ws: null, connected: true, discAt: 0, voice: false, allowVoice: room.specAllow };
    room.specs.push(sp); sessions.set(sp.token, { room, pid: sp.id, spec: true });
    return attachSpec(ws, room, sp);
  }
  if (m.t === 'rejoin') {
    const s = sessions.get(m.token);
    if (s && s.spec) {
      const sp = rooms.has(s.room.code) && s.room.specs.find(x => x.id === s.pid);
      return sp ? attachSpec(ws, s.room, sp) : send(ws, { t: 'gone' });
    }
    const p = s && s.room.players.find(x => x.id === s.pid);
    if (!p || !rooms.has(s.room.code)) return send(ws, { t: 'gone' });
    return attach(ws, s.room, p);
  }
  const ctx = ws.ctx; if (!ctx) return;
  if (ctx.spec) {   // المشاهد: لا يملك إلا المغادرة
    const sp = ctx.room.specs.find(x => x.id === ctx.pid);
    if (!sp) return;
    if (m.t === 'leave') { dropSpec(ctx.room, sp); ws.ctx = null; send(ws, { t: 'gone' }); broadcast(ctx.room); }
    else if (m.t === 'react' || m.t === 'chat') chatReact(ctx.room, sp, m, ws);
    else if (m.t === 'voice') { sp.voice = !!m.on && sp.allowVoice !== false; broadcast(ctx.room); }   // استماع فقط
    else if (m.t === 'rtc') {
      const data = validRtc(m.data), t = byId(ctx.room, m.to);
      if (data && t && t.ws && !t.removed && t.voice && sp.voice && sp.allowVoice !== false) send(t.ws, { t: 'rtc', from: sp.id, data });
    }
    return;
  }
  const room = ctx.room; const me = byId(room, ctx.pid); if (!me || me.removed) return;
  const isHost = hostOf(room)?.id === me.id;

  switch (m.t) {
    case 'bot':
      if (room.phase === 'lobby' && isHost && room.players.length < MAX_PLAYERS) {
        const n = room.players.filter(p => p.bot).length + 1;
        addPlayer(room, isEn(me) ? `Bot ${n}` : `آلي ${n}`, true); broadcast(room);
      }
      break;
    case 'kick': {
      const t = byId(room, m.id);
      if (!isHost || !t || t.id === me.id || t.removed) break;
      if (room.phase === 'lobby') {
        room.players.splice(room.players.indexOf(t), 1);
        if (t.ws) { send(t.ws, { t: 'kicked' }); t.ws.ctx = null; }
        sessions.delete(t.token); promoteSpecs(room); broadcast(room);
      } else {
        // أثناء اللعب: يكمل لاعب آلي الجولة الحالية، ثم يُزال من الغرفة عند بدء الجولة التالية
        log(room, `🚫 ${t.name} طُرد من اللعبة`, `🚫 ${t.name} was kicked`);
        t.removed = true; t.voice = false;
        if (!t.bot) { if (t.ws) { send(t.ws, { t: 'kicked' }); t.ws.ctx = null; t.ws = null; } sessions.delete(t.token); t.wasHuman = true; t.bot = true; t.connected = false; t.name += isEn(me) ? ' (bot)' : ' (آلي)'; }
        if (room.phase === 'playing') schedule(room);
        broadcast(room);
      }
      break;
    }
    case 'transferhost': {   // نقل الإدارة يدوياً إلى لاعب بشري متصل
      const t = byId(room, m.id);
      if (!isHost || !t || t.bot || t.removed || !t.connected || t.id === me.id) break;
      room.hostId = t.id;
      log(room, `👑 ${me.name} نقل الإدارة إلى ${t.name}`, `👑 ${me.name} made ${t.name} the host`); emit(room, { k: 'host', actor: t.id });
      broadcast(room); break;
    }
    case 'start':
      if (room.phase === 'lobby' && isHost && room.players.length >= 2) {
        startGame(room); broadcast(room);
      }
      break;
    case 'next':
      if (room.phase === 'roundEnd') { if (!purgeRemoved(room)) startRound(room); broadcast(room); }
      break;
    case 'again':
      if (room.phase === 'gameEnd' && isHost) {   // لعبة جديدة بنفس اللاعبين مباشرةً
        prepareNext(room);
        if (room.players.length >= 2) { room.log = []; startGame(room); } else toLobby(room);
        broadcast(room);
      }
      break;
    case 'vote':
      if (room.phase === 'gameEnd' && me.connected && (m.k === 'again' || m.k === 'lobby')) {
        const other = m.k === 'again' ? 'lobby' : 'again';
        if (room.votes[m.k].has(me.id)) room.votes[m.k].delete(me.id); else { room.votes[m.k].add(me.id); room.votes[other].delete(me.id); }
        if (!checkVotes(room)) broadcast(room);
      }
      break;
    case 'tolobby':
      if (room.phase === 'gameEnd' && isHost) { prepareNext(room); toLobby(room); broadcast(room); }
      break;
    case 'settings':   // المضيف فقط وفي اللوبي
      if (isHost && room.phase === 'lobby') {
        if ([100, 150, 200, 300].includes(m.target)) room.target = m.target;
        if ([20000, 30000, 45000, 60000, 90000].includes(m.turnMs)) room.turnMs = m.turnMs;
        broadcast(room);
      }
      break;
    case 'chaton':
      if (isHost) { room.chatOn = !!m.on; broadcast(room); }
      break;
    case 'react': case 'chat': chatReact(room, me, m, ws); break;
    case 'lock':
      if (isHost) { room.locked = !!m.on; broadcast(room); }
      break;
    case 'specvoice': {   // المضيف يسمح/يمنع استماع المشاهدين (id = 'all' للجميع)
      if (!isHost) break;
      const on = !!m.on;
      const list = m.id === 'all' ? room.specs : room.specs.filter(x => x.id === m.id);
      if (m.id === 'all') room.specAllow = on;
      for (const x of list) { x.allowVoice = on; if (!on) x.voice = false; }
      broadcast(room); break;
    }
    case 'kickspec': {
      const sp = isHost && room.specs.find(x => x.id === m.id);
      if (sp) { if (sp.ws) { send(sp.ws, { t: 'kicked' }); } dropSpec(room, sp); broadcast(room); }
      break;
    }
    case 'hit': case 'stay':
      if (room.phase === 'playing' && !room.pending && room.players[room.turn].id === me.id && me.status === 'active')
        (m.t === 'hit' ? actHit : actStay)(room, me);
      break;
    case 'target':
      if (room.phase === 'playing' && room.pending && room.pending.actor === me.id && room.pending.targets.includes(m.id))
        actTarget(room, m.id);
      break;
    case 'rename':   // تغيير الاسم في غرفة الانتظار فقط
      if (room.phase === 'lobby') { me.name = cleanName(m.name); broadcast(room); }
      break;
    case 'voice':
      me.voice = !!m.on; me.muted = me.voice && (!!m.muted || me.forced); broadcast(room); break;
    case 'hostmute': {   // المضيف يكتم/يفك كتم لاعب (أو الجميع بـ id = 'all')
      if (!isHost) break;
      const list = m.id === 'all' ? room.players.filter(p => !p.bot && p.id !== me.id) : [byId(room, m.id)].filter(p => p && !p.bot && p.id !== me.id);
      for (const t of list) { t.forced = !!m.on; if (t.forced && t.voice) t.muted = true; }
      broadcast(room); break;
    }
    case 'rtc': {
      const t = byId(room, m.to);
      const data = validRtc(m.data);
      if (data && t && t.ws && !t.removed && me.voice && t.voice) send(t.ws, { t: 'rtc', from: me.id, data });
      else if (data && !t) {
        const sp = room.specs.find(x => x.id === m.to);
        if (sp && sp.ws && sp.connected && sp.voice && sp.allowVoice !== false && me.voice) send(sp.ws, { t: 'rtc', from: me.id, data });
      }
      break;
    }
    case 'leave': leave(ws, room, me); break;
  }
}

const REACTS = ['👏', '😂', '😱', '😎', '🔥', '😢', '🤝', '🍀'];
const cleanChat = t => typeof t !== 'string' ? '' : String(t).replace(/[\u0000-\u001f\u007f<>&"']/g, ' ').replace(/(https?:\/\/|www\.)\S+/gi, '…').replace(/\s+/g, ' ').trim().slice(0, 80);
function chatReact(room, who, m, ws) {   // who: لاعب أو مشاهد
  const now = Date.now();
  if (m.t === 'react') {
    if (!REACTS.includes(m.e) || now - (who.lastReact || 0) < 1200) return;
    who.lastReact = now;
    return fanout(room, { t: 'react', from: who.id, e: m.e });
  }
  if (!room.chatOn || now - (who.lastChat || 0) < 900) return;
  const text = cleanChat(m.text); if (!text) return;
  who.lastChat = now;
  const msg = { id: ++room.evId, from: who.id, name: who.name, spec: !!who.spec, text };
  room.chat.push(msg); if (room.chat.length > 40) room.chat.shift();
  fanout(room, { t: 'chat', m: msg });
}
function fanout(room, o) {
  for (const p of room.players) if (!p.bot && p.ws) send(p.ws, o);
  for (const sp of room.specs) if (sp.connected && sp.ws) send(sp.ws, o);
}
function leave(ws, room, me, quiet = false) {
  sessions.delete(me.token); ws.ctx = null; me.voice = false;
  if (room.phase === 'lobby') { room.players.splice(room.players.indexOf(me), 1); if (humans(room).length) promoteSpecs(room); }
  else { me.wasHuman = true; me.bot = true; me.connected = false; me.name += isEn(me) ? ' (bot)' : ' (آلي)'; }
  if (!quiet) send(ws, { t: 'gone' });
  if (!humans(room).length) return destroy(room);
  checkEmpty(room);
  if (room.phase === 'gameEnd' && checkVotes(room)) return;
  if (room.phase === 'playing') schedule(room);   // يتولى اللاعب الآلي دوره إن كان دوره
  broadcast(room);                                // وينتقل المضيف تلقائياً إن كان هو الخارج
}
function checkEmpty(room, immediate = true) {
  if (humans(room).some(p => p.connected)) return;
  if (room.phase === 'lobby' && immediate) return destroy(room);
  clearTimeout(room.cleanup);
  room.cleanup = setTimeout(() => { if (!humans(room).some(p => p.connected)) destroy(room); }, 10 * 60 * 1000);
}
function destroy(room) {
  clearTimeout(room.timer); clearTimeout(room.cleanup);
  for (const p of room.players) sessions.delete(p.token);
  for (const sp of room.specs) { sessions.delete(sp.token); if (sp.ws) { send(sp.ws, { t: 'gone' }); if (sp.ws.ctx && sp.ws.ctx.room === room) sp.ws.ctx = null; } }
  room.specs = [];
  rooms.delete(room.code);
}

/* ---------- HTTP + WebSocket ---------- */
const STATIC = {   // قائمة بيضاء ثابتة للملفات (PWA)
  '/manifest.webmanifest': ['manifest.webmanifest', 'application/manifest+json'],
  '/sw.js': ['sw.js', 'text/javascript; charset=utf-8'],
  '/icon-192.png': ['icon-192.png', 'image/png'],
  '/icon-512.png': ['icon-512.png', 'image/png'],
  '/apple-touch-icon.png': ['apple-touch-icon.png', 'image/png'],
};
const server = http.createServer((req, res) => {
  const u = String(req.url || '/').split('?')[0];
  if (u === '/healthz') { res.end('ok'); return; }
  const st = STATIC[u];
  if (st) {
    res.writeHead(200, { 'content-type': st[1], 'cache-control': 'no-cache' });
    fs.createReadStream(path.join(__dirname, st[0])).on('error', () => res.end()).pipe(res);
    return;
  }
  res.writeHead(200, { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-cache' });
  fs.createReadStream(path.join(__dirname, 'index.html')).pipe(res);
});
const wss = new WebSocketServer({ server, maxPayload: 16384 });
wss.on('connection', (ws, req) => {
  const xf = String(req.headers['x-forwarded-for'] || '').split(',')[0].trim();
  ws.ip = xf || req.socket.remoteAddress || '?';
  const n = (ipConns.get(ws.ip) || 0) + 1;
  if (n > MAX_CONN_PER_IP) return ws.terminate();
  ipConns.set(ws.ip, n);
  ws.on('close', () => { const k = (ipConns.get(ws.ip) || 1) - 1; k ? ipConns.set(ws.ip, k) : ipConns.delete(ws.ip); });
  ws.bucket = BUCKET_CAP; ws.bt = Date.now(); ws.strikes = 0;
  ws.on('error', () => { try { ws.terminate(); } catch {} });
  ws.isAlive = true; ws.on('pong', () => { ws.isAlive = true; });
  ws.on('message', raw => {
    const now = Date.now(); ws.bucket = Math.min(BUCKET_CAP, ws.bucket + (now - ws.bt) * BUCKET_RATE / 1000); ws.bt = now;
    if (ws.bucket < 1) { if (++ws.strikes > 200) ws.terminate(); return; }
    ws.bucket -= 1;
    try { onMessage(ws, raw.toString()); } catch (e) { console.error(e); } });
  ws.on('close', () => {
    const c = ws.ctx; if (!c) return;
    if (c.spec) { const sp = c.room.specs.find(x => x.id === c.pid); if (sp && sp.ws === ws) { sp.connected = false; sp.voice = false; sp.discAt = Date.now(); if (rooms.has(c.room.code)) broadcast(c.room); } return; }
    const p = byId(c.room, c.pid); if (!p || p.ws !== ws) return;
    p.connected = false; p.voice = false; p.discAt = Date.now();
    setTimeout(() => { if (rooms.has(c.room.code)) broadcast(c.room); }, HOST_GRACE_MS + 500);
    checkEmpty(c.room, false);
    if (rooms.has(c.room.code)) { if (!checkVotes(c.room)) broadcast(c.room); if (c.room.phase === 'playing') schedule(c.room); }
  });
});
setInterval(() => wss.clients.forEach(ws => { if (!ws.isAlive) return ws.terminate(); ws.isAlive = false; ws.ping(); }), 25000);

server.listen(PORT, () => console.log(`Sabaa Awraq server on http://localhost:${PORT}`));
