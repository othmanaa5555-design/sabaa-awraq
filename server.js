// سبع ورقات — خادم اللعب الجماعي (Node.js + WebSocket)
// الخادم هو المرجع: يسحب البطاقات ويحسب النقاط، والعملاء يرسلون الأوامر فقط.
import http from 'http';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { fileURLToPath } from 'url';
import { WebSocketServer } from 'ws';

const PORT = process.env.PORT || 3000;
const FAST = process.env.SABAA_TEST === '1';   // وضع الاختبارات التلقائية فقط
const TARGET = FAST ? 15 : 200;           // نقاط الفوز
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
const HUMAN_TURN_MS = FAST ? 200 : 45000;  // مهلة الدور للاعب البشري قبل اللعب التلقائي
const BOT_DELAY_MS = FAST ? 30 : 1000;
const NEXT_MS = 10000;        // مهلة بدء الجولة التالية تلقائياً بعد نافذة النتائج
const AWAY_AFTER = 2;         // مرات انتهاء المهلة المتتالية قبل اعتبار اللاعب بعيداً عن الجهاز
const __dirname = path.dirname(fileURLToPath(import.meta.url));

const rooms = new Map();   // code -> room
const sessions = new Map(); // token -> { room, pid }

/* ---------- أدوات ---------- */
const shuffle = a => { for (let i = a.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const uid = () => crypto.randomBytes(6).toString('hex');
const ACTION_AR = { freeze: 'تجميد', triple: 'اسحب ثلاثاً', sc: 'فرصة ثانية', joker: 'جوكر', rev: 'عكس', skip: 'تأجيل', peek: 'كشف', swap: 'تبديل', force: 'إجبار', cut: 'قصّ', steal: 'سرقة', ins: 'تأمين', wheel: 'عجلة الحظ' };
const ACTION_EN = { freeze: 'Ice', triple: 'Triple Draw', sc: 'Shield', joker: 'Joker', rev: 'Reflect', skip: 'Skip', peek: 'Peek', swap: 'Swap', force: 'Force', cut: 'Cut', steal: 'Steal', ins: 'Insure', wheel: 'Lucky Wheel' };

const EXTRA_KEYS = ['joker', 'rev', 'skip', 'peek', 'swap', 'force', 'cut', 'steal', 'ins', 'wheel'], EXTRA_COPIES = 3;   // بطاقات إضافية يختارها المضيف
const noExtras = () => Object.fromEntries(EXTRA_KEYS.map(k => [k, false]));
const deckSize = room => 94 + EXTRA_COPIES * EXTRA_KEYS.filter(k => room.extras[k]).length;
const qCard = q => ({ k: q.kind || 'a', v: q.card });   // بطاقة معلّقة في الطابور → كائن للرمي
function buildDeck(extras = {}) {
  const d = [{ k: 'n', v: 0 }];
  for (let v = 1; v <= 12; v++) for (let i = 0; i < v; i++) d.push({ k: 'n', v });
  for (const m of [2, 4, 6, 8, 10, 'x2']) d.push({ k: 'm', v: m });
  for (const a of ['freeze', 'triple', 'sc']) for (let i = 0; i < 3; i++) d.push({ k: 'a', v: a });
  for (const k of EXTRA_KEYS) if (extras[k]) for (let i = 0; i < EXTRA_COPIES; i++) d.push({ k: 'x', v: k });
  return shuffle(d); // 94 بطاقة + الإضافية المفعّلة
}
const cardName = (c, en) => c.k === 'n' ? String(c.v) : c.k === 'm' ? (c.v === 'x2' ? '×2' : '+' + c.v) : (en ? ACTION_EN : ACTION_AR)[c.v];

function genCode() {
  const L = 'ABCDEFGHJKMNPQRSTUVWXYZ';
  for (let n = 0; n < 200; n++) { let c = ''; for (let i = 0; i < 4; i++) c += L[crypto.randomInt(L.length)]; if (!rooms.has(c)) return c; }
  return null;   // الأكواد شبه ممتلئة: لا حلقة لا نهائية
}

function roundScore(p) {
  if (p.status === 'busted') return p.insScore || 0;   // «تأمين»: نصف النقاط يبقى عند الخسارة
  let s = p.nums.reduce((a, b) => a + b, 0);
  if (p.mods.includes('x2')) s *= 2;
  for (const m of p.mods) if (typeof m === 'number') s += m;
  if (p.nums.length >= 7) s += 15;
  s = Math.max(0, s + (p.bonus || 0));   // «عجلة الحظ»: +10 / −5
  return p.cut ? Math.floor(s / 2) : s;   // «قصّ»: نصف نقاط الجولة
}

/* ---------- الغرف ---------- */
function makeRoom() {
  const code = genCode(); if (!code) return null;
  const room = {
    born: Date.now(), code, players: [], phase: 'lobby', stage: 'deal', deck: [], discard: [],
    turn: 0, dealer: -1, round: 0, pending: null, queue: [], over: null, lucky: null,
    hostId: null, log: [], events: [], evId: 0, timer: null, deadline: null, lastRound: null, winner: null, cleanup: null,
    specs: [], mode: 'solo', winnerTeam: null, locked: false, specAllow: true, extras: noExtras(), peeked: null, keepTurn: null, target: TARGET, turnMs: HUMAN_TURN_MS, nextMs: NEXT_MS, nextAt: null, nextTimer: null, hold: 0, ready: [], chatOn: true, chat: [],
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
const isAuto = p => p.bot || !p.connected || p.away || p.auto;
const emit = (room, ev) => { room.events.push({ id: ++room.evId, ...ev }); if (room.events.length > 12) room.events.shift(); };
const log = (room, ar, en) => { room.log.push([ar, en || ar]); if (room.log.length > 30) room.log.shift(); };
const isEn = x => !!(x && x.ws && x.ws.lang === 'en');

const isTeam = room => room.mode === 'team';
const teamIds = room => [0, 1].map(t => room.players.filter(p => p.team === t));
const teamTotals = room => teamIds(room).map(l => l.reduce((a, p) => a + p.total, 0));
function assignTeam(room, p) { const [a, b] = teamIds(room).map(l => l.filter(q => q !== p).length); p.team = a <= b ? 0 : 1; }
function teamsValid(room) { const [a, b] = teamIds(room).map(l => l.length); return a === b && a >= 2 && a <= 4; }
function balanceTeams(room) { room.players.forEach((p, i) => { p.team = i % 2; }); }   // توزيع متناوب
const newSt = () => ({ busts: 0, lucky7s: 0, freezes: 0, best: 0 });
function addPlayer(room, name, bot = false) {
  const p = { id: uid(), token: uid() + uid(), name, bot, ws: null, connected: !bot, total: 0, wins: 0, wasHuman: false, nums: [], mods: [], sc: false, status: 'out', voice: false, muted: false, forced: false, jk: [], rev: false, skip: false, st: newSt(), lastReact: 0, lastChat: 0 };
  room.players.push(p);
  assignTeam(room, p);
  if (!bot) sessions.set(p.token, { room, pid: p.id });
  return p;
}

function publicState(room, me) {
  const actor = room.phase === 'playing' ? (room.pending ? byId(room, room.pending.actor) : room.players[room.turn]) : null;
  return {
    code: room.code, phase: room.phase, round: room.round, target: room.target, turnMs: room.turnMs, nextMs: room.nextMs, nextIn: room.nextAt ? Math.max(0, room.nextAt - Date.now()) : null,
    cardTotal: FAST ? room.deck.length + room.discard.length + room.queue.length + room.players.reduce((n, p) => n + p.nums.length + p.mods.length + (p.sc ? 1 : 0) + (p.rev ? 1 : 0) + (p.ins ? 1 : 0), 0) : undefined,
    deckSize: FAST ? deckSize(room) : undefined, chatOn: room.chatOn,
    mode: room.mode, winnerTeam: room.winnerTeam,
    you: me.id, spectator: !!me.spec, locked: room.locked, hostId: hostOf(room)?.id,
    specAllow: room.specAllow,
    specs: room.specs.filter(x => x.connected).map(x => ({ id: x.id, name: x.name, voice: !!x.voice, allow: x.allowVoice !== false })), turn: actor?.id || null,
    extras: room.extras, peek: room.peeked && room.peeked.id === me.id ? room.peeked.cards : null,
    deckCount: room.deck.length, discardCount: room.discard.length,
    pending: room.pending, deadline: room.deadline, winner: room.winner,
    players: room.players.map(p => ({
      id: p.id, name: p.name, bot: p.bot, connected: p.connected, total: p.total, wins: p.wins || 0,
      nums: p.nums, mods: p.mods, sc: p.sc, status: p.status, score: roundScore(p), voice: p.voice, muted: p.muted, forced: p.forced, removed: !!p.removed, away: !!p.away, auto: !!p.auto, ready: room.ready.includes(p.id), jk: p.jk, rev: p.rev, team: p.team, ins: !!p.ins, cut: !!p.cut, bonus: p.bonus || 0, skip: p.skip, st: room.phase === 'gameEnd' ? p.st : undefined,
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
  const jk = p.jk.slice();   // أرقام جاءت من بطاقة جوكر تعود جوكر لا رقماً
  for (const v of p.nums) { const i = jk.indexOf(v); if (i >= 0) { jk.splice(i, 1); room.discard.push({ k: 'x', v: 'joker' }); } else room.discard.push({ k: 'n', v }); }
  for (const v of p.mods) room.discard.push({ k: 'm', v });
  if (p.sc) room.discard.push({ k: 'a', v: 'sc' });
  if (p.rev) room.discard.push({ k: 'x', v: 'rev' });
  if (p.ins) room.discard.push({ k: 'x', v: 'ins' });
  p.nums = []; p.mods = []; p.sc = false; p.rev = false; p.ins = false; p.cut = false; p.bonus = 0; p.jk = [];
}
function giveNum(room, p, v) {
  p.nums.push(v);
  if (p.nums.length >= 7) { room.over = 'lucky7'; room.lucky = p.id; log(room, `🎉 ${p.name} حقق سبعة كاملة!`, `🎉 ${p.name} got Lucky Seven!`); emit(room, { k: 'lucky7', actor: p.id }); p.st.lucky7s++; }
}

function applyCard(room, p, c) {
  if (c.k === 'n') {
    if (p.nums.includes(c.v)) {
      if (p.sc) {
        p.sc = false; room.discard.push({ k: 'a', v: 'sc' }, c);
        log(room, `🛡️ ${p.name} سحب ${c.v} مكرراً لكن «فرصة ثانية» أنقذته`, `🛡️ ${p.name} drew a duplicate ${c.v} but Shield saved them`); emit(room, { k: 'scsave', actor: p.id });
      } else {
        const keep = p.ins ? Math.floor(roundScore(p) / 2) : 0;   // «تأمين»: يحتفظ بنصف نقاطه
        if (p.ins) { p.ins = false; room.discard.push({ k: 'x', v: 'ins' }); }
        log(room, `💥 ${p.name} سحب ${c.v} مكرراً وخسر الجولة${keep ? ` (🛟 احتفظ بـ ${keep})` : ''}`, `💥 ${p.name} drew a duplicate ${c.v} and busted${keep ? ` (🛟 kept ${keep})` : ''}`); emit(room, { k: 'bust', actor: p.id, ins: keep || undefined }); p.st.busts++;
        room.discard.push(c);
        discardHand(room, p);
        p.status = 'busted'; p.insScore = keep;
      }
    } else {
      giveNum(room, p, c.v);
    }
  } else if (c.k === 'm') {
    p.mods.push(c.v);
  } else if (c.k === 'x') {
    if (c.v === 'rev') { if (!p.rev) p.rev = true; else room.discard.push(c); }   // «عكس» تبقى معك حتى تُستخدم
    else if (c.v === 'ins') { if (!p.ins) p.ins = true; else room.discard.push(c); }   // «تأمين» تبقى معك حتى الخسارة
    else room.queue.push({ actor: p.id, card: c.v, kind: 'x' });                  // جوكر/تأجيل/كشف/تبديل تُحلّ بعد الحدث الحالي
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

// مدة عرض البطاقة عند العملاء (تُمدَّد بها مهلة الدور التالي حتى ينتهي التحريك قبل أن يستكمل اللعب)
const revealMs = (room, res) => FAST ? 0 : (room.hold ? 0 : 600) + (res === 'ok' ? 1130 : 2500);
function drawFor(room, p, series) {   // series: {i, n} عند «اسحب ثلاثاً» لعرض البطاقات واحدة واحدة
  const c = draw(room);
  if (!c) { room.over = 'nodeck'; return false; }
  log(room, `${p.name} سحب ${cardName(c)}`, `${p.name} drew ${cardName(c, true)}`);
  const dup = c.k === 'n' && p.nums.includes(c.v), res = dup ? (p.sc ? 'save' : 'dup') : 'ok';
  if (series || dup) room.hold += revealMs(room, res);
  if (series || dup)   // حدث عرض للعملاء: البطاقة وحالة اليد قبلها (للتكرار والسحب الثلاثي فقط)
    emit(room, { k: 'draw', actor: p.id, ck: c.k, v: c.v, res, i: series ? series.i : 0, n: series ? series.n : 1, hand: { nums: p.nums.slice(), mods: p.mods.slice(), sc: p.sc, rev: p.rev, jk: p.jk.slice() } });
  applyCard(room, p, c);
  return true;
}

function resolveAction(room, card, target, actorId, kind) {
  room.discard.push({ k: kind || 'a', v: card });
  if (card === 'swap') {
    const actor = byId(room, actorId);
    const a0 = roundScore(actor), b0 = roundScore(target);
    if (target.id !== actor.id) {
      [actor.nums, target.nums] = [target.nums, actor.nums]; [actor.jk, target.jk] = [target.jk, actor.jk];
      log(room, `🔀 ${actor.name} بادل أرقامه مع ${target.name} (${a0}→${roundScore(actor)} و ${b0}→${roundScore(target)})`, `🔀 ${actor.name} swapped numbers with ${target.name} (${a0}→${roundScore(actor)} and ${b0}→${roundScore(target)})`);
      emit(room, { k: 'swap', actor: actor.id, target: target.id, a: [a0, roundScore(actor)], b: [b0, roundScore(target)] });
      for (const w of [actor, target]) if (w.nums.length >= 7 && !room.over) { room.over = 'lucky7'; room.lucky = w.id; log(room, `🎉 ${w.name} حقق سبعة كاملة!`, `🎉 ${w.name} got Lucky Seven!`); emit(room, { k: 'lucky7', actor: w.id }); w.st.lucky7s++; }
    } else log(room, `🔀 ${actor.name} بادل مع نفسه (لا تغيير)`, `🔀 ${actor.name} swapped with themselves (no change)`);
    return;
  }
  if (card === 'cut' || card === 'steal') {
    const actor = byId(room, actorId);
    if (!actor || target.id === actor.id || target.status !== 'active') { log(room, `${ACTION_AR[card]}: لا هدف مناسب`, `${ACTION_EN[card]}: no valid target`); return; }
    if (card === 'cut') {
      const b0 = roundScore(target); target.cut = true;
      log(room, `✂️ ${actor.name} قصّ نقاط ${target.name} إلى النصف (${b0}→${roundScore(target)})`, `✂️ ${actor.name} halved ${target.name}'s points (${b0}→${roundScore(target)})`);
      emit(room, { k: 'cut', actor: actor.id, target: target.id, a: [b0, roundScore(target)] });
    } else {
      const cand = target.nums.filter(v => !actor.nums.includes(v) && !target.jk.includes(v));
      if (!cand.length) { log(room, `🧲 ${actor.name} لم يجد ما يسرقه من ${target.name}`, `🧲 ${actor.name} found nothing to steal from ${target.name}`); emit(room, { k: 'steal', actor: actor.id, target: target.id, v: null }); return; }
      const v = cand[crypto.randomInt(cand.length)];
      target.nums.splice(target.nums.indexOf(v), 1); giveNum(room, actor, v);
      log(room, `🧲 ${actor.name} سرق ${v} من ${target.name}`, `🧲 ${actor.name} stole ${v} from ${target.name}`);
      emit(room, { k: 'steal', actor: actor.id, target: target.id, v });
    }
    return;
  }
  emit(room, { k: card, actor: actorId, target: target.id });
  if ((card === 'freeze' || card === 'triple' || card === 'force') && target.rev && target.id !== actorId) {   // «عكس»: الأثر يرتد على صاحبه
    const caster = byId(room, actorId);
    if (caster && caster.status === 'active') {
      target.rev = false; room.discard.push({ k: 'x', v: 'rev' });
      log(room, `↩️ ${target.name} عكس البطاقة على ${caster.name}!`, `↩️ ${target.name} reflected it back onto ${caster.name}!`);
      emit(room, { k: 'reflect', actor: target.id, target: caster.id, card });
      target = caster;
    }
  }
  if (card === 'freeze') {
    target.status = 'frozen'; if (target.id !== actorId) { const a = byId(room, actorId); if (a) a.st.freezes++; }
    log(room, `🧊 ${target.name} تم تجميده وحفظ نقاطه`, `🧊 ${target.name} was frozen and banked their points`);
  } else if (card === 'force') {
    log(room, `🎯 ${target.name} أُجبر على سحب بطاقة`, `🎯 ${target.name} was forced to draw a card`);
    if (target.status === 'active' && !room.over) drawFor(room, target);
  } else if (card === 'skip') {
    target.skip = true;
    log(room, `⏳ ${target.name} سيتخطى دوره القادم`, `⏳ ${target.name} will skip their next turn`);
  } else {
    log(room, `📥 ${target.name} يسحب ثلاث بطاقات`, `📥 ${target.name} draws three cards`);
    for (let i = 0; i < 3; i++) {
      if (target.status !== 'active' || room.over) break;
      if (!drawFor(room, target, { i, n: 3 })) break;
    }
  }
}
function resolveWheel(room, p) {
  room.discard.push({ k: 'x', v: 'wheel' });
  const sc0 = p.sc, st0 = p.status;
  let r = crypto.randomInt(4);   // 0: +10 · 1: −5 · 2: درع · 3: تجميد النفس
  if (r === 2) {
    let i = room.deck.findIndex(c => c.k === 'a' && c.v === 'sc'), src = room.deck;
    if (i < 0) { i = room.discard.findIndex(c => c.k === 'a' && c.v === 'sc'); src = room.discard; }
    if (i >= 0 && !p.sc) { src.splice(i, 1); p.sc = true; } else r = 0;   // لا درع متاح: يتحول إلى +10
  }
  const res = ['plus', 'minus', 'shield', 'freeze'][r];
  if (r === 0) p.bonus = (p.bonus || 0) + 10;
  else if (r === 1) p.bonus = (p.bonus || 0) - 5;
  else if (r === 3) p.status = 'frozen';
  const txt = [['+10 نقاط', '+10 points'], ['−5 نقاط', '−5 points'], ['«فرصة ثانية» 🛡️', 'a Shield 🛡️'], ['تجميد نفسه 🧊', 'freezing themselves 🧊']][r];
  log(room, `🎡 ${p.name} دار العجلة فخرج: ${txt[0]}`, `🎡 ${p.name} spun the wheel: ${txt[1]}`);
  room.hold += FAST ? 0 : 4800;   // دوران العجلة عند العملاء
  emit(room, { k: 'wheel', actor: p.id, res, d: r === 0 ? 10 : r === 1 ? -5 : 0, sc0, st0 });
}
const jokerOptions = p => { const o = []; for (let v = 1; v <= 12; v++) if (!p.nums.includes(v)) o.push(v); return o; };
function applyJoker(room, p, v) {
  giveNum(room, p, v); p.jk.push(v);
  log(room, `🃏 ${p.name} استخدم الجوكر كرقم ${v}`, `🃏 ${p.name} used the Joker as ${v}`); emit(room, { k: 'joker', actor: p.id, v });
}
function resolvePeek(room, p) {
  const top = room.deck.slice(-3).reverse();
  room.peeked = { id: p.id, cards: top.map(c => ({ k: c.k, v: c.v })) };
  log(room, `🔍 ${p.name} اطّلع على أول 3 بطاقات`, `🔍 ${p.name} peeked at the top 3 cards`); emit(room, { k: 'peek', actor: p.id });
  room.discard.push({ k: 'x', v: 'peek' });
  if (room.stage === 'turns' && room.players[room.turn]?.id === p.id) room.keepTurn = p.id;   // يبقى الدور له ليقرّر بعد الاطلاع
}

function nextActive(room, from) {
  const n = room.players.length;
  for (let i = 1; i <= n; i++) {
    const idx = (from + i) % n, p = room.players[idx];
    if (p.status !== 'active') continue;
    if (p.skip) { p.skip = false; log(room, `⏳ ${p.name} تخطّى دوره`, `⏳ ${p.name} skipped their turn`); continue; }
    return idx;
  }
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
      room.queue.shift(); room.discard.push(qCard(q));
    }
    if (!room.queue.length) break;
    const q = room.queue[0];
    if (q.card === 'peek') { room.queue.shift(); resolvePeek(room, byId(room, q.actor)); continue; }
    if (q.card === 'joker') {
      room.pending = { actor: q.actor, card: 'joker', kind: 'value', options: jokerOptions(byId(room, q.actor)), targets: [] };
      return schedule(room);
    }
    if (q.card === 'wheel') { room.queue.shift(); resolveWheel(room, byId(room, q.actor)); continue; }
    let targets = room.players.filter(p => p.status === 'active');
    if (q.card === 'cut' || q.card === 'steal') targets = targets.filter(p => p.id !== q.actor);   // لا تُوجَّه إلى نفسك
    if (!targets.length) { room.queue.shift(); room.discard.push(qCard(q)); log(room, `${ACTION_AR[q.card]}: لا هدف مناسب`, `${ACTION_EN[q.card]}: no valid target`); continue; }
    if (targets.length === 1) { room.queue.shift(); resolveAction(room, q.card, targets[0], q.actor, q.kind); continue; }
    room.pending = { actor: q.actor, card: q.card, kind: 'target', targets: targets.map(p => p.id) };
    return schedule(room);
  }
  room.pending = null;
  const keep = room.keepTurn && room.players[room.turn]?.id === room.keepTurn && room.players[room.turn].status === 'active';
  room.keepTurn = null;
  if (room.stage === 'deal') { room.stage = 'turns'; room.turn = room.dealer; moveTurn = true; }
  if (!room.players.some(p => p.status === 'active')) return endRound(room);
  if ((moveTurn && !keep) || room.players[room.turn].status !== 'active') room.turn = nextActive(room, room.turn);
  schedule(room);
}

// يزيل المطرودين قبل جولة جديدة؛ يرجع true إذا انتهت اللعبة لقلّة اللاعبين
function purgeRemoved(room) {
  if (room.players.some(p => p.removed)) {
    let kept = 0;
    for (let i = 0; i <= room.dealer && i < room.players.length; i++) if (!room.players[i].removed) kept++;
    for (const p of room.players) if (p.removed) discardHand(room, p);   // لا تضيع بطاقات المطرود
    room.players = room.players.filter(p => !p.removed);
    room.dealer = kept - 1;
  }
  if (room.phase === 'roundEnd' && isTeam(room) && room.players.length >= 2 && (!teamIds(room)[0].length || !teamIds(room)[1].length)) {
    const w = teamIds(room)[0].length ? 0 : 1; room.phase = 'gameEnd'; room.winnerTeam = w; room.winner = teamIds(room)[w][0]?.id || null; return true;
  }
  if (room.phase === 'roundEnd' && room.players.length < 2) { room.phase = 'gameEnd'; room.winner = room.players[0]?.id || null; return true; }
  return false;
}
function interleaveTeams(room) {   // المقاعد بالتناوب بين الفريقين: دور كل لاعب يتبعه لاعب من الفريق الآخر
  const [a, b] = teamIds(room), out = [];
  for (let i = 0; i < Math.max(a.length, b.length); i++) { if (a[i]) out.push(a[i]); if (b[i]) out.push(b[i]); }
  room.players = out;
}
function startGame(room) {
  room.winnerTeam = null;
  if (isTeam(room)) interleaveTeams(room);
  room.deck = buildDeck(room.extras); room.discard = []; room.dealer = -1; room.round = 0;
  room.queue = []; room.pending = null; room.peeked = null; room.keepTurn = null;
  room.players.forEach(p => { p.nums = []; p.mods = []; p.sc = false; p.rev = false; p.ins = false; p.cut = false; p.bonus = 0; p.insScore = 0; p.jk = []; p.skip = false; });   // أوراق اللعبة السابقة لا تُنقل إلى المكدس الجديد (كانت تُكرِّر البطاقات)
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
  clearTimeout(room.timer); clearTimeout(room.nextTimer); room.nextAt = null;
  room.peeked = null; room.keepTurn = null; room.ready = []; room.stage = null; room.over = null; room.lucky = null; room.deadline = null;
  room.phase = 'lobby'; room.winner = null; room.winnerTeam = null; room.log = []; room.lastRound = null; room.pending = null; room.queue = [];
  room.players.forEach(p => { p.total = 0; p.nums = []; p.mods = []; p.sc = false; p.rev = false; p.ins = false; p.cut = false; p.bonus = 0; p.insScore = 0; p.jk = []; p.skip = false; p.auto = false; p.status = 'out'; });
}
// موافقة الجميع على الجولة التالية: كل لاعب بشري متصل وغير غائب يجب أن يضغط «جاهز»؛ الآليون موافقون تلقائياً
const needsReady = room => room.players.filter(p => !p.bot && !p.removed && p.connected && !p.away && !p.auto);
function checkReady(room) {
  if (room.phase !== 'roundEnd') return;
  const need = needsReady(room);
  if (need.length && need.every(p => room.ready.includes(p.id))) { if (!purgeRemoved(room)) startRound(room); broadcast(room); }
}
function armNext(room) {   // بدء الجولة التالية تلقائياً بعد المهلة (الخادم صاحب الوقت)
  clearTimeout(room.nextTimer); room.nextAt = null; room.ready = [];
  if (!room.nextMs) { room.hold = 0; return; }
  const wait = (FAST ? 0 : 2400) + room.nextMs + room.hold, r = room.round; room.hold = 0;   // 2.4ث = انتظار العميل قبل ظهور النتائج
  room.nextAt = Date.now() + wait;
  room.nextTimer = setTimeout(() => {
    if (!rooms.has(room.code) || room.phase !== 'roundEnd' || room.round !== r) return;
    room.nextAt = null; if (!purgeRemoved(room)) startRound(room); broadcast(room);
  }, wait);
}
function startRound(room) {
  clearTimeout(room.nextTimer); room.nextAt = null; room.ready = []; room.hold = 0;
  for (const p of room.players) discardHand(room, p);
  for (const q of room.queue) room.discard.push(qCard(q));
  room.peeked = null; room.keepTurn = null; room.players.forEach(p => { p.skip = false; });   // بطاقات أكشن معلّقة عند انتهاء الجولة لا تضيع
  room.round++; room.over = null; room.lucky = null; room.queue = []; room.pending = null;
  room.stage = 'deal'; room.phase = 'playing'; room.lastRound = null;
  if (room.deck.length < 20 && room.discard.length) { room.deck = shuffle(room.deck.concat(room.discard)); room.discard = []; }
  room.dealer = (room.dealer + 1) % room.players.length;
  for (const p of room.players) { p.status = 'active'; p.insScore = 0; }
  log(room, `— الجولة ${room.round} —`, `— Round ${room.round} —`);
  const n = room.players.length;
  for (let i = 1; i <= n && !room.over; i++) {
    const p = room.players[(room.dealer + i) % n];
    if (!drawFor(room, p)) break;
  }
  settle(room, false);
}

function checkDeck(room, where) {   // فحص سلامة المجموعة: يجب أن يبقى مجموع البطاقات ثابتاً (94 + الإضافية)
  const n = room.deck.length + room.discard.length + room.queue.length + room.players.reduce((a, p) => a + p.nums.length + p.mods.length + (p.sc ? 1 : 0) + (p.rev ? 1 : 0) + (p.ins ? 1 : 0), 0);
  const want = deckSize(room);
  if (n !== want) console.warn(`[deck] room ${room.code} @${where}: ${n} بطاقة بدل ${want}`);
  return n === want;
}
function endRound(room) {
  checkDeck(room, 'endRound');
  clearTimeout(room.timer); room.timer = null; room.deadline = null; room.pending = null;
  const scores = room.players.map(p => {
    const s = roundScore(p);
    p.total += s; if (s > p.st.best) p.st.best = s;
    return { id: p.id, score: s, busted: p.status === 'busted', lucky7: room.lucky === p.id };
  });
  room.lastRound = { reason: room.over || 'done', lucky: room.lucky, scores };
  if (isTeam(room)) {   // الفوز للفريق: مجموع نقاط أعضائه
    const tt = teamTotals(room), topT = Math.max(tt[0], tt[1]);
    if (topT >= room.target && tt[0] !== tt[1]) {
      const w = tt[0] > tt[1] ? 0 : 1, mem = teamIds(room)[w];
      room.phase = 'gameEnd'; room.winnerTeam = w; room.winner = mem.slice().sort((a, b) => b.total - a.total)[0].id; mem.forEach(p => { p.wins = (p.wins || 0) + 1; });
    } else { room.phase = 'roundEnd'; armNext(room); }
    return broadcast(room);
  }
  const top = Math.max(...room.players.map(p => p.total));
  const leaders = room.players.filter(p => p.total === top);
  if (top >= room.target && leaders.length === 1) { room.phase = 'gameEnd'; room.winner = leaders[0].id; leaders[0].wins = (leaders[0].wins || 0) + 1; }
  else { room.phase = 'roundEnd'; armNext(room); }
  broadcast(room);
}

/* ---------- الأوامر ---------- */
function actHit(room, p) { room.peeked = null; drawFor(room, p); settle(room, true); broadcast(room); }
function actStay(room, p) { room.peeked = null; p.status = 'stayed'; log(room, `✋ ${p.name} توقف`, `✋ ${p.name} stayed`); settle(room, true); broadcast(room); }
function actValue(room, v) {
  const q = room.queue.shift();
  applyJoker(room, byId(room, q.actor), v);
  settle(room, room.stage === 'turns'); broadcast(room);
}
function actTarget(room, targetId) {
  const q = room.queue.shift();
  resolveAction(room, q.card, byId(room, targetId), q.actor, q.kind);
  settle(room, room.stage === 'turns'); broadcast(room);
}

/* ---------- اللاعب الآلي ---------- */
function botWantsHit(room, p) {
  if (p.nums.length === 0) return true;
  const pot = roundScore(p);
  if (pot > 0 && p.total + pot >= room.target) return false;   // الفوز مضمون الآن: توقف
  const nx = room.peeked && room.peeked.id === p.id ? room.peeked.cards[0] : null;   // اطّلع على البطاقة القادمة
  if (nx && nx.k === 'n' && p.nums.includes(nx.v) && !p.sc) return false;
  const lead = Math.max(0, ...room.players.filter(q => q.id !== p.id).map(q => q.total));
  const behind = lead - p.total;                               // موجب = متأخر عن المتصدر
  const k = behind > 60 ? 1.5 : behind > 25 ? 1.2 : behind < -40 ? .75 : 1;   // المتأخر يغامر والمتقدم يحتاط
  const dups = room.deck.filter(c => c.k === 'n' && p.nums.includes(c.v)).length;
  const risk = p.sc ? 0 : dups / Math.max(1, room.deck.length);
  if (p.nums.length >= 6) return risk < 0.25 * k || p.sc;
  if (pot < 14 * k) return risk < 0.5;
  if (pot < 26 * k) return risk < 0.2 * k;
  return p.sc && risk === 0 && pot < 34 * k;
}
function botTarget(room, actor, pend) {
  const opp = pend.targets.filter(id => id !== actor.id).map(id => byId(room, id)).filter(q => !isTeam(room) || q.team !== actor.team);   // الآلي لا يستهدف شريكه
  const byNums = list => list.sort((a, b) => b.nums.length - a.nums.length || roundScore(b) - roundScore(a))[0];
  const byTotal = list => list.sort((a, b) => b.total - a.total || roundScore(a) - roundScore(b))[0];
  if (pend.card === 'swap') {   // بدّل مع صاحب أعلى مجموع أرقام إن كان الفارق مجدياً وإلا مع نفسك (بلا أثر)
    const sum = q => q.nums.reduce((a, b) => a + b, 0), best = opp.sort((a, b) => sum(b) - sum(a))[0];
    return best && sum(best) - sum(actor) >= 4 ? best.id : actor.id;
  }
  if (pend.card === 'cut') return opp.length ? opp.sort((a, b) => roundScore(b) - roundScore(a))[0].id : actor.id;   // قصّ صاحب أعلى نقاط جولة
  if (pend.card === 'steal') { const can = opp.filter(q => q.nums.some(v => !actor.nums.includes(v))); return (can.length ? can : opp).sort((a, b) => b.nums.length - a.nums.length)[0]?.id || actor.id; }
  if (pend.card === 'skip') return opp.length ? byTotal(opp).id : actor.id;
  if (pend.card === 'freeze') return roundScore(actor) >= 20 || !opp.length ? actor.id : byTotal(opp).id;   // جمّد المتصدر بالنقاط
  return opp.length ? byNums(opp).id : actor.id;                                                         // اسحب ثلاثاً: على صاحب أكثر الأرقام (الأقرب للخسارة)
}
function botMove(room) {
  if (room.phase !== 'playing') return;
  const who = room.pending ? byId(room, room.pending.actor) : room.players[room.turn];
  if (who && !who.bot && who.connected && !who.away && !who.auto) {   // انتهت مهلته: بعد مرتين متتاليتين يُعتبر بعيداً ويلعب عنه الآلي بسرعة
    who.idle = (who.idle || 0) + 1;
    if (who.idle >= AWAY_AFTER) { who.away = true; log(room, `⏳ ${who.name} بعيد عن الجهاز`, `⏳ ${who.name} is away`); }
  }
  if (room.pending) {
    const a = byId(room, room.pending.actor);
    if (room.pending.kind === 'value') return actValue(room, Math.max(...room.pending.options));
    const tid = botTarget(room, a, room.pending);
    return actTarget(room, room.pending.targets.includes(tid) ? tid : room.pending.targets[0]);
  }
  const p = room.players[room.turn];
  if (botWantsHit(room, p)) actHit(room, p); else actStay(room, p);
}
function schedule(room) {
  clearTimeout(room.timer);
  if (room.phase !== 'playing') return;
  const actor = room.pending ? byId(room, room.pending.actor) : room.players[room.turn];
  const hold = room.hold; room.hold = 0;   // ينتظر اللعب حتى ينتهي عرض البطاقات عند اللاعبين
  const delay = (isAuto(actor) ? BOT_DELAY_MS : room.turnMs) + hold;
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
  teamsize: ['نمط الفرق يحتاج فريقين متساويين من 2 إلى 4 لاعبين لكل فريق', 'Team mode needs two equal teams of 2 to 4 players each'],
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
  p.ws = ws; p.connected = true; p.discAt = 0; p.away = false; p.idle = 0; ws.ctx = { room, pid: p.id };
  peak = Math.max(peak, adminStats().players);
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
        broadcast(room); checkReady(room);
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
        if (isTeam(room) && !teamsValid(room)) return err(ws, 'teamsize');
        startGame(room); broadcast(room);
      }
      break;
    case 'team':   // المضيف ينقل لاعباً إلى فريق (في اللوبي)
      if (room.phase === 'lobby' && isHost && isTeam(room)) { const t = byId(room, m.id); if (t && (m.team === 0 || m.team === 1)) { t.team = m.team; broadcast(room); } }
      break;
    case 'teamrand':
      if (room.phase === 'lobby' && isHost && isTeam(room)) { const l = shuffle(room.players.slice()); l.forEach((p, i) => { p.team = i % 2; }); broadcast(room); }
      break;
    case 'teamswap':
      if (room.phase === 'lobby' && isHost && isTeam(room)) { room.players.forEach(p => { p.team = 1 - p.team; }); broadcast(room); }
      break;
    case 'next':   // «جاهز»؛ يبدأ الجولة عند موافقة الجميع، أو فوراً إذا ضغط المضيف «ابدأ الآن»
      if (room.phase !== 'roundEnd') break;
      if (me.away) { me.away = false; }   // الضغط على «جاهز» يعني أنه حاضر
      me.idle = 0;
      if (m.force === true && isHost) { if (!purgeRemoved(room)) startRound(room); broadcast(room); break; }
      if (m.on === false) room.ready = room.ready.filter(id => id !== me.id);
      else if (!room.ready.includes(me.id)) room.ready.push(me.id);
      broadcast(room); checkReady(room);
      break;
    case 'again':
      if (room.phase === 'gameEnd' && isHost) {   // لعبة جديدة بنفس اللاعبين مباشرةً
        prepareNext(room);
        if (room.players.length >= 2 && (!isTeam(room) || teamsValid(room))) { room.log = []; startGame(room); } else toLobby(room);
        broadcast(room);
      }
      break;
    case 'tolobby':
      if (room.phase !== 'lobby' && isHost) { prepareNext(room); toLobby(room); broadcast(room); }   // المضيف يُنهي اللعب ويعيد الجميع للوبي (مع تأكيد في الواجهة)
      break;
    case 'settings':   // المضيف فقط وفي اللوبي
      if (isHost && room.phase === 'lobby') {
        if ((FAST ? [15, 100, 150, 200, 300] : [100, 150, 200, 300]).includes(m.target)) room.target = m.target;
        if (m.mode === 'team' || m.mode === 'solo') { const was = room.mode; room.mode = m.mode; if (m.mode === 'team' && was !== 'team') balanceTeams(room); }
        if (m.extras && typeof m.extras === 'object') for (const k of EXTRA_KEYS) room.extras[k] = !!m.extras[k];
        if ((FAST ? [0, 1000, 5000, 10000, 15000, 30000] : [0, 5000, 10000, 15000, 30000]).includes(m.nextMs)) room.nextMs = m.nextMs;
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
        { me.idle = 0; me.auto = false; (m.t === 'hit' ? actHit : actStay)(room, me); }
      break;
    case 'value':   // اختيار قيمة الجوكر
      if (room.phase === 'playing' && room.pending && room.pending.kind === 'value' && room.pending.actor === me.id && Number.isInteger(m.v) && room.pending.options.includes(m.v))
        { me.idle = 0; me.auto = false; actValue(room, m.v); }
      break;
    case 'target':
      if (room.phase === 'playing' && room.pending && room.pending.kind !== 'value' && room.pending.actor === me.id && room.pending.targets.includes(m.id))
        { me.idle = 0; me.auto = false; actTarget(room, m.id); }
      break;
    case 'auto':   // لعب تلقائي: يلعب عنه المنطق الآلي حتى يلمس هو الأزرار
      if (!me.bot) {
        me.auto = !!m.on; me.idle = 0;
        if (me.auto) { me.away = false; }
        if (room.phase === 'playing') schedule(room); else if (room.phase === 'roundEnd') checkReady(room);
        broadcast(room);
      }
      break;
    case 'back':   // عودة اللاعب بعد اعتباره بعيداً
      if (me.away) { me.away = false; me.idle = 0; if (room.phase === 'playing') schedule(room); broadcast(room); }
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
  checkEmpty(room); checkReady(room);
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
  clearTimeout(room.timer); clearTimeout(room.cleanup); clearTimeout(room.nextTimer);
  for (const p of room.players) sessions.delete(p.token);
  for (const sp of room.specs) { sessions.delete(sp.token); if (sp.ws) { send(sp.ws, { t: 'gone' }); if (sp.ws.ctx && sp.ws.ctx.room === room) sp.ws.ctx = null; } }
  room.specs = [];
  rooms.delete(room.code);
}

/* ---------- شاشة المشرف: الأعداد ورموز الغرف وأسماء من فيها، بلا دردشة ولا رموز دخول (token) ---------- */
const ADMIN_KEY = process.env.ADMIN_KEY || '', ADMIN_ON = ADMIN_KEY.length >= 12;   // بلا كلمة سر (أو قصيرة) تبقى الصفحة غير موجودة
const BOOT = Date.now(); let peak = 0;
const sha = x => crypto.createHash('sha256').update(x).digest();
const adminOk = k => crypto.timingSafeEqual(sha(k), sha(ADMIN_KEY));
function adminStats() {
  const list = [...rooms.values()].map(r => ({ code: r.code, phase: r.phase,
    who: [...r.players.filter(p => !p.removed).map(p => ({ name: p.name, bot: p.bot, on: p.connected, host: p.id === r.hostId, total: p.total })), ...r.specs.filter(x => x.connected).map(x => ({ name: x.name, spec: true, on: true }))],
    round: r.round, team: r.mode === 'team', locked: r.locked, min: Math.floor((Date.now() - r.born) / 60000),
    players: humans(r).filter(p => p.connected && !p.removed).length, off: humans(r).filter(p => !p.connected && !p.removed).length, bots: r.players.filter(p => p.bot).length, specs: r.specs.filter(x => x.connected).length }));
  const sum = k => list.reduce((n, r) => n + r[k], 0);
  return { rooms: list.length, players: sum('players'), specs: sum('specs'), bots: sum('bots'), visitors: wss.clients.size, peak, up: Math.floor((Date.now() - BOOT) / 60000), version: APP_VERSION, list };
}
function adminHttp(u, req, res) {
  const head = { 'cache-control': 'no-store', 'x-robots-tag': 'noindex', 'x-frame-options': 'DENY', 'referrer-policy': 'no-referrer' };
  if (u === '/admin') { res.writeHead(200, { ...head, 'content-type': 'text/html; charset=utf-8' }); return fs.createReadStream(path.join(__dirname, 'admin.html')).on('error', () => res.end()).pipe(res); }
  const ip = 'admin:' + ipOf(req), out = (c, o) => { res.writeHead(c, { ...head, 'content-type': 'application/json' }); res.end(JSON.stringify(o)); };
  if (joinBlocked(ip)) return out(429, {});
  let key = ''; try { key = decodeURIComponent(String(req.headers['x-admin-key'] || '')); } catch {}
  if (!adminOk(key)) { joinFail(ip); return out(401, {}); }
  out(200, adminStats());
}

/* ---------- HTTP + WebSocket ---------- */
const ipOf = req => String(req.headers['x-forwarded-for'] || '').split(',')[0].trim() || req.socket.remoteAddress || '?';
const STATIC = {   // قائمة بيضاء ثابتة للملفات (PWA)
  '/manifest.webmanifest': ['manifest.webmanifest', 'application/manifest+json'],
  '/sw.js': ['sw.js', 'text/javascript; charset=utf-8'],
  '/icon-192.png': ['icon-192.png', 'image/png'],
  '/icon-512.png': ['icon-512.png', 'image/png'],
  '/apple-touch-icon.png': ['apple-touch-icon.png', 'image/png'],
};
// خطوط الأشكال وصورها المصغّرة: تُقرأ أسماؤها مرة عند التشغيل، فلا يُفتح أي مسار يكتبه الزائر
for (const f of fs.readdirSync(path.join(__dirname, 'assets'))) { const t = { '.woff2': 'font/woff2', '.jpg': 'image/jpeg' }[path.extname(f)]; if (t) STATIC['/assets/' + f] = ['assets/' + f, t, 'public, max-age=604800']; }
// رقم الإصدار: من package.json + تاريخ آخر تعديل للملفات (تاريخ النشر على Render)
const PKG_VERSION = (() => { try { return JSON.parse(fs.readFileSync(path.join(__dirname, 'package.json'), 'utf8')).version || '1.0.0'; } catch { return '1.0.0'; } })();
const BUILD_DATE = (() => { try { return new Date(Math.max(...['server.js', 'index.html'].map(f => fs.statSync(path.join(__dirname, f)).mtimeMs))).toISOString().slice(0, 10); } catch { return ''; } })();
const APP_VERSION = `v${PKG_VERSION}${BUILD_DATE ? ' · ' + BUILD_DATE : ''}`;
const server = http.createServer((req, res) => {
  const u = String(req.url || '/').split('?')[0];
  if (u === '/healthz') { res.end('ok'); return; }
  if (ADMIN_ON && (u === '/admin' || u === '/admin/stats')) return adminHttp(u, req, res);
  const st = STATIC[u];
  if (st) {
    res.writeHead(200, { 'content-type': st[1], 'cache-control': st[2] || 'no-cache' });
    fs.createReadStream(path.join(__dirname, st[0])).on('error', () => res.end()).pipe(res);
    return;
  }
  res.writeHead(200, { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-cache' });
  fs.readFile(path.join(__dirname, 'index.html'), 'utf8', (e, html) => res.end(e ? '' : html.replace('__APP_VERSION__', APP_VERSION)));
});
const wss = new WebSocketServer({ server, maxPayload: 16384 });
wss.on('connection', (ws, req) => {
  ws.ip = ipOf(req);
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
    if (rooms.has(c.room.code)) { checkReady(c.room); broadcast(c.room); if (c.room.phase === 'playing') schedule(c.room); }
  });
});
setInterval(() => wss.clients.forEach(ws => { if (!ws.isAlive) return ws.terminate(); ws.isAlive = false; ws.ping(); }), 25000);

server.listen(PORT, () => console.log(`Sabaa Awraq server on http://localhost:${PORT}`));
