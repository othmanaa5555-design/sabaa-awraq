// اختبارات تلقائية: node tests/run.mjs   (أو: npm test)
// تشغّل الخادم في وضع SABAA_TEST=1 (هدف 15 ومهل قصيرة) وتتحقق من القواعد والصلاحيات والأمان.
import { spawn } from 'child_process';
import { fileURLToPath } from 'url';
import path from 'path';
import WebSocket from 'ws';

const root = path.join(path.dirname(fileURLToPath(import.meta.url)), '..');
const PORT = 3400 + Math.floor(Math.random() * 400);
const srv = spawn('node', ['server.js'], { cwd: root, env: { ...process.env, PORT: String(PORT), SABAA_TEST: '1', ADMIN_KEY: 'مفتاح-اختبار-123' }, stdio: ['ignore', 'pipe', 'pipe'] });
let serverWarn = '';
srv.stderr.on('data', d => { serverWarn += d; });
srv.stdout.on('data', () => {});

const wait = ms => new Promise(r => setTimeout(r, ms));
const until = async (fn, ms = 8000, msg = 'timeout') => { const t = Date.now(); for (;;) { const v = fn(); if (v) return v; if (Date.now() - t > ms) throw new Error(msg); await wait(25); } };
const open = () => new Promise((res, rej) => { const w = new WebSocket('ws://localhost:' + PORT); w.msgs = []; w.on('message', d => w.msgs.push(JSON.parse(d))); w.on('open', () => res(w)); w.on('error', rej); });
const tx = (w, o) => w.send(JSON.stringify(o));
const last = (w, t) => [...w.msgs].reverse().find(m => m.t === t);
const st = w => last(w, 'state')?.s;
let pass = 0, fail = 0; const failures = [];
const ok = (cond, name) => { if (cond) pass++; else { fail++; failures.push(name); console.log('  ✗', name); } };
const test = async (name, fn) => { process.stdout.write(`• ${name}\n`); try { await fn(); } catch (e) { fail++; failures.push(name + ': ' + e.message); console.log('  ✗ استثناء:', e.message); } };
async function room(name = 'A', bots = 0, start = false) {
  const A = await open(); tx(A, { t: 'create', name });
  await until(() => last(A, 'joined'));
  const code = last(A, 'joined').code;
  for (let i = 0; i < bots; i++) tx(A, { t: 'bot' });
  if (bots) await until(() => st(A)?.players.length === bots + 1);
  if (start) tx(A, { t: 'start' });
  return { A, code };
}
const join = async (code, name) => { const w = await open(); tx(w, { t: 'join', code, name }); await until(() => last(w, 'joined') || last(w, 'offer') || last(w, 'err')); return w; };

await until(async () => { try { (await open()).close(); return true; } catch { return false; } }, 100).catch(() => {});
await wait(500);

await test('سلامة المجموعة: 94 بطاقة دائماً عبر 5 ألعاب متتالية', async () => {
  const { A } = await room('A', 3, true);
  const seen = new Set(); let games = 0, prev = null;
  A.on('message', d => { const m = JSON.parse(d); if (m.t !== 'state') return; const s = m.s; if (s.phase !== 'lobby') seen.add(s.cardTotal);
    if (s.phase === 'gameEnd' && prev !== 'gameEnd') { games++; if (games < 5) setTimeout(() => tx(A, { t: 'again' }), 40); } prev = s.phase; });
  await until(() => games >= 5, 60000, 'لم تنتهِ 5 ألعاب');
  ok(seen.size === 1 && seen.has(94), 'مجموع البطاقات ثابت 94 (القيم: ' + [...seen] + ')');
  ok(!/\[deck\]/.test(serverWarn), 'لا تحذير [deck] من الخادم');
  A.close();
});

await test('البطاقات الإضافية: حجم المجموعة 109 ثابت وتظهر آثارها في السجل', async () => {
  const { A } = await room('A', 3);
  tx(A, { t: 'settings', target: 300, turnMs: 200, nextMs: 1000, extras: { joker: true, rev: true, skip: true, peek: true, swap: true } });
  await until(() => st(A).extras.swap, 3000, 'لم تُحفظ البطاقات الإضافية');
  tx(A, { t: 'start' });
  const totals = new Set(), seen = new Set(); let rounds = 0; const drawEv = new Map();
  A.on('message', d => { const m = JSON.parse(d); if (m.t !== 'state') return; const s = m.s; if (s.phase === 'lobby') return; totals.add(s.cardTotal + '/' + s.deckSize); rounds = Math.max(rounds, s.round);
    for (const e of s.events || []) if (e.k === 'draw') { drawEv.set(e.id, e); }
    for (const l of s.log) { if (/جوكر/.test(l)) seen.add('joker'); if (/عكس/.test(l)) seen.add('rev'); if (/تخطى|يتخطى/.test(l)) seen.add('skip'); if (/اطّلع/.test(l)) seen.add('peek'); if (/بادل/.test(l)) seen.add('swap'); } });
  await until(() => rounds >= 25 || [...seen].length >= 5, 90000, 'لم تُلعب جولات كافية').catch(() => {});
  ok(totals.size === 1 && [...totals][0] === '109/109', 'مجموع البطاقات = حجم المجموعة (' + [...totals] + ')');
  ok(seen.size >= 3, 'ظهرت آثار بطاقات إضافية في السجل: ' + [...seen]);
  ok(!/\[deck\]/.test(serverWarn), 'لا تحذير [deck] مع البطاقات الإضافية');
  const de = [...drawEv.values()];
  ok(de.length > 0 && de.every(e => e.hand && Array.isArray(e.hand.nums) && ['ok', 'dup', 'save'].includes(e.res) && e.n >= 1), 'أحداث السحب (draw) سليمة: ' + de.length);
  ok(de.some(e => e.n === 3) , 'ظهرت أحداث «اسحب ثلاثاً» ورقة ورقة');
  tx(A, { t: 'value', v: 5 }); tx(A, { t: 'value', v: 'x' }); tx(A, { t: 'value', v: 99 }); await wait(200);
  A.close();
});

await test('البطاقات الجديدة (إجبار/قصّ/سرقة/تأمين/عجلة الحظ): المجموع 109 ثابت وتظهر آثارها', async () => {
  const { A } = await room('A', 3);
  tx(A, { t: 'settings', target: 300, turnMs: 200, nextMs: 1000, extras: { force: true, cut: true, steal: true, ins: true, wheel: true } });
  await until(() => st(A).extras.wheel, 3000, 'لم تُحفظ البطاقات');
  tx(A, { t: 'start' });
  const totals = new Set(), seen = new Set(); let rounds = 0, badScore = false;
  A.on('message', d => { const m = JSON.parse(d); if (m.t !== 'state') return; const s = m.s; if (s.phase === 'lobby') return; totals.add(s.cardTotal + '/' + s.deckSize); rounds = Math.max(rounds, s.round);
    for (const p of s.players) if (!Number.isInteger(p.score) || p.score < 0) badScore = true;
    for (const l of s.log) { if (/أُجبر/.test(l)) seen.add('force'); if (/قصّ نقاط/.test(l)) seen.add('cut'); if (/سرق/.test(l)) seen.add('steal'); if (/احتفظ بـ/.test(l)) seen.add('ins'); if (/دار العجلة/.test(l)) seen.add('wheel'); } });
  await until(() => rounds >= 40 || seen.size >= 4, 120000, 'لم تُلعب جولات كافية').catch(() => {});
  ok(totals.size === 1 && [...totals][0] === '109/109', 'مجموع البطاقات = حجم المجموعة (' + [...totals] + ')');
  ok(seen.size >= 3, 'ظهرت آثار البطاقات الجديدة: ' + [...seen]);
  ok(!badScore, 'نقاط الجولة أعداد صحيحة غير سالبة دائماً');
  ok(!/\[deck\]/.test(serverWarn), 'لا تحذير [deck]');
  A.close();
});

await test('الجولة التالية تبدأ تلقائياً بعد المهلة دون ضغط أحد', async () => {
  const { A } = await room('A', 2);
  tx(A, { t: 'settings', target: 300, turnMs: st(A).turnMs, nextMs: 1000 }); await until(() => st(A).nextMs === 1000, 3000, 'لم تُحفظ المهلة');
  tx(A, { t: 'start' });
  await until(() => st(A).phase === 'roundEnd', 30000, 'لم تنتهِ الجولة 1');
  ok(st(A).nextIn != null, 'الخادم يرسل الوقت المتبقي nextIn');
  await until(() => st(A).round >= 2, 6000, 'لم تبدأ الجولة 2 تلقائياً');
  ok(true, 'بدأت الجولة 2');
  A.close();
});

await test('موافقة الجميع على الجولة التالية: تظهر الموافقات وتبدأ عند اكتمالها', async () => {
  const { A, code } = await room('A', 0);
  const B = await join(code, 'B');
  tx(A, { t: 'settings', target: 300, turnMs: st(A).turnMs, nextMs: 0 }); await until(() => st(A).nextMs === 0, 3000, 'لم تُحفظ');
  tx(A, { t: 'start' });
  await until(() => st(A).phase === 'roundEnd', 30000, 'لم تنتهِ الجولة 1');
  const r = st(A).round;
  const rd = id => st(A).players.find(p => p.id === id)?.ready;
  const idA = st(A).you, idB = st(B).you;
  tx(A, { t: 'back' }); tx(B, { t: 'back' }); await until(() => st(A).players.every(p => !p.away), 2000, 'لم يعد اللاعبان');   // لاعبان بلا نشاط يصبحان «بعيدين» ولا يُنتظران
  ok(!rd(idA) && !rd(idB), 'لا أحد موافق في البداية');
  tx(A, { t: 'next' }); await until(() => rd(idA), 2000, 'لم تظهر موافقة A');
  await wait(150); ok(st(A).phase === 'roundEnd' && st(A).round === r, 'لا تبدأ الجولة بموافقة واحد فقط');
  ok(st(B).players.find(p => p.id === idA).ready, 'B يرى أن A وافق');
  tx(A, { t: 'next', on: false }); await until(() => !rd(idA), 2000, 'لم يتراجع A');
  tx(B, { t: 'next', force: true }); await wait(150); ok(st(A).round === r, 'غير المضيف لا يفرض البدء ' + JSON.stringify([st(A).round, r, st(A).phase, st(A).players.map(p => p.ready)]));
  tx(A, { t: 'next' }); tx(B, { t: 'next' });
  await until(() => st(A).round > r, 3000, 'لم تبدأ الجولة عند موافقة الجميع');
  ok(st(A).players.every(p => !p.ready), 'تُصفَّر الموافقات في الجولة الجديدة');
  await until(() => st(A).phase === 'roundEnd', 30000, 'لم تنتهِ الجولة 2');
  const r2 = st(A).round;
  tx(A, { t: 'next', force: true }); await until(() => st(A).round > r2, 3000, 'المضيف لم يتمكن من «ابدأ الآن»');
  ok(true, 'المضيف يبدأ فوراً');
  A.close(); B.close();
});

await test('المضيف يعيد الجميع إلى اللوبي وسط اللعبة (وغيره لا يستطيع)', async () => {
  const { A, code } = await room('A', 1);
  const B = await join(code, 'B');
  tx(A, { t: 'start' }); await until(() => st(A).phase === 'playing', 3000, 'لم تبدأ');
  tx(B, { t: 'tolobby' }); await wait(200); ok(st(A).phase !== 'lobby', 'غير المضيف لا يستطيع إعادة الجميع');
  tx(A, { t: 'tolobby' }); await until(() => st(A).phase === 'lobby' && st(B).phase === 'lobby', 3000, 'لم يعد الجميع إلى اللوبي');
  ok(st(A).players.length === 3 && st(A).players.every(p => p.total === 0), 'اللاعبون باقون والنقاط صُفّرت');
  await wait(500); ok(st(A).phase === 'lobby', 'لا مؤقت يعيد اللعب بعد العودة');
  tx(A, { t: 'start' }); await until(() => st(A).phase === 'playing', 3000, 'لا تبدأ لعبة جديدة بعد العودة');
  ok(!/\[deck\]/.test(serverWarn), 'لا تحذير [deck]');
  A.close(); B.close();
});

await test('صلاحيات المضيف: الإعدادات والقفل واللعبة الجديدة', async () => {
  const { A, code } = await room('A', 1);
  const B = await join(code, 'B'); await until(() => st(B));
  tx(B, { t: 'settings', target: 100, turnMs: 20000, nextMs: 5000 }); await wait(150);
  ok(st(A).target !== 100, 'غير المضيف لا يغيّر الإعدادات');
  tx(A, { t: 'settings', target: 'bad', turnMs: {}, nextMs: -5 }); await wait(150);
  ok(st(A).target === 15, 'قيم غير صالحة تُرفض');
  tx(B, { t: 'lock', on: true }); await wait(150); ok(!st(A).locked, 'غير المضيف لا يقفل');
  tx(A, { t: 'start' }); await until(() => st(A).phase !== 'lobby');
  await until(() => st(A).phase === 'gameEnd', 40000, 'لم تنتهِ اللعبة');
  tx(B, { t: 'again' }); await wait(200); ok(st(A).phase === 'gameEnd', 'غير المضيف لا يبدأ لعبة جديدة');
  tx(B, { t: 'tolobby' }); await wait(200); ok(st(A).phase === 'gameEnd', 'غير المضيف لا يعيد للوبي');
  tx(A, { t: 'tolobby' }); await until(() => st(A).phase === 'lobby', 3000, 'المضيف لم يعد للوبي'); ok(true, 'المضيف يعيد للوبي');
  tx(A, { t: 'start' }); await until(() => st(A).phase !== 'lobby');
  await until(() => st(A).phase === 'gameEnd', 40000);
  tx(A, { t: 'again' }); await until(() => st(A).phase === 'playing' && st(A).round === 1, 3000, 'المضيف لم يبدأ لعبة جديدة'); ok(true, 'المضيف يبدأ لعبة جديدة');
  A.close(); B.close();
});

await test('الدردشة والإيموجي: تنظيف وحدود معدّل وصلاحيات', async () => {
  const { A, code } = await room('A', 0);
  const B = await join(code, 'B'); await until(() => st(B));
  tx(A, { t: 'chat', text: '<b>hi</b> http://evil.com www.x.com \u0000ok' }); await until(() => last(B, 'chat'));
  const t1 = last(B, 'chat').m.text;
  ok(!/[<>]/.test(t1) && !/http|www/.test(t1) && !/\u0000/.test(t1), 'تنظيف الرموز والروابط: ' + t1);
  const n0 = B.msgs.filter(m => m.t === 'chat').length;
  await wait(1000);
  tx(A, { t: 'chat', text: { a: 1 } }); tx(A, { t: 'chat', text: ['x'] }); tx(A, { t: 'chat', text: 'x'.repeat(5000) }); await wait(1100);
  const got = B.msgs.filter(m => m.t === 'chat').slice(n0);
  ok(got.length === 1 && got[0].m.text.length === 80, 'غير النص يُرفض والطويل يُقصّ إلى 80');
  const n1 = B.msgs.filter(m => m.t === 'chat').length;
  for (let i = 0; i < 8; i++) tx(A, { t: 'chat', text: 'spam' + i }); await wait(300);
  ok(B.msgs.filter(m => m.t === 'chat').length - n1 === 1, 'حد المعدّل: رسالة واحدة من دفعة');
  const r0 = B.msgs.filter(m => m.t === 'react').length;
  tx(A, { t: 'react', e: '<script>' }); tx(A, { t: 'react', e: { x: 1 } }); await wait(200);
  ok(B.msgs.filter(m => m.t === 'react').length === r0, 'إيموجي غير مسموح يُرفض');
  tx(A, { t: 'react', e: '🔥' }); await until(() => B.msgs.filter(m => m.t === 'react').length === r0 + 1, 2000, 'لم يصل الإيموجي'); ok(true, 'إيموجي صالح يصل');
  tx(B, { t: 'chaton', on: false }); await wait(150); ok(st(A).chatOn === true, 'غير المضيف لا يوقف الدردشة');
  tx(A, { t: 'chaton', on: false }); await wait(150);
  const n2 = B.msgs.filter(m => m.t === 'chat').length; await wait(1000); tx(A, { t: 'chat', text: 'x' }); await wait(300);
  ok(B.msgs.filter(m => m.t === 'chat').length === n2, 'الدردشة الموقوفة لا تصل');
  A.close(); B.close();
});

await test('اللاعب الغائب: يُعتبر «بعيداً» بعد مرتين ثم يعود بـ back', async () => {
  const { A } = await room('A', 1);
  tx(A, { t: 'settings', target: 300, turnMs: st(A).turnMs, nextMs: 1000 }); await until(() => st(A).nextMs === 1000, 3000, 'لم تُحفظ'); tx(A, { t: 'start' });
  await until(() => st(A).players.find(p => p.id === st(A).you)?.away, 15000, 'لم يُعتبر بعيداً');
  ok(true, 'علّم بعيداً');
  tx(A, { t: 'back' }); await until(() => !st(A).players.find(p => p.id === st(A).you).away, 2000, 'back لم تعمل'); ok(true, 'back يعيده');
  A.close();
});

await test('المشاهدة والاستبدال والقفل', async () => {
  const { A, code } = await room('A', 2, true);
  await until(() => st(A).phase === 'playing');
  const S1 = await join(code, 'S'); await until(() => last(S1, 'offer'), 3000, 'لا عرض مقاعد');
  ok(last(S1, 'offer').seats.length >= 2, 'يعرض المقاعد الآلية');
  tx(S1, { t: 'spectate', code, name: 'S' }); await until(() => st(S1)?.spectator, 3000, 'لم يدخل كمشاهد'); ok(true, 'دخل مشاهداً');
  tx(S1, { t: 'settings', target: 100, turnMs: 20000, nextMs: 0 }); tx(S1, { t: 'hit' }); await wait(150); ok(st(A).target === 15, 'المشاهد لا يغيّر الإعدادات');
  tx(A, { t: 'lock', on: true }); await until(() => st(A).locked, 2000);
  const X = await join(code, 'X'); ok(!!last(X, 'err'), 'الغرفة المقفلة ترفض الدخول');
  A.close(); S1.close(); X.close();
});

await test('وضع الفرق 2×2: التوزيع والتحقق وتناوب الأدوار وفوز فريق', async () => {
  const { A, code } = await room('A', 3);
  tx(A, { t: 'settings', mode: 'team' }); await until(() => st(A).mode === 'team', 2000, 'لم يتحول لفرق');
  let ps = st(A).players; ok(ps.filter(p => p.team === 0).length === 2 && ps.filter(p => p.team === 1).length === 2, 'توزيع 2×2');
  tx(A, { t: 'team', id: ps[1].id, team: ps[0].team }); await wait(150);
  ps = st(A).players; ok(ps.filter(p => p.team === 0).length !== ps.filter(p => p.team === 1).length, 'نقل لاعب يكسر التوازن');
  tx(A, { t: 'start' }); await wait(200); ok(st(A).phase === 'lobby', 'البدء مرفوض مع فرق غير متساوية');
  tx(A, { t: 'teamrand' }); await wait(150);
  ps = st(A).players; ok(ps.filter(p => p.team === 0).length === 2, 'عشوائي يوازن');
  tx(A, { t: 'start' }); await until(() => st(A).phase === 'playing', 3000, 'لم تبدأ');
  const order = st(A).players.map(p => p.team); ok(order.every((t, i) => i === 0 || t !== order[i - 1]), 'الأدوار تتناوب بين الفريقين');
  await until(() => st(A).phase === 'gameEnd', 110000, 'لم تنتهِ');
  const S = st(A); ok(S.winnerTeam === 0 || S.winnerTeam === 1, 'يوجد فريق فائز');
  const tt = [0, 1].map(t => S.players.filter(p => p.team === t).reduce((a, p) => a + p.total, 0));
  ok(tt[S.winnerTeam] >= S.target && tt[0] !== tt[1], 'مجموع الفريق الفائز بلغ الهدف');
  A.close();
});

await test('اللعب التلقائي: يلعب عن اللاعب ويتوقف عند لمسه الأزرار', async () => {
  const { A } = await room('A', 2, false);
  tx(A, { t: 'auto', on: true }); tx(A, { t: 'start' }); await until(() => st(A).phase !== 'lobby', 3000); await until(() => st(A).players.find(p => p.id === st(A).you).auto, 2000, 'لم يفعّل');
  const me = () => st(A).players.find(p => p.id === st(A).you);
  const r0 = st(A).round; await until(() => st(A).round > r0 || st(A).phase === 'gameEnd', 30000, 'لم يلعب عنه');
  ok(me().auto || st(A).phase === 'gameEnd', 'التلقائي يبقى مفعّلاً بين الجولات');
  tx(A, { t: 'auto', on: false }); await until(() => !me().auto, 2000); ok(true, 'يُطفأ');
  A.close();
});

await test('الملفات الثابتة بقائمة بيضاء ولا تسريب مسارات', async () => {
  const get = async p => { const r = await fetch(`http://localhost:${PORT}${p}`); return [r.status, r.headers.get('content-type') || '', await r.text()]; };
  const sw = await get('/sw.js'); ok(sw[0] === 200 && /javascript/.test(sw[1]), 'sw.js يُقدَّم');
  const home = await get('/'); ok(/const APP_VERSION = 'v\d+\.\d+\.\d+/.test(home[2]) && !home[2].includes("'__APP_VERSION__'"), 'الصفحة الرئيسية تحمل رقم الإصدار');
  const mf = await get('/manifest.webmanifest'); ok(/manifest/.test(mf[1]), 'manifest يُقدَّم');
  for (const p of ['/../server.js', '/%2e%2e/server.js', '/package.json', '/tests/run.mjs']) { const r = await get(p); ok(/<!DOCTYPE html>/.test(r[2]) && !/createServer/.test(r[2]), 'لا تسريب لـ ' + p); }
});

await test('ملفات الأشكال: كل ما تطلبه الواجهة من /assets موجود بنوعه الصحيح', async () => {
  const get = u => fetch('http://localhost:' + PORT + u), html = await (await get('/')).text();
  const files = [...new Set(html.match(/\/assets\/[\w-]+\.woff2/g)), ...['h', 'a', 'b', 'c'].map(k => `/assets/skin-${k}.jpg`)];
  for (const f of files) ok(/^(font\/woff2|image\/jpeg)$/.test((await get(f)).headers.get('content-type')), f);
});

await test('شاشة المشرف: كلمة السر، والأرقام والأعضاء بلا رموز دخول، والمنع بعد تكرار الخطأ', async () => {
  const get = (k, ip) => fetch(`http://localhost:${PORT}/admin/stats`, { headers: { 'x-forwarded-for': ip, ...(k ? { 'x-admin-key': encodeURIComponent(k) } : {}) } });
  const { A } = await room('اسم-سري', 2); const K = 'مفتاح-اختبار-123';
  const before = await (await get(K, '9.9.9.1')).text(), s = JSON.parse(before);
  ok(s.rooms >= 1 && s.players >= 1 && s.bots >= 2 && s.peak >= 1, 'الأرقام صحيحة');
  const mine = s.list.find(r => r.code === last(A, 'joined').code);
  ok(mine?.who.length === 3 && mine.who[0].name === 'اسم-سري' && mine.who[0].host && !before.includes(last(A, 'joined').token), 'رمز الغرفة وأعضاؤها بلا رموز دخول');
  ok((await get('', '9.9.9.2')).status === 401 && (await get('خطأ', '9.9.9.2')).status === 401, 'مرفوض بلا كلمة سر صحيحة');
  for (let i = 0; i < 8; i++) await get('خطأ', '9.9.9.3');
  ok((await get(K, '9.9.9.3')).status === 429, 'منع مؤقت بعد تكرار الخطأ');
  A.close();
});

await test('رسائل بلا دخول تُتجاهل والخادم لا يتعطل', async () => {
  const C = await open();
  for (const m of [{ t: 'chat', text: 'x' }, { t: 'react', e: '🔥' }, { t: 'settings', target: 100 }, { t: 'again' }, { t: 'back' }, { t: 'lang', lang: 'en' }]) tx(C, m);
  C.send('{bad json'); C.send(JSON.stringify([1, 2])); C.send('null'); await wait(300);
  const D = await open(); tx(D, { t: 'create', name: 'D' }); await until(() => last(D, 'joined'), 2000, 'الخادم لا يستجيب'); ok(true, 'الخادم حيّ');
  C.close(); D.close();
});

srv.kill();
console.log(`\n${pass} ناجح، ${fail} فاشل`);
if (fail) { console.log(failures.map(f => ' - ' + f).join('\n')); process.exit(1); }
process.exit(0);
