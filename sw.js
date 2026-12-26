// Service worker بسيط: يخزّن الواجهة فقط. الاتصال باللعب عبر WebSocket ولا يمرّ من هنا.
const V = 'sv-v1', SHELL = ['/', '/manifest.webmanifest', '/icon-192.png'];
self.addEventListener('install', e => { e.waitUntil(caches.open(V).then(c => c.addAll(SHELL)).then(() => self.skipWaiting())); });
self.addEventListener('activate', e => { e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k !== V).map(k => caches.delete(k)))).then(() => self.clients.claim())); });
self.addEventListener('fetch', e => {
  const r = e.request; if (r.method !== 'GET' || new URL(r.url).origin !== location.origin || new URL(r.url).pathname.startsWith('/admin')) return;
  // الشبكة أولاً (تحديثات فورية)، والنسخة المخزّنة عند انقطاع الاتصال
  e.respondWith(fetch(r).then(res => { if (res.ok && r.mode === 'navigate') { const cp = res.clone(); caches.open(V).then(c => c.put('/', cp)); } return res; })
    .catch(() => caches.match(r.mode === 'navigate' ? '/' : r).then(m => m || new Response('offline', { status: 503 }))));
});
