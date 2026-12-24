// Tests a running relay end to end: node test.mjs [http://127.0.0.1:8791]
// Real pages run in headless Chrome (CHROME=path to override); failure cases use fake tabs.
import { spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const base = process.argv[2] ?? 'http://127.0.0.1:8791', wsBase = base.replace(/^http/, 'ws');
const chrome = process.env.CHROME ?? '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const wait = ms => new Promise(r => setTimeout(r, ms));
let failed = 0, passed = 0;
const check = (name, ok, seen) => { ok ? passed++ : failed++; console.log(`${ok ? 'ok  ' : 'FAIL'} ${name}${ok ? '' : '  saw: ' + JSON.stringify(seen)?.slice(0, 500)}`); };

// One MCP request, as an agent sends it.
async function post(url, token, method, params, extra = {}) {
  const r = await fetch(url, { method: 'POST', body: JSON.stringify({ jsonrpc: '2.0', id: extra.id ?? 1, method, params }),
    headers: { 'Content-Type': 'application/json', Accept: 'application/json, text/event-stream', ...(token ? { Authorization: `Bearer ${token}` } : {}), ...extra.headers } });
  const t = await r.text();
  let json; try { json = JSON.parse(t); } catch {}
  return { status: r.status, type: r.headers.get('content-type'), text: t, json };
}
const tool = (v, name, args, token = v.token) => post(v.url, token, 'tools/call', { name, arguments: args });
const failedCall = r => r.status >= 400 || !!r.json?.error || r.json?.result?.isError === true;

// A tab without an OS, for the cases a real page does not produce.
function fakeTab({ key = randomBytes(32).toString('hex'), id, origin = base, protocols } = {}) {
  id ??= createHash('sha256').update(key).digest('hex').slice(0, 32);
  const ws = new WebSocket(`${wsBase}/os/${id}/tab`, { protocols: protocols ?? ['adamant', key], headers: { Origin: origin } });
  ws.binaryType = 'arraybuffer';
  const tab = { ws, key, id, url: `${base}/os/${id}/mcp`, got: [], code: null };
  ws.onmessage = e => { tab.got.push(e.data); tab.answer?.(new Uint8Array(e.data)); };
  tab.closed = new Promise(r => ws.addEventListener('close', e => r(tab.code = e.code)));
  tab.open = new Promise(r => { ws.addEventListener('open', () => r(true)); ws.addEventListener('close', () => r(false)); ws.addEventListener('error', () => r(false)); });
  tab.reply = (frame, bytes) => { const b = typeof bytes === 'string' ? Buffer.from(bytes) : bytes, o = new Uint8Array(8 + b.length); o.set(frame.subarray(0, 8)); o.set(b, 8); ws.send(o); };
  return tab;
}

const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'adamant-relay-'));
const proc = spawn(chrome, ['--headless=new', '--no-first-run', `--user-data-dir=${profile}`, '--window-size=1440,900', '--remote-debugging-port=0', 'about:blank'], { stdio: 'ignore' });
const gone = new Promise(r => proc.on('exit', r));
const limit = setTimeout(() => { console.log('FAIL the tests did not finish in 150 seconds'); proc.kill('SIGKILL'); process.exit(1); }, 150_000);
try {
  let port; for (let i = 0; i < 80 && !port; i++) { await wait(150); try { port = fs.readFileSync(path.join(profile, 'DevToolsActivePort'), 'utf8').split('\n')[0]; } catch {} }
  const cdp = new WebSocket((await (await fetch(`http://127.0.0.1:${port}/json/version`)).json()).webSocketDebuggerUrl);
  await new Promise(r => cdp.onopen = r);
  let n = 0; const pending = {}, problems = [];
  cdp.onmessage = m => {
    const d = JSON.parse(m.data);
    if (d.id) pending[d.id]?.(d.result ?? d.error);
    else if (d.method === 'Runtime.exceptionThrown' || d.method === 'Log.entryAdded' && d.params.entry.level === 'error') problems.push(JSON.stringify(d.params).slice(0, 400));
  };
  const send = (method, params = {}, sessionId) => new Promise(r => { pending[++n] = r; cdp.send(JSON.stringify({ id: n, method, params, sessionId })); });

  // A visitor is a separate browser context, so it has its own storage.
  async function visitor(browserContextId) {
    browserContextId ??= (await send('Target.createBrowserContext')).browserContextId;
    const { targetId } = await send('Target.createTarget', { url: 'about:blank', browserContextId });
    const { sessionId } = await send('Target.attachToTarget', { targetId, flatten: true });
    const v = { browserContextId, run: async e => { const r = await send('Runtime.evaluate', { expression: `(async()=>{${e}})()`, awaitPromise: true, returnByValue: true }, sessionId); return r.result?.value ?? r.exceptionDetails; } };
    v.until = async (e, ms = 10000) => { for (const t = Date.now(); Date.now() - t < ms; await wait(50)) if (await v.run(`return !!(${e})`) === true) return true; return false; };
    v.load = async () => { await send('Page.navigate', { url: base }, sessionId); return v.until(`document.querySelector('#os header')`); };
    v.reload = async () => { await v.run('window.old = 1'); await send('Page.reload', {}, sessionId); return v.until(`!window.old && document.querySelector('#os header')`); };
    v.close = () => send('Target.closeTarget', { targetId });
    v.status = () => v.run(`return document.querySelector('#agent-status').textContent`);
    v.press = t => v.run(`const b = [...document.querySelectorAll('button')].find(b => b.textContent.trim() === ${JSON.stringify(t)}); b?.click(); await new Promise(r => setTimeout(r, 150)); return !!b`);
    v.connect = async () => {
      await v.run(`document.querySelector('#agent-toggle').click()`);
      const ok = await v.until(`document.querySelector('#agent-status').className === 'on'`);
      Object.assign(v, await v.run(`return { url: document.querySelector('#agent-url').textContent, token: document.querySelector('#agent-token').textContent, cmd: document.querySelector('#agent-cmd').textContent }`));
      return ok;
    };
    for (const d of ['Runtime', 'Log', 'Page']) await send(d + '.enable', {}, sessionId);
    return v;
  }

  const a = await visitor(), b = await visitor();
  check('the page starts under its content security policy', await a.load() && await b.load() && !problems.length, problems);
  check('no connection is made before the visitor asks', (await a.run(`return performance.getEntriesByType('resource').length`)) === 0 && /only in this tab/.test(await a.status()), await a.status());
  check('Connect an agent connects', await a.connect() && await b.connect(), await a.status());
  check('visitors get different addresses and tokens', a.url !== b.url && a.token !== b.token && /^i-[0-9a-f]{17}$/.test(a.token), [a.url, b.url]);
  check('the Claude Code command holds the address and token', a.cmd.includes(a.url) && a.cmd.includes(a.token), a.cmd);

  const init = await post(a.url, a.token, 'initialize', { protocolVersion: '2025-03-26', capabilities: {}, clientInfo: { name: 'test', version: '1' } });
  check('initialize is answered by the OS', init.status === 200 && init.json?.result?.protocolVersion === '2025-03-26', init);
  const tools = (await post(a.url, a.token, 'tools/list', {})).json?.result?.tools ?? [], open = (await post(a.url, null, 'tools/list', {})).json?.result?.tools ?? [];
  check('the owner sees more tools than a caller without a token', tools.length > open.length && open.length > 0, [tools.length, open.length]);
  // Runs beside the other cases, because it has to wait for the timeout.
  const silent = fakeTab(); await silent.open;
  const began = Date.now(), silence = post(silent.url, 't', 'ping').then(r => [r.status, Date.now() - began]);

  // The agent's work shows in the page, is stored, and survives a reload at the same address.
  const page = '<h1>Written by an agent</h1>';
  const put = await tool(a, 'adamant_put_file', { path: '/agent.html', content: page, commit: true });
  check('an agent can write and commit a file', !failedCall(put), put);
  await a.press('Files');
  check('the visitor sees the file in the console', await a.until(`document.querySelector('#os').textContent.includes('/agent.html')`));
  check('the page names the last request', /Last: /.test(await a.status()), await a.status());
  await a.run(`document.querySelector('#fp').value = '/typing.html'; document.querySelector('#fc').value = 'half a sent'`);
  await tool(a, 'adamant_kv_put', { key: 'k1', value: 'v1' });
  check('typing survives an agent request', (await a.run(`return document.querySelector('#fp').value + '|' + document.querySelector('#fc').value`)) === '/typing.html|half a sent');
  check('the page connects again by itself after a reload', await a.reload() && await a.until(`document.querySelector('#agent-status').className === 'on'`), await a.status());
  const again = await a.run(`return document.querySelector('#agent-url').textContent`), got = await tool(a, 'adamant_get_file', { path: '/agent.html' });
  check('the address is unchanged and the file was kept', again === a.url && got.text.includes('Written by an agent'), [again, got]);

  // One visitor cannot reach another.
  const mine = await tool(b, 'adamant_get_file', { path: '/agent.html' });
  check('another visitor does not have the file', !mine.text.includes('Written by an agent'), mine);
  check("one visitor's token is refused by another visitor's OS", failedCall(await tool(b, 'adamant_put_file', { path: '/x.html', content: 'x' }, a.token)));
  for (const [name, token] of [['no token', null], ['a made-up token', 'i-00000000000000000'], ['an empty seal', 'cap_']])
    check(`a write with ${name} is refused`, failedCall(await tool(a, 'adamant_put_file', { path: '/x.html', content: 'x', commit: true }, token)));
  check('none of the refused writes happened', !(await tool(a, 'adamant_list_files', {})).text.includes('/x.html') && !(await tool(b, 'adamant_list_files', {})).text.includes('/x.html'));
  const log = async () => JSON.parse((await tool(a, 'adamant_audit_logs', {})).json.result.content[0].text), refusals = await log();
  check('the refused writes are in the audit log', refusals.entries.filter(e => e.event === 'mcp:adamant_put_file' && e.status === 401).length === 3, refusals);
  await tool(a, 'adamant_snapshot_create', {}); await tool(a, 'adamant_kv_put', { key: 'k2', value: 'v2' });
  const undone = !failedCall(await tool(a, 'adamant_snapshot_restore', { slot: 0 })), full = await log();
  check('restoring a snapshot keeps the audit log', undone && full.entries.length === full.total_entries && full.entries.slice(-3).map(e => e.event.slice(12)).join() === 'snapshot_create,kv_put,snapshot_restore', full);
  await a.press('Audit');
  check('the visitor sees the same log in the console', await a.until(`document.querySelectorAll('#os tbody tr').length === ${full.entries.length} && document.querySelector('#os tbody tr').textContent.includes('snapshot_restore')`));
  check('the console shows who asked and for what', await a.run(`return [...document.querySelector('#os tbody tr').cells].slice(1, 4).map(c => c.textContent).join()`) === 'mcp:adamant_snapshot_restore,owner,slot:0' && refusals.entries.filter(e => e.by === 'anonymous' && e.target === '/x.html').length === 3, refusals);
  check('entries carry the time of this computer', full.entries.every(e => Math.abs(Date.now() - e.time_ms) < 300_000), full.entries[0]);
  const id = a.url.split('/')[4];
  check('knowing the address is not enough to take it over', !await fakeTab({ id }).open && !await fakeTab({ id, protocols: ['adamant'] }).open && !await fakeTab({ id, protocols: ['adamant', id] }).open);
  check('a page on another site cannot connect as a tab', !await fakeTab({ origin: 'https://example.com' }).open);
  check('the visitor is still connected after those attempts', !failedCall(await tool(a, 'adamant_status', {})));

  // Answers go to the request that asked.
  const many = await Promise.all([...Array(8)].map((_, i) => post(a.url, a.token, 'tools/call', { name: 'adamant_kv_put', arguments: { key: `n${i}`, value: `value-${i}` } }, { id: 100 + i })));
  const back = await Promise.all([...Array(8)].map((_, i) => post(a.url, a.token, 'tools/call', { name: 'adamant_kv_get', arguments: { key: `n${i}` } }, { id: 200 + i })));
  check('eight requests at once each get their own answer', many.every((r, i) => r.json?.id === 100 + i) && back.every((r, i) => r.json?.id === 200 + i && r.text.includes(`value-${i}`)), back.map(r => r.text.slice(0, 160)));

  // Limits.
  const big = await fetch(a.url, { method: 'POST', body: 'x'.repeat(256 * 1024 + 1), headers: { Authorization: `Bearer ${a.token}` } });
  check('a body over 256 KB is refused', big.status === 413, big.status);
  check('a very long header is refused', (await post(a.url, 'x'.repeat(600), 'tools/list', {})).status === 431);
  check('GET is answered with 405, so clients do not wait for a stream', (await fetch(a.url, { headers: { Authorization: `Bearer ${a.token}` } })).status === 405);
  check('unknown paths and methods are refused', (await fetch(`${base}/os/xyz/mcp`)).status === 404 && (await fetch(a.url, { method: 'PATCH' })).status === 405 && (await fetch(base, { method: 'POST' })).status === 405);
  const nl = await fetch(a.url, { method: 'POST', body: 'not json', headers: { Authorization: `Bearer ${a.token}` } });
  check('a body that is not JSON gets an answer from the OS', nl.status < 500, nl.status);

  if (base.startsWith('https:')) {
    const plain = base.replace('https:', 'http:'), r = await fetch(plain, { redirect: 'manual' });
    check('plain http is redirected for the page and refused for agents', r.status === 301 && r.headers.get('location') === base + '/' && (await fetch(a.url.replace('https:', 'http:'), { method: 'POST', body: '{}', redirect: 'manual' })).status === 403, r.status);
  }

  const html = await (await fetch(base)).text(), meta = k => html.match(new RegExp(`(?:property|name)="${k}" content="([^"]*)"`))?.[1];
  const img = await fetch(new URL(new URL(meta('og:image')).pathname, base)), png = Buffer.from(await img.arrayBuffer());
  check('the page has a social preview with a 1200 by 630 image', meta('twitter:card') === 'summary_large_image' && !!meta('og:title') && !!meta('og:description') && img.headers.get('content-type') === 'image/png' && png.readUInt32BE(16) === 1200 && png.readUInt32BE(20) === 630, [img.status, meta('og:image')]);

  // Tabs that misbehave.
  const f = fakeTab();
  check('a fake tab connects to its own address', await f.open);
  f.ws.send('ping'); await wait(200);
  check('the keep-alive is answered', f.got.includes('pong'), f.got);
  const answers = [
    ['a malformed answer becomes 502', 'hello', r => r.status === 502],
    ['a tab cannot make the relay serve a web page', 'HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nSet-Cookie: a=b\r\n\r\n<script>1</script>', r => r.status === 200 && r.type === 'application/json'],
    ['an answer over 4 MB becomes 502', Buffer.concat([Buffer.from('HTTP/1.1 200 OK\r\n\r\n'), Buffer.alloc(4 * 1024 * 1024)]), r => r.status === 502],
  ];
  for (const [name, bytes, ok] of answers) { f.answer = x => f.reply(x, bytes); const r = await post(f.url, 't', 'ping'); check(name, ok(r), { ...r, text: r.text.slice(0, 200) }); }
  f.answer = null; f.got.length = 0;
  const slow = [...Array(8)].map(() => post(f.url, 't', 'ping'));
  while (f.got.length < 8) await wait(20);
  check('a ninth waiting request is refused', (await post(f.url, 't', 'ping')).status === 429);
  f.ws.close(1000);
  const cut = await Promise.race([Promise.all(slow), wait(5000)]);
  check('closing the tab ends waiting requests at once', !!cut && cut.every(r => r.status === 503), cut?.map(r => r.status));
  const g1 = fakeTab({ key: f.key }); await g1.open;
  const g2 = fakeTab({ key: f.key }); await g2.open;
  for (let i = 0; i < 60 && !g1.got.includes('replaced'); i++) await wait(50);
  g2.answer = x => g2.reply(x, 'HTTP/1.1 200 OK\r\n\r\n{}');
  check('a second tab with the same key replaces the first', g1.got.includes('replaced') && (await post(g2.url, 't', 'ping')).status === 200, g1.got);
  g2.ws.close(1000);

  const twin = await visitor(a.browserContextId);
  await twin.load();
  check('opening the page in a second tab moves the agent there', await twin.until(`document.querySelector('#agent-status').className === 'on'`) && await a.until(`/another tab/.test(document.querySelector('#agent-status').textContent)`), [await twin.status(), await a.status()]);
  await a.press('Connect here instead');
  check('the first tab can take the agent back', await a.until(`document.querySelector('#agent-status').className === 'on'`) && await twin.until(`/another tab/.test(document.querySelector('#agent-status').textContent)`), [await a.status(), await twin.status()]);
  await twin.close();

  // Leaving.
  await tool(b, 'adamant_system_power', { action: 'poweroff' });
  if (!(await b.until(`document.querySelector('main.off')`, 1000))) await b.press('Shut down');
  const off = await tool(b, 'adamant_status', {});
  check('a powered-off OS answers 503', off.status === 503 && /powered off/.test(off.text), off);
  await b.press('Disconnect');
  check('Disconnect retires the address', (await tool(b, 'adamant_status', {})).status === 503);
  const old = b.url;
  await b.press('Power on');
  check('connecting again gives a new address', await b.connect() && b.url !== old && !failedCall(await tool(b, 'adamant_status', {})) && (await post(old, b.token, 'ping')).status === 503, [old, b.url]);
  await a.close(); await wait(300);
  check('a closed tab answers 503 and says what to do', /keep the tab open/.test((await tool(a, 'adamant_status', {})).text));
  check('no page errors in the whole run', problems.length === 0, problems);

  const [status, ms] = await silence;
  check('a tab that never answers gives 504 after 20 seconds', status === 504 && ms < 25000, [status, ms]);
  silent.ws.close(1000);

  // Last, because on a local server it uses up this visitor's allowance for a minute.
  const h = fakeTab(); await h.open;
  h.answer = x => h.reply(x, 'HTTP/1.1 200 OK\r\n\r\n{}');
  while (new Date().getSeconds() > 50) await wait(500);   // stay within one counting minute
  let served = 0, limited = 0;
  for (let i = 0; i < 280; i += 8) for (const r of await Promise.all([...Array(8)].map(() => post(h.url, 't', 'ping')))) r.status === 200 ? served++ : r.status === 429 && limited++;
  check('one OS answers at most 240 requests a minute', served <= 240 && served > 100 && limited >= 40, [served, limited]);
  h.ws.close(1000);
} finally {
  clearTimeout(limit);
  proc.kill();
  await gone;
  fs.rmSync(profile, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
}
console.log(`${passed} passed, ${failed} failed`);
process.exitCode = failed ? 1 : 0;
