// The audit log keeps every change and every refusal: audit.mjs MODULE.wasm
// The comparison with ARM64 cannot show this, because the ARM64 build loses entries.
import { Os } from './host.mjs';
const IID = 'i-0audit', enc = new TextEncoder(), dec = new TextDecoder();
let failed = 0, passed = 0;
const check = (name, ok, seen) => { ok ? passed++ : failed++; if (!ok) console.log(`FAIL ${name}  saw: ${JSON.stringify(seen)?.slice(0, 600)}`); };

const boot = (disk = new Uint8Array(0), now = 5n) => { const os = new Os(process.argv[2]); os.boot(disk, new Uint8Array(48).fill(7), IID, now); os.now = now; return os; };
const disk = os => { const d = os.get(os.ex.os_disk(os.state)); return d; };
function http(os, method, path, body = '', token = IID) {
  const b = typeof body === 'string' ? enc.encode(body) : body;
  const head = enc.encode(`${method} ${path} HTTP/1.1\r\nHost: a\r\n${token ? `Authorization: Bearer ${token}\r\n` : ''}Content-Length: ${b.length}\r\n\r\n`);
  const raw = new Uint8Array(head.length + b.length); raw.set(head); raw.set(b, head.length);
  const out = os.handle(raw, os.now += 1000n), s = Buffer.from(out).toString('latin1');
  return { status: +s.slice(9, 12), body: s.slice(s.indexOf('\r\n\r\n') + 4) };
}
function tool(os, name, args = {}, token = IID) {
  const r = http(os, 'POST', '/mcp', JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name: 'adamant_' + name, arguments: args } }), token);
  const res = JSON.parse(r.body).result;
  return { error: r.status !== 200 || res?.isError !== false, data: res && JSON.parse(res.content[0].text) };
}
function acp(os, op, { flags = 0, a0 = 0n, payload = '', token = IID } = {}) {
  const p = enc.encode(payload), f = new Uint8Array(64 + p.length), d = new DataView(f.buffer);
  f.set(enc.encode('ADMNTACP')); d.setUint32(8, op, true); d.setUint32(12, flags, true); d.setBigUint64(32, a0, true); d.setBigUint64(56, BigInt(p.length), true); f.set(p, 64);
  return Buffer.from(http(os, 'POST', '/_acp', f, token).body, 'latin1').readUInt32LE(8);
}
const log = os => tool(os, 'audit_logs').data;
const seal = (os, ns_mask, rights) => Object.values(tool(os, 'factotum', { op: 'mint_cap', ns_mask, rights }).data).find(v => /^cap_/.test(v));
const ordered = e => e.every((x, i) => !i || x.seq > e[i - 1].seq), whole = l => l.entries.length === l.total_entries && l.entries.every((x, i) => x.seq === i + 1);

// Live and staged volumes, and the log as it lies in each.
function volumes(os) {
  const s = os.bytes(), d = new DataView(s.buffer), a = 72 + d.getUint32(8, true), b = a + d.getUint32(12, true);
  return [s.slice(a, b), s.slice(b, b + d.getUint32(16, true))];
}
const ring = v => Buffer.from(v.slice(45312, 53504)).toString('base64'), rest = v => Buffer.concat([v.slice(0, 45312), v.slice(53504)]).toString('base64');
function chained(os) {
  const v = volumes(os)[0], d = new DataView(v.buffer), M = (1n << 64n) - 1n, step = (h, x) => (h ^ x) * 0x100000001b3n & M, at = {};
  for (let o = 45312; o < 53504; o += 128) {
    const n = d.getUint32(o + 28, true), seq = d.getBigUint64(o, true); if (!seq) continue;
    let f = 0xcbf29ce484222325n; for (const c of v.slice(o + 32, o + 32 + n)) f = step(f, BigInt(c));
    at[seq] = { hash: d.getBigUint64(o + 16, true), word: (d.getBigUint64(o + 8, true) << 16n | (d.getBigUint64(o + 8, true) >> 48n) << 10n | BigInt(d.getUint32(o + 24, true))) & M, f };
  }
  const pairs = Object.keys(at).filter(q => at[q - 1]);
  return pairs.length >= 5 && pairs.every(q => step(step(at[q - 1].hash, at[q].word), at[q].f) === at[q].hash);
}

// Restoring a snapshot keeps what happened since.
{
  const os = boot();
  tool(os, 'put_file', { path: '/a.html', content: 'one', commit: true });
  check('snapshot', !tool(os, 'snapshot_create').error);
  tool(os, 'delete_file', { path: '/a.html', commit: true });
  tool(os, 'kv_put', { key: 'k', value: 'v' });
  check('restore', !tool(os, 'snapshot_restore', { slot: 0 }).error && !tool(os, 'get_file', { path: '/a.html' }).error);
  const l = log(os), names = l.entries.map(e => e.event.replace('mcp:adamant_', ''));
  check('no entry is missing after a restore', whole(l), l);
  check('the log tells the whole story in order', names.join() === 'boot:adamant_live,put_file,snapshot_create,delete_file,kv_put,snapshot_restore', names);
  const again = log(boot(disk(os)));
  check('the restore is still in the log after a power cycle', whole(again) && again.entries.at(-2).event === 'mcp:adamant_snapshot_restore' && again.entries.at(-1).event === 'boot:adamant_live', again);
  check('every hash follows from the one before', chained(os));
  check('restoring twice loses nothing', !tool(os, 'snapshot_restore', { slot: 0 }).error && whole(log(os)) && !tool(os, 'rollback').error && whole(log(os)), log(os));
}

// Every refusal is recorded with its status, and changes nothing else.
{
  const os = boot(), reader = seal(os, 3, 1), full = seal(os, 255, 65535), blind = seal(os, 64, 0), json = JSON.stringify, KV = { flags: 1, a0: 1n, payload: 'kv' };
  tool(os, 'put_file', { path: '/a.html', content: 'one', commit: true }); tool(os, 'snapshot_create');
  const T = (name, args, token) => () => tool(os, name, args, token).error, H = (m, p, b, token, st) => () => http(os, m, p, b, token).status === st;
  const cases = [
    ['mcp:adamant_put_file', 403, T('put_file', { path: '/a.html', content: 'x', commit: true }, reader)],
    ['mcp:adamant_put_file', 401, T('put_file', { path: '/a.html', content: 'x', commit: true }, null)],
    ['mcp:adamant_put_file', 401, T('put_file', { path: '/a.html', content: 'x', commit: true }, 'cap_0000000000000001_0000000000000001')],
    ['mcp:adamant_put_file', 404, T('put_file', { path: '/a.html', content: 'x' }, blind)],
    ['mcp:adamant_delete_file', 403, T('delete_file', { path: '/a.html' }, reader)],
    ['mcp:adamant_kv_put', 403, T('kv_put', { key: 'k', value: 'v' }, reader)],
    ['mcp:adamant_commit', 403, T('commit', {}, reader)],
    ['mcp:adamant_snapshot_restore', 404, T('snapshot_restore', { slot: 0 }, reader)],
    ['mcp:adamant_audit_logs', 404, T('audit_logs', {}, reader)],
    ['mcp:adamant_configure', 403, T('configure', { rotate_token: 'delegated-takeover' }, full)],
    ['mcp:adamant_ns_walk', 405, T('ns_walk', { path: '/dump/0/www/index.html', op: 'write' })],
    ['mcp:adamant_rcpu_eval', 422, T('rcpu_eval', { handler_op: 1, param: 1, proven_total: 0 })],
    ['mcp:adamant_ab_upgrade', 403, T('system_power', { action: 'ab_upgrade', version: 9, sig_ok: 0 })],
    ['factotum:export_private', 403, T('factotum', { op: 'export_private_key' })],
    ['rest:put_file', 403, H('PUT', '/_adamant/site/a.html', 'x', reader, 403)],
    ['rest:put_file', 401, H('PUT', '/_adamant/site/a.html', 'x', null, 401)],
    ['rest:kv_put', 401, H('PUT', '/_adamant/kv/k', 'x', 'wrong', 401)],
    ['rest:commit', 403, H('POST', '/_adamant/commit', '', reader, 403)],
    ['rest:config', 403, H('POST', '/_adamant/config', json({ rotate_token: 'delegated-takeover' }), full, 403)],
    ['rest:status', 401, H('GET', '/_adamant/status', '', null, 401)],
    ['acp:kv_put_cas', 403, () => acp(os, 3, { ...KV, token: reader }) === 403],
    ['acp:kv_put_cas', 401, () => acp(os, 3, { ...KV, token: null }) === 401],
    ['acp:commit_merkle', 403, () => acp(os, 6, { token: reader }) === 403],
  ];
  for (const [event, status, run] of cases) {
    const before = log(os), was = volumes(os).map(rest), refused = run(), after = log(os), e = after.entries.at(-1);
    check(`${event} ${status} is refused`, refused);
    check(`${event} ${status} is recorded once`, after.total_entries === before.total_entries + 1 && e.event === event && e.status === status && e.seq === after.total_entries, [after.total_entries - before.total_entries, e]);
    check(`${event} ${status} changes nothing else`, volumes(os).map(rest).join() === was.join());
  }
  check('live and staged hold the same log', ring(volumes(os)[0]) === ring(volumes(os)[1]));

  // Harmless requests are not refusals.
  const n = log(os).total_entries;
  http(os, 'GET', '/', '', null); http(os, 'GET', '/none', '', null); http(os, 'GET', '/_adamant/health', '', null); http(os, 'GET', '/_adamant/none', '', null);
  http(os, 'POST', '/mcp', json({ jsonrpc: '2.0', id: 1, method: 'tools/list' }), null); tool(os, 'about', {}, null); tool(os, 'status', {}, null);
  tool(os, 'get_file', { path: '/none' }); tool(os, 'delete_file', { path: '/none' }); tool(os, 'put_file', {}); tool(os, 'get_file', { path: '/a.html' }, reader); acp(os, 1, { token: null });
  check('reads, missing files and bad arguments add no entries', log(os).total_entries === n, log(os).entries.slice(-3));

  // Refusals cannot push out the record of a change.
  const changes = l => l.entries.filter(e => e.status < 300), had = changes(log(os));
  for (let i = 0; i < 300; i++) i % 3 ? tool(os, 'put_file', { path: '/a.html', content: 'x' }, i % 2 ? null : reader) : http(os, 'PUT', '/_adamant/kv/k', 'x', null);
  let l = log(os);
  check('300 refusals leave every change in the log', JSON.stringify(changes(l)) === JSON.stringify(had) && had.length > 4, changes(l));
  check('the 16 newest refusals are kept', l.entries.length === had.length + 16 && l.entries.slice(-16).every((e, i) => e.seq === l.total_entries - 15 + i), l.entries.slice(-17));
  const refusals = l.entries.slice(-16);
  for (let i = 0; i < 60; i++) tool(os, 'kv_put', { key: 'k', value: 'v' + i });
  l = log(os);
  check('the 48 newest changes are kept beside them', l.entries.length === 64 && ordered(l.entries) && JSON.stringify(l.entries.slice(0, 16)) === JSON.stringify(refusals) && l.entries.slice(16).every((e, i) => e.seq === l.total_entries - 47 + i), l.entries.map(e => e.seq));
  check('hashes still follow after the log wrapped', chained(os));
  tool(os, 'commit'); const kept = log(os), back = log(boot(disk(os)));
  check('a power cycle keeps the committed log', JSON.stringify(back.entries.slice(0, -1)) === JSON.stringify(kept.entries.filter(e => e.seq !== back.entries.at(-1).seq && back.entries.some(b => b.seq === e.seq))) && back.total_entries === kept.total_entries + 1, back);
}

// Entries for changes: one each, and written before the commit they describe.
{
  const os = boot(), steps = [
    ['rest:kv_put', () => http(os, 'PUT', '/_adamant/kv/r', '1').status < 300], ['rest:put_file', () => http(os, 'PUT', '/_adamant/site/r.txt', '1').status < 300],
    ['rest:rollback', () => http(os, 'POST', '/_adamant/rollback').status === 200], ['rest:commit', () => http(os, 'POST', '/_adamant/commit').status === 200],
    ['acp:kv_put_cas', () => acp(os, 3, { flags: 1, a0: 1n, payload: 'kv' }) < 300], ['acp:commit_merkle', () => acp(os, 6) === 200],
    ['mcp:adamant_plumb', () => !tool(os, 'service_deploy', { route: '/api/x', handler_op: 1, proven_total: 1 }).error && [...Array(16).keys()].some(i => !tool(os, 'plumb', { dst_port: i, param: 3 }).error)],
  ];
  for (const [event, run] of steps) {
    const n = log(os).total_entries, ok = run(), l = log(os), mine = l.entries.filter(e => e.seq > n && e.event === event);
    check(`${event} is recorded once`, ok && mine.length === 1, [ok, l.entries.slice(-3)]);
    if (/commit|cas/.test(event)) check(`${event} is in the volume it committed`, log(boot(disk(os))).entries.some(e => e.seq === mine[0]?.seq && e.event === event));
  }
  for (let i = 0; i < 8; i++) tool(os, 'snapshot_create');
  check('a snapshot refused for lack of space is logged as 507', tool(os, 'snapshot_create').error && log(os).entries.at(-1).status === 507, log(os).entries.at(-1));
}

// Who asked, for what and when; and what the log must not contain.
const NOW = 1766500000000000n;
{
  const os = boot(undefined, NOW), reader = seal(os, 3, 1), last = () => log(os).entries.at(-1);
  const is = (name, by, target, event) => { const e = last(); check(name, e.by === by && e.target === target && (!event || e.event === event), e); };
  check('boot has no caller', !('by' in log(os).entries[0]) && !('target' in log(os).entries[0]), log(os).entries[0]);
  is('a mint names the new seal', 'owner', 'seal:3:1', 'factotum:mint_cap');
  tool(os, 'put_file', { path: '/a.html', content: 'SECRET-BODY' }); is('put_file names the path', 'owner', '/a.html');
  tool(os, 'put_file', { path: '/a.html', content: 'x' }, reader); is('a refused seal is named', 'seal:3:1', '/a.html');
  tool(os, 'put_file', { path: '/a.html', content: 'x' }, null); is('a caller without a token is anonymous', 'anonymous', '/a.html');
  tool(os, 'kv_put', { key: 'tom/mood', value: 'SECRET-VALUE' }); is('kv_put names the key', 'owner', 'tom/mood');
  http(os, 'PUT', '/_adamant/kv/rest?q=SECRET-QUERY', 'SECRET-VALUE', null); is('REST names the path without its query', 'anonymous', '/_adamant/kv/rest', 'rest:kv_put');
  acp(os, 3, { flags: 1, a0: 3n, payload: 'binSECRET-VALUE' }); is('ACP names the key', 'owner', 'bin', 'acp:kv_put_cas');
  tool(os, 'snapshot_create'); is('no target when there is none', 'owner', undefined, 'mcp:adamant_snapshot_create');
  tool(os, 'snapshot_restore', { slot: 0 }); is('a restore names the slot', 'owner', 'slot:0');
  tool(os, 'put_file', { path: '/a b"\\\n\u00e9' + 'z'.repeat(100), content: 'x' }, null);
  const e = last(); check('a hostile path is cut and made harmless', e.by === 'anonymous' && /^\/a\?b[!-~]+$/.test(e.target) && e.target.length === 48, e);
  tool(os, 'put_file', { path: '/b.html', content: 'x' }); is('nothing is left over from the request before', 'owner', '/b.html');
  tool(os, 'configure', { rotate_token: 'SECRET-TOKEN-1' });
  const text = JSON.stringify(tool(os, 'audit_logs', {}, 'SECRET-TOKEN-1').data);
  check('no content, value, query or token is in the log', text.includes('adamant_configure') && !/SECRET|cap_|i-0audit/.test(text) && !/SECRET/.test(Buffer.from(ring(volumes(os)[0]), 'base64').toString('latin1')), text);
  const l = JSON.parse(text).entries;
  check('entries carry the time', l.every((x, i) => Math.abs(x.time_ms - Number(NOW / 1000n)) < 1000 && (!i || x.time_ms >= l[i - 1].time_ms)), l[1]);
  check('hashes cover a present-day clock', chained(os));
  const old = boot(); tool(old, 'kv_put', { key: 'k', value: 'v' });
  check('an entry timed from boot shows no date', log(old).entries.every(x => !('time_ms' in x)), log(old).entries.at(-1));
}

// How much of the log a reload would lose.
{
  const os = boot(undefined, NOW);
  tool(os, 'commit'); check('nothing is unsaved after a commit', log(os).unsaved_entries === 0, log(os).unsaved_entries);
  tool(os, 'kv_put', { key: 'k', value: 'v' }); tool(os, 'put_file', { path: '/x', content: 'x' }, null);
  const l = log(os), back = log(boot(disk(os), NOW));
  check('unsaved entries are counted', l.unsaved_entries === 2, l.unsaved_entries);
  check('exactly those are lost by a reload', back.total_entries === l.total_entries - 2 + 1 && back.entries.at(-1).event === 'boot:adamant_live' && back.unsaved_entries === 1, back);
}

// JSON-RPC ids, and the tools a seal is shown.
{
  const os = boot(), rpc = (id, method, params, token = IID) => JSON.parse(http(os, 'POST', '/mcp', JSON.stringify({ jsonrpc: '2.0', id, method, params }), token).body);
  const call = { name: 'adamant_list_files', arguments: {} };
  for (const id of [6, 'abc', '3f0c2a52-7d5e-4a51-9a55-0f6d2c1b7e11', 'x'.repeat(127)]) {
    check(`id ${String(id).slice(0, 40)} comes back`, rpc(id, 'ping').id === id, rpc(id, 'ping'));
    const r = rpc(id, 'tools/call', call, null); check(`id ${String(id).slice(0, 40)} comes back with a 401`, r.id === id && r.error.code === -32001, r);
  }
  check('an id that is too long becomes null, not broken JSON', rpc('y'.repeat(300), 'ping').id === null);
  const names = token => rpc(1, 'tools/list', {}, token).result.tools.map(t => t.name.slice(8)), all = names(IID);
  check('the owner sees all tools', all.length === 23 && new Set(all).size === 23, all);
  check('without a token only the public tools are listed', names(null).length === 2, names(null));
  for (const [ns, rights] of [[3, 1], [1, 1], [2, 3], [64, 0], [255, 65535], [255, 1]]) {
    const token = seal(os, ns, rights), seen = names(token), open = [];
    for (const n of all) {   // without arguments a permitted tool fails on its arguments, not on rights
      const r = rpc(1, 'tools/call', { name: 'adamant_' + n, arguments: {} }, token), text = r.result ? r.result.content[0].text : JSON.stringify(r);
      const logged = log(os).entries.at(-1);
      if (!(r.result?.isError && /forbidden_by_factotum|unnameable_in_agent/.test(text) && [403, 404].includes(logged.status) && logged.event === 'mcp:adamant_' + n)) open.push(n);
    }
    check(`seal ${ns}/${rights} sees exactly the tools it may call`, seen.join() === open.join(), { seen, open });
  }
}
console.log(JSON.stringify({ passed, failed }));
process.exit(failed ? 1 : 0);
