// The audit log keeps every change and every refusal: audit.mjs MODULE.wasm
// Replaying ARM64 traffic cannot show this for refusals: that build keeps the oldest 16 of them, the port the newest 16.
import { createHmac } from 'node:crypto';
import { Machine } from './host.mjs';
let failed = 0, passed = 0;
const check = (name, ok, seen) => { ok ? passed++ : failed++; if (!ok) console.log(`FAIL ${name}  saw: ${JSON.stringify(seen)?.slice(0, 600)}`); };

const boot = () => { const os = new Machine(process.argv[2]); if (os.claim().status !== 200) throw Error('no owner'); return os; };
const reboot = os => { const again = new Machine(process.argv[2], { key: os.key, iid: os.iid, disk: os.stored, floor: os.floor }); again.token = os.token; return again; };
const http = (os, method, path, body = '', token = os.token) => os.http(method, path, body, token);
const tool = (os, name, args = {}, token = os.token) => os.mcp(name, args, token);
function acp(os, op, { flags = 0, a0 = 0n, payload = '', token = os.token } = {}) {
  const p = Buffer.from(payload), f = Buffer.alloc(64 + p.length);
  f.write('ADMNTACP'); f.writeUInt32LE(op, 8); f.writeUInt32LE(flags, 12); f.writeBigUInt64LE(a0, 32); f.writeBigUInt64LE(BigInt(p.length), 56); p.copy(f, 64);
  return http(os, 'POST', '/_acp', f, token).body.readUInt32LE(8);
}
const bySeq = l => l.sort((a, b) => a.seq - b.seq);
// What was done, and what was refused, each in order.
const log = os => { const d = tool(os, 'audit_logs').data; bySeq(d.entries); bySeq(d.refusals.entries); return d; };
const seal = (os, ns_mask, rights) => tool(os, 'factotum', { op: 'mint_cap', ns_mask, rights }).data.token;
const module = (os, op) => tool(os, 'status', { full: true }).data.service_handlers[op - 1];
const whole = l => l.entries.length === l.total_entries && l.entries.every((x, i) => x.seq === i + 1);
const newest = (list, total, n) => list.length === n && list.every((e, i) => e.seq === total - n + 1 + i);

// Parts of the packed state (pack in hal.bfc): 0 registers, 1 the volume, 2 the drafts of everybody (empty when there are none), 6 refusals.
function parts(os) {
  const s = Buffer.from(os.bytes()), out = []; let at = 80;
  for (let i = 0; i < 18; i++) { const n = s.readUInt32LE(8 + 4 * i); out.push(s.subarray(at, at += n)); }
  return out;
}
const volumes = os => parts(os).slice(1, 3);
const ring = v => v.subarray(45312, 53504).toString('base64') + v.subarray(59680, 59712).toString('base64');
const rest = v => Buffer.concat([v.subarray(0, 45312), v.subarray(53504, 59680), v.subarray(59712)]).toString('base64');
// The chain of tools/cow_format.py: HMAC-SHA-256(audit key, value before || record with its chain field zero), over `n` slots.
function chained(os) {
  const [regs, live, , , , , ref] = parts(os), key = createHmac('sha256', os.key).update('ADAMANT-KEY-AUD\0').digest();
  const run = (slots, n, count, base, head) => {
    let h = base;
    for (let seq = Math.max(1, count - n + 1); seq <= count; seq++) {
      const o = ((seq - 1) % n) * 128, r = Buffer.from(slots.subarray(o, o + 128)), stored = Buffer.from(r.subarray(16, 24));
      r.fill(0, 16, 24); h = createHmac('sha256', key).update(h).update(r).digest();
      if (Number(r.readBigUInt64LE()) !== seq || !stored.equals(h.subarray(0, 8))) return false;
    }
    return h.equals(head);
  };
  return run(live.subarray(45312), 64, regs.readUInt32LE(128), live.subarray(59680, 59712), regs.subarray(1200, 1232)) &&
    run(ref.subarray(72), 16, Number(ref.readBigUInt64LE(64)), ref.subarray(0, 32), ref.subarray(32, 64));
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
  check('the log tells the whole story in order', names.join() === 'boot:adamant_live,rest:config,put_file /web/a.html,snapshot_create,delete_file /web/a.html,kv_put /kv/k,snapshot_restore', names);
  const again = log(reboot(os));
  check('the restore is still in the log after a power cycle', whole(again) && again.entries.at(-2).event === 'mcp:adamant_snapshot_restore' && again.entries.at(-1).event === 'boot:adamant_live', again);
  check('every hash follows from the one before', chained(os));
  check('restoring twice loses nothing', !tool(os, 'snapshot_restore', { slot: 0 }).error && whole(log(os)) && !tool(os, 'rollback').error && whole(log(os)), log(os));
}

// Every refusal is recorded with status and caller, and changes nothing else.
{
  const os = boot(), reader = seal(os, 3, 1), full = seal(os, 255, 511), blind = seal(os, 64, 0), json = JSON.stringify, KV = { flags: 1, a0: 1n, payload: 'kv' };
  const who = t => t === os.token ? 1 : /^cap_/.test(t ?? '') && !/^cap_0{15}/.test(t) ? parseInt(t.slice(20, 28), 16) : 0;
  tool(os, 'put_file', { path: '/a.html', content: 'one', commit: true }); tool(os, 'snapshot_create');
  const T = (name, args, token) => [token, () => tool(os, name, args, token).status], H = (m, p, b, token) => [token, () => http(os, m, p, b, token).status], A = (op, o) => [o.token, () => acp(os, op, o)];
  const none = null, forged = 'cap_' + '0'.repeat(31) + '1_' + '0'.repeat(32), rotate = { rotate_token: 'x'.repeat(30), rotate_token_confirm: 'x'.repeat(30) };
  const cases = [
    ['put_file with a reader seal', 403, 'rights', T('put_file', { path: '/a.html', content: 'x', commit: true }, reader)],
    ['put_file without a credential', 401, 'no_credential', T('put_file', { path: '/a.html', content: 'x', commit: true }, none)],
    ['put_file with a made-up seal', 401, 'no_credential', T('put_file', { path: '/a.html', content: 'x', commit: true }, forged)],
    ['put_file with a seal for another namespace', 404, 'namespace', T('put_file', { path: '/a.html', content: 'x' }, blind)],
    ['delete_file', 403, 'rights', T('delete_file', { path: '/a.html' }, reader)],
    ['kv_put', 403, 'rights', T('kv_put', { key: 'k', value: 'v' }, reader)],
    ['commit', 403, 'rights', T('commit', {}, reader)],
    ['snapshot_restore', 404, 'namespace', T('snapshot_restore', { slot: 0 }, reader)],
    ['configure: owner token', 403, 'owner_only', T('configure', rotate, full)],
    ['rcpu_eval', 404, 'namespace', T('rcpu_eval', { handler_op: 1, param: 1 }, reader)],
    ['ab_upgrade', 404, 'namespace', T('system_power', { action: 'ab_upgrade', version: 9 }, reader)],
    ['mint_cap', 404, 'namespace', T('factotum', { op: 'mint_cap', ns_mask: 1, rights: 1 }, reader)],
    ['REST put_file with a reader seal', 403, 'rights', H('PUT', '/_adamant/site/a.html', 'x', reader)],
    ['REST put_file without a credential', 401, 'no_credential', H('PUT', '/_adamant/site/a.html', 'x', none)],
    ['REST kv_put with a wrong token', 401, 'no_credential', H('PUT', '/_adamant/kv/k', 'x', 'wrong')],
    ['REST commit', 403, 'rights', H('POST', '/_adamant/commit', '', reader)],
    ['REST owner token', 403, 'owner_only', H('POST', '/_adamant/config', json(rotate), full)],
    ['ACP kv_put with a reader seal', 403, 'rights', A(3, { ...KV, token: reader })],
    ['ACP kv_put without a credential', 401, 'no_credential', A(3, { ...KV, token: none })],
    ['ACP commit', 403, 'rights', A(6, { token: reader })],
  ];
  for (const [name, status, why, [token, run]] of cases) {
    const before = log(os), was = volumes(os).map(rest), got = run(), after = log(os), e = after.refusals.entries.at(-1);
    check(`${name}: ${status}`, got === status, got);
    check(`${name} is recorded once`, after.refusals.total_entries === before.refusals.total_entries + 1 && e.status === status && e.seq === after.refusals.total_entries && e.principal === who(token)
      && /^denied op=\d+ why=/.test(e.event) && e.event.endsWith('why=' + why), [after.refusals.total_entries - before.refusals.total_entries, e, who(token)]);
    check(`${name} is not mixed with the changes`, json(after.entries) === json(before.entries), after.entries.at(-1));
    check(`${name} changes nothing else`, volumes(os).map(rest).join() === was.join());
  }
  check('drafts hold no log of their own', (tool(os, 'put_file', { path: '/d.html', content: 'x' }), !/[^A=]/.test(ring(volumes(os)[1]))));

  // What the caller may do but the machine will not: in the record of the changes, with its status.
  for (const [name, status, event, run] of [
    ['an unproven module', 400, 'mcp:adamant_service_deploy', () => tool(os, 'service_deploy', { route: '/api/x', handler_op: 1, module_sha256: module(os, 1), sig_valid: true })],
    ['another module', 422, 'mcp:adamant_service_deploy', () => tool(os, 'service_deploy', { route: '/api/x', handler_op: 1, module_sha256: module(os, 2) })],
    ['a firewall rule that means nothing', 422, 'mcp:adamant_firewall_rule', () => tool(os, 'firewall_rule', { deny_ipv4: 1 })],
    ['a commit of a draft that somebody else has overtaken', 409, 'mcp:adamant_commit', () => { const other = seal(os, 1, 11);
      tool(os, 'put_file', { path: '/a.html', content: 'mine' }); tool(os, 'put_file', { path: '/a.html', content: 'theirs', commit: true }, other); return tool(os, 'commit'); }],
  ]) {
    const n = log(os).total_entries, r = run(), l = log(os), mine = l.entries.filter(e => e.seq > n);
    check(`${name} is refused and recorded`, r.status === status && mine.filter(e => e.status === status).length === 1 && mine.at(-1).event.split(' ')[0] === event && mine.at(-1).status === status && mine.at(-1).principal === 1, [r.status, mine]);
  }

  tool(os, 'rollback');

  // Harmless requests are neither.
  const n = log(os);
  http(os, 'GET', '/', '', none); http(os, 'GET', '/none', '', none); http(os, 'GET', '/_adamant/health', '', none); http(os, 'GET', '/_adamant/none', '', none);
  http(os, 'POST', '/mcp', { jsonrpc: '2.0', id: 1, method: 'tools/list' }, none); tool(os, 'about', {}, none); tool(os, 'status', {}, none);
  tool(os, 'get_file', { path: '/none' }); tool(os, 'put_file', {}); tool(os, 'configure', { disk_enc: true }); tool(os, 'commit', { al: true }); tool(os, 'get_file', { path: '/a.html' }, reader); acp(os, 1, { token: none });
  check('reads, missing files and bad arguments add no entries', json(log(os)) === json(n), log(os).entries.slice(-3));

  check('a delete that finds nothing is recorded with its status, as on ARM64', tool(os, 'delete_file', { path: '/none' }).error && log(os).entries.at(-1).status === 404 && log(os).total_entries === n.total_entries + 1);

  // Refusals cannot push out the record of a change, and changes cannot push out refusals.
  const had = log(os).entries;
  for (let i = 0; i < 300; i++) i % 3 ? tool(os, 'put_file', { path: '/a.html', content: 'x' }, i % 2 ? none : reader) : http(os, 'PUT', '/_adamant/kv/k', 'x', none);
  let l = log(os);
  check('300 refusals leave every change in the log', json(l.entries) === json(had) && had.length > 4, l.entries.length);
  check('the 16 newest refusals are kept', newest(l.refusals.entries, l.refusals.total_entries, 16) && l.refusals.total_entries === n.refusals.total_entries + 300, l.refusals);
  const refusals = json(l.refusals);
  for (let i = 0; i < 80; i++) tool(os, 'kv_put', { key: 'k', value: 'v' + i });
  l = log(os);
  check('the 64 newest changes are kept beside them', newest(l.entries, l.total_entries, 64) && json(l.refusals) === refusals, l.entries.map(e => e.seq));
  check('hashes still follow after both logs wrapped', chained(os));
  tool(os, 'commit'); const kept = log(os), os2 = reboot(os), back = log(os2);
  check('a power cycle keeps the committed log', json(back.entries.slice(0, -1)) === json(kept.entries.slice(1)) && back.total_entries === kept.total_entries + 1 && back.entries.at(-1).event === 'boot:adamant_live', back);
  check('and the refusals', json(back.refusals) === json(kept.refusals) && chained(os2), back.refusals);

  // Refusals on the disk are taken over only as they were written, and only with the volume they belong to.
  const disk = os.stored;
  for (const [name, at] of [['a changed refusal', disk.length - 100], ['a changed count', disk.length - 2160 + 64]]) {
    os.stored = Buffer.from(disk); os.stored[at] ^= 1;
    const r = reboot(os), l2 = log(r);
    check(`${name} empties the list and nothing else`, l2.refusals.entries.length === 0 && json(l2.entries.slice(0, -1)) === json(kept.entries.slice(1)), l2.refusals);
  }
  os.stored = disk;
}

// Entries for changes: one each, and written before the commit they describe.
{
  const os = boot(), steps = [
    ['rest:kv_put /kv/r', () => http(os, 'PUT', '/_adamant/kv/r', '1').status < 300], ['rest:put_file /web/r.txt', () => http(os, 'PUT', '/_adamant/site/r.txt', '1').status < 300],
    ['rest:rollback', () => http(os, 'POST', '/_adamant/rollback').status === 200], ['rest:commit', () => http(os, 'POST', '/_adamant/commit').status === 200],
    ['acp:kv_put_cas /kv/k', () => acp(os, 3, { flags: 1, a0: 1n, payload: 'kv' }) < 300], ['acp:commit_merkle', () => acp(os, 6) === 200],
    ['mcp:adamant_plumb', () => !tool(os, 'service_deploy', { route: '/api/x', handler_op: 1, module_sha256: module(os, 1), plumb: true }).error && [...Array(16).keys()].some(i => !tool(os, 'plumb', { dst_port: i, param: 3 }).error)],
  ];
  for (const [event, run] of steps) {
    const n = log(os).total_entries, ok = run(), l = log(os), mine = l.entries.filter(e => e.seq > n && e.event === event);
    check(`${event} is recorded once`, ok && mine.length === 1, [ok, l.entries.slice(-3)]);
    if (/commit|cas/.test(event)) check(`${event} is in the volume it committed`, log(reboot(os)).entries.some(e => e.seq === mine[0]?.seq && e.event === event));
  }
  for (let i = 0; i < 8; i++) tool(os, 'snapshot_create');
  check('a snapshot refused for lack of space is logged as 507', tool(os, 'snapshot_create').error && log(os).entries.at(-1).status === 507, log(os).entries.at(-1));
}

// A commit that the host could not store is an error, and nothing of it stays.
{
  const os = boot(); tool(os, 'put_file', { path: '/s.txt', content: 'staged' });
  const was = volumes(os).map(rest).join(), disk = os.stored, gen = os.reg(288);
  const r = os.mcp('commit', {}, os.token, { storageFails: true });
  check('a commit without storage is a 507', r.status === 507 && r.error, r);
  check('it leaves volumes, generation and disk alone', volumes(os).map(rest).join() === was && os.reg(288) === gen && os.stored === disk);
  const e = log(os).entries.at(-1);
  check('and is recorded as failed', e.event === 'mcp:adamant_commit' && e.status === 507, e);
  check('the next commit succeeds', !tool(os, 'commit').error && http(os, 'GET', '/s.txt', '', null).body.toString() === 'staged');
}
console.log(JSON.stringify({ passed, failed }));
process.exit(failed ? 1 : 0);
