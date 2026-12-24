// Requests that no other test sent, each found by a planted fault that every test had missed: gaps.mjs MODULE.wasm
// The faults are in paper/browser_port/unnoticed.json.
import { Machine } from './host.mjs';
let failed = 0, passed = 0;
const check = (name, ok, seen) => { ok ? passed++ : failed++; if (!ok) console.log(`FAIL ${name}  saw: ${JSON.stringify(seen)?.slice(0, 600)}`); };
const os = new Machine(process.argv[2]);
if (os.claim().status !== 200) throw Error('no owner');
const raw = s => os.send(Buffer.from(s)).toString('latin1');
{
  const as = scheme => raw(`GET /_adamant/config HTTP/1.1\r\nHost: a\r\nAuthorization: ${scheme} ${os.token}\r\n\r\n`).slice(9, 12), seen = ['Bearer', 'bearer', 'Basic', 'Digest', 'Bearex'].map(as);
  check('the owner token counts only as a bearer token', seen[0] !== '401' && seen[1] === seen[0] && seen.slice(2).every(s => s === '401'), seen);
}
{
  const r = os.mcp('put_file', { path: '/a.zip', content: 'x', commit: true }), type = os.http('GET', '/a.zip', '', null).head.match(/^content-type: (.*)$/im)?.[1];
  check('a .zip file is served as one', r.status === 200 && type === 'application/zip', type);
}
{
  const r = raw('GET / HTTP/2.0\r\nHost: a\r\n\r\n');
  check('an HTTP version that is not supported is named as the reason', r.startsWith('HTTP/1.1 505 ') && r.endsWith('{"ok":false,"error":"http_version_not_supported","status":505}'), r);
}
{
  const seen = Array.from({ length: 40 }, () => os.http('GET', '/_adamant/config', '', 'cap_' + 'a'.repeat(40)).status);
  check('malformed seals count as wrong attempts', seen[0] === 401 && seen.at(-1) === 429, seen);
}
console.log(JSON.stringify({ passed, failed }));
process.exit(failed ? 1 : 0);
