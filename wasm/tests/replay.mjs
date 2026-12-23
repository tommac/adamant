// Replay recorded ARM64 exchanges on the wasm build and compare bytes: replay.mjs MODULE.wasm RECORD.json...
//
// The recorded boot keys and tick counts are loaded first, so responses must match exactly, except:
//   * the scheduler slot (bits 16-19 of the status word), which follows the ARM64 network loop;
//   * smp_cores, mmu_wx_active and the PTE counters, which describe hardware;
//   * P-256 signatures: ARM64 mixes its cycle counter into the nonce, so both are verified instead;
//   * ARM64 defects listed in KNOWN, counted separately.
import crypto from 'node:crypto';
import fs from 'node:fs';
import { Os } from './host.mjs';
const [, , wasm, ...files] = process.argv;
const bin = s => new Uint8Array(Buffer.from(s, 'base64')), lat = b => Buffer.from(b).toString('latin1');
const total = { exchanges: 0, different: 0, signatures: 0, known: 0, volumes: 0 };
const HW = [[/(\\?"(?:smp_cores|mmu_ptes_verified)\\?":)\d+/g, '$1N'], [/(\\?"mmu_wx_active\\?":)(true|false)/g, '$1N'], [/(\nadamant_mmu\w* )\d+/g, '$1N']];
const HEAD = /^HEAD \/(metrics|_adamant\/|_baifai\/)/;
// adamant_rcpu_eval without kv_key: ARM64 uses a register that json_extract_str overwrote as the KV value.
const KNOWN = (req, got) => req.includes('adamant_rcpu_eval') && !req.includes('kv_key') && got.includes('\\"result\\":0,');

function norm(b, req) {
  b = Uint8Array.from(b);
  const acp = lat(b).indexOf('\r\n\r\nADMNTACP');
  if (acp >= 0) b[acp + 22] &= 0xf0;
  let s = lat(b), t = s;
  for (const [re, to] of HW) t = t.replace(re, to);
  return t !== s || HEAD.test(req) ? t.replace(/Content-Length: \d+/, 'Content-Length: N') : t;
}
function signed(resp, req) {
  const body = s => s.slice(s.indexOf('\r\n\r\n') + 4), t = JSON.parse(JSON.parse(body(resp)).result.content[0].text);
  const pub = Object.values(t).find(v => /^04[0-9a-f]{128}$/.test(v)), q = Buffer.from(pub, 'hex');
  const key = crypto.createPublicKey({ format: 'jwk', key: { kty: 'EC', crv: 'P-256', x: q.subarray(1, 33).toString('base64url'), y: q.subarray(33).toString('base64url') } });
  const msg = Buffer.from(JSON.parse(body(req)).params.arguments.data_hex, 'hex');
  return crypto.verify('sha256', msg, key, Buffer.from(t.signature_der, 'hex')) && pub;
}
function extents(v) {
  const d = new DataView(v.buffer, v.byteOffset), out = [];
  for (const [base, stride, slots, len] of [[256, 192, 128, 24], [24832, 256, 64, 16]])
    for (let p = base; p < base + stride * slots; p += stride)
      if (d.getUint32(p, true)) out.push([lat(v.slice(p + 32, p + 32 + d.getUint32(p + len, true))), d.getUint32(p + 8, true), d.getUint32(p + 12, true)]);
  return out;
}
function volumes(os) {
  const s = os.bytes(), d = new DataView(s.buffer), a = 72 + d.getUint32(8, true), b = a + d.getUint32(12, true);
  return [s.slice(a, b), s.slice(b, b + d.getUint32(16, true))];
}
let diverged;
const fail = (file, n, what, want, got) => {
  total.different++;
  if (diverged) return; // later differences follow from the first one
  diverged = true;
  let i = 0; while (i < want.length && want[i] === got[i]) i++;
  console.log(`${file} #${n} ${what}\n   arm64 ${JSON.stringify(want.slice(Math.max(0, i - 50), i + 110))}\n   wasm  ${JSON.stringify(got.slice(Math.max(0, i - 50), i + 110))}`);
};
for (const path of files) {
  const R = JSON.parse(fs.readFileSync(path)), file = path.split('/').pop(), os = new Os(wasm), st = bin(R.state), sv = new DataView(st.buffer);
  diverged = false;
  os.boot(new Uint8Array(0), new Uint8Array(48).fill(7), R.iid, BigInt(R.tick));
  const live = volumes(os)[0];
  if (Buffer.compare(live, bin(R.live).slice(0, live.length))) fail(file, 0, 'boot volume', '', '');
  const s = os.bytes(), d = new DataView(s.buffer), reg = 72;
  d.setBigUint64(reg, BigInt.asUintN(64, BigInt(R.x21)), true);
  d.setBigUint64(reg + 24, BigInt(sv.getUint32(0x11C, true)), true);
  d.setBigUint64(reg + 240, BigInt(sv.getUint32(0x1C70, true)), true);
  for (const [to, from, n] of [[8, 0x1E8, 16], [320, 0x2C0, 32], [352, 0x2E0, 32], [384, 0x1800, 64], [448, 0x1C00, 32], [480, 0x1C20, 65]]) s.set(st.slice(from, from + n), reg + to);
  os.load(s);
  R.ex.forEach((e, k) => {
    const req = lat(bin(e.req)), head = req.split('\r\n')[0].slice(0, 70);
    total.exchanges++;
    let got; try { got = os.handle(bin(e.req), BigInt(e.tick)); } catch (x) { return fail(file, k + 1, head, 'no trap', x.message); }
    const a = norm(bin(e.resp), req), b = norm(got, req);
    if (e.resp !== '' && a !== b) {
      const pub = req.includes('"sign_p256"') && signed(a, req);
      if (pub && pub === signed(b, req)) total.signatures++;
      else if (KNOWN(req, b)) total.known++;
      else fail(file, k + 1, head, a, b);
    }
    volumes(os).forEach((v, i) => { const x = JSON.stringify(e.ext[i]), y = JSON.stringify(extents(v)); if (x !== y) fail(file, k + 1, `${head} (${['live', 'staged'][i]} extents)`, x, y); });
  });
  // Final volumes, up to the committed arena. ARM64 writes the superblock magic as ADMNCTOW.
  volumes(os).forEach((v, i) => {
    const w = bin(R.end[i]); if (lat(w.slice(0, 8)) === 'ADMNCTOW') w.set([0x54, 0x43], 4);
    const n = 61696 + new DataView(w.buffer).getUint32(16, true);
    total.volumes++;
    if (Buffer.compare(v.slice(0, n), w.slice(0, n))) fail(file, R.ex.length, ['live', 'staged'][i] + ' volume bytes', lat(w.slice(0, n)), lat(v.slice(0, n)));
  });
}
console.log(JSON.stringify(total));
process.exit(total.different ? 1 : 0);
