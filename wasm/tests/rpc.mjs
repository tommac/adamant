// One machine driven from Python: rpc.mjs MODULE.wasm. Reads JSON lines from stdin, answers each with one line.
//   ["boot", disk, seed, iid, now, nvram]   ["ask", request, flags, now, fails]   ["load", state]   ["state"]
//   ["disk"]   ["uart"]   ["call", function, argument...]
// Bytes travel as base64 strings with a leading "=", integers as decimal strings.
// "ask" does what the page does: when the state has a new volume on its disk and `fails` is 1, storing it has failed, and the
// request runs again on the old state with the flag that says so.
import readline from 'node:readline';
import { Os, FULL } from './host.mjs';
const os = new Os(process.argv[2]);
const dec = x => typeof x === 'string' && x[0] === '=' ? Buffer.from(x.slice(1), 'base64') : x;
const enc = b => '=' + Buffer.from(b).toString('base64');
let floor;       // of the disk that the host has
// Arguments of one call and its result; the heap goes back to the state alone afterwards.
const run = (name, args) => os.ex[name](...args.map(a => a instanceof Uint8Array ? os.put(a) : BigInt(a)));
const tidy = r => { os.state = os.ex.rt_compact(os.state ?? os.put('')); return r; };
const ops = {
  boot(disk, seed, iid, now, nvram) { os.boot(disk, seed, iid, BigInt(now), nvram); floor = os.floorNow(); return null; },
  ask(req, flags, now, fails) {
    const before = os.bytes();
    let out = os.handle(req, BigInt(now), BigInt(flags)), stored = false;
    if (floor.compare(os.floorNow())) {
      if (fails) { os.load(before); out = os.handle(req, BigInt(now), BigInt(flags) | FULL); if (floor.compare(os.floorNow())) throw Error('a commit without storage'); }
      else { floor = os.floorNow(); stored = true; }
    }
    return [enc(out), stored];
  },
  load(s) { os.load(s); floor = os.floorNow(); return null; },
  state() { return enc(os.bytes()); },
  disk() { return enc(os.disk()); },
  uart() { return os.uart(); },
  call(name, ...args) { const v = run(name, args); return tidy(typeof v === 'bigint' ? String(BigInt.asIntN(64, v)) : v); },
  bytes(name, ...args) { return tidy(enc(os.get(run(name, args)))); },
};
for await (const line of readline.createInterface({ input: process.stdin })) {
  let r;
  try { const [op, ...args] = JSON.parse(line); r = [true, ops[op](...args.map(dec))]; } catch (e) { r = [false, String(e.stack ?? e)]; }
  process.stdout.write(JSON.stringify(r) + '\n');
}
