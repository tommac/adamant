// Call unit functions in wasm and print their results: units.mjs MODULE.wasm NAME...
// h_* functions return a digest; t_* tests return nothing and trap when an assertion fails.
import { Os } from './host.mjs';
const [, , wasm, ...names] = process.argv, out = {};
for (const n of names) {
  const os = new Os(wasm), v = os.ex[n]();
  out[n] = n.startsWith('h_') ? Buffer.from(os.get(v)).toString() : 'passed';
}
console.log(JSON.stringify(out));
