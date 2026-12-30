import fs from 'fs';
for (const b of ['false','true']) {
  const mod = new WebAssembly.Module(fs.readFileSync(`.deps/report-fault/fault-${b}.wasm`));
  const i = new WebAssembly.Instance(mod, {});
  const names = WebAssembly.Module.exports(mod).map(e=>e.name);
  const f = names.find(n => /bad/.test(n));
  let out; try { out = i.exports[f](0) } catch (e) { out = 'trap ' + e.message }
  const S = 1024, v = new DataView(i.exports.memory.buffer);
  const used = v.getUint32(S,true), len = v.getUint32(S+8,true);
  console.log({wrongField:b, f, out, used, overflow:v.getUint32(S+4,true), len, text:Buffer.from(i.exports.memory.buffer,S+12,Math.min(len,32)).toString()});
}
