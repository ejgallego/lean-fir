// Memory taken by one call of a linked Nat helper, measured at the heap frontier.
// Usage: node bugs/repro/nat-division-memory.mjs <resident-nat-arithmetic.wasm> <div|mod|mul> '[["2^4000","1"]]'
import fs from "node:fs/promises";
const A=new URL("../../integration/talos/artifact/",import.meta.url).href;
const { concreteArtifactExternalRegistry } = await import(A+"concrete-artifact-external-registry.mjs");
const { ConcreteHost } = await import(A+"concrete-host.mjs");
const { instantiateModuleArtifact } = await import(A+"module-client.mjs");
const P=process.argv[2], op=process.argv[3], cases=JSON.parse(process.argv[4]);
const bytes=await fs.readFile(P), manifest=JSON.parse(await fs.readFile(P+".json","utf8"));
for (const [a,b] of cases) {
  const host=new ConcreteHost(manifest.imports,undefined,concreteArtifactExternalRegistry,manifest.closureDispatch,manifest.closureDescriptors);
  const { instance }=await instantiateModuleArtifact({bytes,manifest,host});
  const big=s=>{const m=/^2\^(\d+)$/.exec(s);return m?1n<<BigInt(m[1]):BigInt(s)};
  const input=v=>{host.synchronizeResidentFrontierBeforeImport();const r=host.allocateNatural(v)|0;host.synchronizeResidentFrontierBeforeImport();return r};
  const x=big(a),y=big(b),l=input(x),r=input(y),f=()=>instance.exports.fir_heap_frontier()>>>0,before=f(),t=Date.now();
  let res;try{res=instance.exports["fir_ext_Nat_"+op](l,r)>>>0}catch(e){console.log(op,a,b,"TRAP",e.message,"grown",f()-before);continue}
  const grown=f()-before;host.synchronizeResidentFrontierBeforeImport();
  const v=host.classify(res)==="immediate"?host.decodeImmediate(res):host.readNatural(res,host.readHeader(res));
  const want=op==="div"?(y?x/y:0n):op==="mod"?(y?x%y:x):x*y;
  const limbs=want<=0x7fffffffn?0:Math.ceil(want.toString(16).length/16);
  console.log(op,a,b,"correct",BigInt(v)===want,"new bytes",grown,"result bytes",limbs?32+8*limbs:0,"operand itself",res===(l>>>0)||res===(r>>>0),(Date.now()-t)+"ms");
}
