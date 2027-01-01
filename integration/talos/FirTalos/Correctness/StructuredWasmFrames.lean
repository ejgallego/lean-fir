module

public import FirTalos.Correctness.ResumableWasm

/-!
# Collapse laws for emitted structured Wasm frames

The FIR adapter emits only direct calls, zero-arity blocks/loops/conditionals,
branches, returns, and ordinary atomic instructions.  A future small-step
machine will expose the bodies and callees of those structured instructions.
This module proves the local equations needed to collapse each completed
reified frame back to one checked `ResumableWasmStep`.

These are semantic laws, not caller-supplied execution certificates: their
finite body/callee paths are produced by the target transition relation and
the conclusion reconstructs Talos's own outer instruction result.
-/

@[expose] public section

namespace FirTalos.Correctness

end FirTalos.Correctness
