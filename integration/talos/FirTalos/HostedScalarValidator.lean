import FirTalos.Adapter

namespace FirTalos.HostedSteps

/-- Physical Wasm bodies for a chain of numeric constant assignments ending
in a direct return of an in-scope scalar parameter or local. -/
inductive PhysicalScalar (locals : List Wasm.ValueType) (results : List Wasm.ValueType) :
    Wasm.Program → Prop where
  | done (i : Nat) (k : Fir.Wasm.AbiKind)
      (found : locals[i]? = some (FirTalos.abiKind k))
      (res : results = [FirTalos.abiKind k]) :
      PhysicalScalar locals results [.localGet i, .ret]
  | set32 (n : UInt32) (i : Nat) {rest : Wasm.Program}
      (found : locals[i]? = some .i32)
      (tail : PhysicalScalar locals results rest) :
      PhysicalScalar locals results (.const n :: .localSet i :: rest)
  | set64 (n : UInt64) (i : Nat) {rest : Wasm.Program}
      (found : locals[i]? = some .i64)
      (tail : PhysicalScalar locals results rest) :
      PhysicalScalar locals results (.constI64 n :: .localSet i :: rest)

end FirTalos.HostedSteps
