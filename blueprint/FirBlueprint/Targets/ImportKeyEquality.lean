import FirTalos.ConcreteRuntimeAlignment

/-! Lawful `BEq` instances for `Fir.Wasm.ImportKey`, isolated from
`NatFragmentAcceptance` and from resident linking. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.ImportKeyEquality

open Fir.Wasm

deriving instance ReflBEq, LawfulBEq for ImportKey

end FirBlueprint.Targets.ImportKeyEquality
