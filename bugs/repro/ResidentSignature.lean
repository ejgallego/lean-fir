import Fir.Compiler.ContractProbes

/-!
A reachable unary external can use the name of a binary resident helper. The
linker refuses it. The support predicate admitted it when it compared names
only, as `byName` does here. `ContractProbes` proves that the typed predicate
excludes it.
-/

namespace Fir.Compiler.ResidentSignatureProbe
open Lean Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Wasm

def byName (name : Name) : Bool :=
  Emit.ResidentLinker.closedApplicationExternalDeclarations.contains name &&
    !Emit.ExternalRuntime.mathDeclarations.contains name

def probe (name : Name) : String :=
  let p := unaryCall name
  let typed := p.decls.all fun d =>
    match d.value with | .extern _ => residentExtern d | .code _ => true
  let status := match compileBinary p #[`zero] with
    | .ok bytes => s!"{bytes.size} bytes"
    | .error e => e
  s!"{name}: byName={byName name}, typed={typed}, " ++
    s!"lowered={(lowerWithTailCalls p).isOk}, {status}"

#eval [`Nat.add, `String.decEq, `Int.neg].map probe
#print axioms unary_natAdd_excluded
#print axioms unary_stringDecEq_excluded
#print axioms unary_hosted

end Fir.Compiler.ResidentSignatureProbe
