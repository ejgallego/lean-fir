import FirBlueprint.Targets.RootedPaidExport
import FirBlueprint.Targets.NatAddAdmission
import FirBlueprint.Targets.SignedSite

/-! The exact-row restriction is necessary for the production
admission union. The response-based proof above only needs the
directional relation furnished by ExternalCallShape. -/

open private validationExternals from Fir.Validation.LCNF

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {s t : MachineState} {physical : StructuredWasmState Host} {reserve : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}
  {shape : PureExternalResultShape}


theorem rows {cost : Nat} {other : RuntimeState} {value : Value}
    (site : ExternalCallShape ctx impl rt env decl after val)
    (supported : PureExternalSupported ctx impl rt env decl tail other value cost) :
    site.parameterKinds = site.argumentKinds := by
  obtain ⟨alt⟩ := supported.callShapeExists
  obtain ⟨named, args⟩ := LCNF.LetValue.fap.inj (alt.valueEq.symm.trans site.valueEq)
  have read := alt.declarationFound
  rw [named] at read
  have same := Option.some.inj (read.symm.trans site.declarationFound)
  have sig := alt.signature
  rw [same] at sig
  have params := Except.ok.inj (site.parameterSignature.symm.trans sig)
  have compile := alt.argumentsCompiled
  rw [args] at compile
  have actual := Except.ok.inj (compile.symm.trans site.argumentsCompiled)
  exact (congrArg Signature.params params).trans (congrArg Prod.snd actual)

theorem natAdd_iff (site : ExternalCallShape ctx validationExternals rt env decl after val)
    (name : site.name = ``Nat.add) (kind : site.resultKind = .tobject) (tail : LCNF.Code .impure) :
    (∃ cost, PureExternalSupported ctx validationExternals rt env decl tail after val cost) ↔
      site.parameterKinds = site.argumentKinds := by
  constructor
  · rintro ⟨_, proof⟩
    exact rows site proof
  · intro equal
    obtain ⟨_, _, _, admitted⟩ :=
      validation_natAdd_admission_of_call (continuation := tail) site name kind equal
    exact ⟨_, Or.inr (Or.inl admitted)⟩

theorem signed_iff {operation : Signed.Op}
    (site : ExternalCallShape ctx validationExternals rt env decl after val)
    (name : site.name = operation.name) (kind : site.resultKind = .tobject) (tail : LCNF.Code .impure) :
    (∃ cost, PureExternalSupported ctx validationExternals rt env decl tail after val cost) ↔
      site.parameterKinds = site.argumentKinds ∧
        ∃ i, site.response = semanticIntegerExternalResponse rt i := by
  by_cases same : site.parameterKinds = site.argumentKinds
  · obtain ⟨z, _, eq, iffBig, _⟩ := Signed.admission site name kind same tail
    rw [iffBig, eq, Signed.matches_iff, and_iff_right same]
  · exact iff_of_false (by rintro ⟨_, ok⟩; exact same (rows site ok)) (fun h => same h.1)

end FirBlueprint.Targets.Rooted
