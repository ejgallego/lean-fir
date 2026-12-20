import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.InputEntry
import FirBlueprint.Targets.InputFresh
import FirBlueprint.Targets.InputInstall
import FirBlueprint.Targets.InputStatic

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

variable {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
  {args : Array Value} {inputs : List Wasm.Value} {kinds : Array AbiKind}

/-- Construct the physical operand prefix for a fresh invocation using
only the declaration, its program and the semantic arguments. No preloaded
object handles, promotion metadata or compilation evidence are inputs. -/
def freshInputs? (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.Decl .impure)
    (values : Array Value) : Option (List Wasm.Value) := do
  let ks ← declarationParameterKinds? program decl
  encodeStack? (encodeInput? {}) ks.toList values.toList

/-- At initialization even the dispatch and descriptor tables have no
effect on operand encoding. Every related input stack is the computed one. -/
theorem freshInputs?_iff (dispatch : ClosureDispatchTable) (desc : ClosureDescriptorTable)
    (known : declarationParameterKinds? p d = some kinds) :
    freshInputs? p d args = some inputs ↔
      ConstructorArgumentsRelated (initialWitness dispatch desc) kinds.toList
        inputs.reverse args.toList := by
  let w := initialWitness dispatch desc
  have same : encodeInput? {} = encodeInput? w := by
    funext k v
    unfold encodeInput?
    split <;> rfl
  simp only [freshInputs?, known, same]
  constructor
  · intro eq
    exact (encodeStack?_sound (fun _ _ _ => encodeInput?_sound) eq).1
  intro rel
  obtain ⟨selected, eq⟩ := inputs_exist_iff.mpr ⟨inputs, rel⟩
  have also := (encodeStack?_sound (fun _ _ _ => encodeInput?_sound) eq).1
  have unique := constructorArgumentsRelated_initialWitness_unique also rel
  have stackEq : selected = inputs := by
    simpa using congrArg List.reverse unique
  exact eq.trans (congrArg some stackEq)

/-- A pure source-side criterion for acceptance of a fresh argument list.
The pointwise ABI judgment enforces arity, while the second condition
excludes addresses and promotions absent from the initial store. -/
theorem freshInputs?_domain (known : declarationParameterKinds? p d = some kinds) :
    (∃ inputs, freshInputs? p d args = some inputs) ↔
      SemanticValuesAtAbi kinds.toList args.toList ∧ ∀ v ∈ args.toList, FreshEncodable v := by
  rw [← constructorArgumentsRelated_initialWitness_exists_iff #[] #[]]
  constructor
  · rintro ⟨inputs, chosen⟩
    exact ⟨_, (freshInputs?_iff #[] #[] known).mp chosen⟩
  · rintro ⟨words, rel⟩
    exact ⟨words.reverse, (freshInputs?_iff #[] #[] known).mpr (by simpa using rel)⟩

/-- The selected positive code entry can be prepared from fresh source
inputs precisely at the computed stack, with the three primitive laws
and enough room for the requested reserve. No body evaluation is needed
for either direction. -/
theorem checked_fresh_iff
    {compiled : UnifiedCompilation} {name : Name} {body : LCNF.Code .impure}
    (flow : closureFlowSafeProgram p = true)
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d) (code : d.value = .code body)
    (positive : 0 < d.params.size) (result : effectiveDeclarationResultKind? d ≠ none) :
    let sym := compiled.symbolic
    let m := compiled.target.wasmModule
    ∃ ctx fn, ∃ spec : ConcreteSupportedExport p ctx body sym fn compiled.target
        compiled.hosts name.toString,
      spec.sourceDeclaration = d ∧ d.name = name ∧
      effectiveDeclarationResultKind? d = some spec.sourceResultKind ∧
      ctx.cachedDeclarations = cachedDeclarationNames p ∧
      ∀ (args : Array Value) (inputs : List Wasm.Value) (provider : ConcreteExternalImpl)
        (impl : ExternalImpl) (reserve : Nat),
      (∃ env, bindParams d.params args = .ok env ∧
        coreStep (initialState p name args) = .next (sourceCodeState ctx {} env body) ∧
        LCNFEntryCondition spec impl [] reserve {} env (initialStore sym m provider)
          (initialWitness sym.closureDispatch sym.closureDescriptors) inputs) ↔
      freshInputs? p d args = some inputs ∧ heapBase + reserve ≤ wordModulus ∧
        provider.IntegerResultRefines impl ∧
        ConcreteExternalImpl.NaturalResultRefines provider impl ∧
        ConcreteExternalImpl.ScalarResultRefines provider impl := by
  obtain ⟨declared, classified⟩ := (effectiveResult_ne_none_iff_abiKind?_some d).mp result
  obtain ⟨ks, known, _⟩ := declarationParameterKinds_of_checked checked found
  obtain ⟨ctx, fn, row, spec, decl, same, kind, _, _, eq⟩ :=
    named_generated_export flow checked found code classified
  refine ⟨ctx, fn, spec, decl, eq, ?_, row.contextCaches, ?_⟩
  · rw [kind]
    exact row.sourceResultSelected
  intro vs words provider impl reserve
  have encoder := freshInputs?_iff (args := vs) (inputs := words)
    compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors known
  constructor
  · rintro ⟨env, bound, _, entry⟩
    obtain ⟨repr, _, _, _, budget, _, _, int, nat, scalar⟩ :=
      (entry_iff row spec same known bound).mp entry
    exact ⟨encoder.mpr repr, budget.endWithinAddressSpace, int, nat, scalar⟩
  · rintro ⟨chosen, fit, int, nat, scalar⟩
    have repr := encoder.mp chosen
    obtain ⟨env, bound, _⟩ := entryEnv row known repr
    refine ⟨env, bound, ?_, fresh_entry row spec same known bound repr fit int nat scalar⟩
    exact enter_export spec (by rw [decl, eq]) (by rw [decl]; exact positive)
      (by rw [decl]; exact bound) {}

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
