import FirBlueprint.Targets.UnifiedFragmentValues

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering
open private FirBlueprint.Targets.CoreFragment.AllObjectFields.projection
  FirBlueprint.Targets.CoreFragment.clearFailure_eq from FirBlueprint.Targets.CoreFragmentUniversal
open private LocalFrame.rcOperand from FirBlueprint.Targets.UnifiedFragmentExecution

private theorem checkedAbi {ty k} (h : unifiedAbi? ty = some k) : checkedAbiKind ty = .ok k := by
  simp [checkedAbiKind, Fir.Wasm.abiKind, abiOfUnified h, Bind.bind, Except.bind, pure, Except.pure]

private theorem unary {symbolic fn labels id index op code}
    (slot : findFVar? (functionBindings fn) id = some index)
    (ad : instructions symbolic fn labels [.localGet id, .call (.runtime op)] = .ok code) :
    ∃ call, callIndex? symbolic (.runtime op) = some call ∧ code = [.localGet index, .call call] := by
  obtain ⟨args, call, arg, found, rfl⟩ := instructions_append_call_eq (argumentCode := [.localGet id]) ad
  have eq : args = [.localGet index] := by
    simpa [instructions, instruction_localGet slot, Bind.bind, Except.bind, pure, Except.pure] using arg.symm
  exact ⟨call, found, eq ▸ rfl⟩

theorem ValueRun.projection {ctx scope declared kind decl raw symbolic fn labels code wasm hosts w runtime st ls reserve
    env object value id index}
    (annotation : unifiedAbi? decl.type = some declared)
    (source : decl.value = .oproj index id) (admitted : checkLet ctx.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? ctx.program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok raw) (adapted : instructions symbolic fn labels raw = .ok code)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (calls : ConcreteRuntimeCallsAligned symbolic wasm hosts) (valid : hosts.env.Satisfies wasm.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime st w reserve) (frame : LocalFrame fn w env ls)
    (found : lookup env id = some object) (projected : getObjectField runtime object index = .ok value) :
    ValueRun wasm.wasmModule hosts code st ls w runtime kind value reserve := by
  have h : declared = .tobject := by simpa [source, checkLet] using admitted
  subst declared
  cases read : findLocalKind? scope id with
  | none => simp [supportedLetDeclKind?, abiValueKind?, abiOfUnified annotation, source, read] at selected
  | some k =>
    have ok : (k = .object ∨ k = .tobject) ∧ kind = .tobject := by
      cases k <;> simp_all [supportedLetDeclKind?, abiValueKind?, abiOfUnified annotation, beq_iff_eq,
        AbiKind.isObjectField]
    obtain ⟨obj, rfl⟩ := ok
    have rawKind : letValueKind decl = .ok AbiKind.tobject := by simpa only [letValueKind, source] using checkedAbi annotation
    have get := align read
    have eq : raw = [.localGet id, .call (.runtime (.objectProj index .tobject))] := by
      simpa [compileLetValue, rawKind, source, get, Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
    subst raw
    obtain ⟨slot, indexed, lane⟩ := layout get
    obtain ⟨word, loaded, repr⟩ := LocalFrame.rcOperand frame found indexed lane (by rcases obj with rfl | rfl <;> rfl)
    obtain ⟨idx, call, rfl⟩ := unary indexed adapted
    obtain ⟨imp, row, hi, contract, params, count⟩ := calls call
    obtain ⟨ref, rfl⟩ := FirBlueprint.Targets.CoreFragment.AllObjectFields.projection state.objects projected
    obtain ⟨result, invoked, post⟩ := FirBlueprint.Targets.CoreFragment.objectProjectionHostStep state.related repr projected
    rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq state.clear] at invoked
    exact ValueRun.host (.localGet loaded .nil) frame.empty row valid hi contract params count invoked
      (.refl _) state (physicalOfLane_related post)

private theorem scalarClass {ty k} (typed : unifiedAbi? ty = some k) (scalar : k.isScalar = true) :
    ∃ b : BoxedScalarKind, b.semanticType = ty ∧ b.abiKind = k ∧ hostFn? (.unbox k) = some (unboxFn b) ∧
      ∀ result, hostFn? (.box k result) = some (boxFn b result) := by
  unfold unifiedAbi? at typed
  split at typed <;> cases typed <;> try contradiction
  all_goals first | exact ⟨.uint8, rfl, rfl, rfl, fun _ => rfl⟩
                  | exact ⟨.uint32, rfl, rfl, rfl, fun _ => rfl⟩
                  | exact ⟨.uint64, rfl, rfl, rfl, fun _ => rfl⟩

theorem ValueRun.unbox {ctx scope declared kind decl raw symbolic fn labels code wasm hosts w runtime st ls reserve
    env object value id}
    (annotation : unifiedAbi? decl.type = some declared)
    (source : decl.value = .unbox id) (admitted : checkLet ctx.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? ctx.program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok raw) (adapted : instructions symbolic fn labels raw = .ok code)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (calls : ConcreteRuntimeCallsAligned symbolic wasm hosts) (valid : hosts.env.Satisfies wasm.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime st w reserve) (frame : LocalFrame fn w env ls)
    (found : lookup env id = some object) (unboxed : Fir.LeanIR.Impure.unbox runtime decl.type object = .ok value)
    (compatible : ∀ b : BoxedScalarKind, decl.type = b.semanticType → SourceUnboxKindCompatible runtime b object) :
    ValueRun wasm.wasmModule hosts code st ls w runtime kind value reserve := by
  have scalar : declared.isScalar = true := by simpa [source, checkLet] using admitted
  obtain ⟨b, ty, abi, host, _⟩ := scalarClass annotation scalar
  cases read : findLocalKind? scope id with
  | none => simp [supportedLetDeclKind?, abiValueKind?, abiOfUnified annotation, source, read] at selected
  | some k =>
    have chk := selected
    simp [supportedLetDeclKind?, abiValueKind?, abiOfUnified annotation, source, read] at chk
    obtain ⟨⟨obj, _⟩, rfl⟩ := chk
    have rawKind : letValueKind decl = .ok declared := by simpa only [letValueKind, source] using checkedAbi annotation
    have get := align read
    obtain rfl := Except.ok.inj (compiled.symm.trans (compileLetValue_unbox source rawKind get))
    obtain ⟨slot, indexed, lane⟩ := layout get
    obtain ⟨word, loaded, repr⟩ := LocalFrame.rcOperand frame found indexed lane obj
    obtain ⟨idx, call, rfl⟩ := unary indexed adapted
    obtain ⟨imp, row, hi, contract, params, count⟩ := calls call
    have sem := unboxed
    rw [← ty] at sem
    obtain ⟨s, part, readValue, _⟩ := FirTalos.Concrete.ConcreteRuntimeRel.unboxFacts_of_sourceCompatible state.related
      repr (compatible b ty.symm) sem
    obtain ⟨invoked, _, result⟩ := unboxStep_of_refines state.related part sem readValue
    rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq state.clear] at invoked
    rw [resolvedContract?, host] at contract
    exact ValueRun.host (.localGet loaded .nil) frame.empty row valid hi contract params count invoked
      (.refl _) state (abi ▸ result)

private theorem boxAtDeclared {s : BoxedScalar} {declared : AbiKind} {w word before middle v}
    (admitted : (unifiedAbi? s.kind.semanticType).isSome)
    (allowed : declared = .tobject ∨ upstreamBoxResultKind? s.kind.semanticType = some declared)
    (source : Fir.LeanIR.Impure.box before s.kind.semanticType s.semanticValue = .ok (middle, v))
    (repr : ValueRel w (boxResultKind s.kind.semanticType .tobject) (.word32 word) v) :
    PhysicalValueRel w (boxResultKind s.kind.semanticType declared) (physicalOfLane (.word32 word)) v := by
  rcases allowed with rfl | precise
  · exact physicalOfLane_related repr
  cases s <;> try contradiction
  case uint8 x =>
    change some AbiKind.tagged = some declared at precise
    cases precise
    exact physicalOfLane_related repr
  case uint32 x =>
    change some AbiKind.tobject = some declared at precise
    cases precise
    exact physicalOfLane_related repr
  case uint64 x =>
    change some AbiKind.object = some declared at precise
    cases precise
    have heap : ∃ loc, v = .object (.heap loc) := by
      change Except.ok ((alloc before (.boxed LCNF.ImpureType.uint64 (.scalar (.uint64 x)))).1, Value.object (.heap before.nextLocation)) = _ at source
      obtain ⟨_, eq⟩ := Prod.mk.inj (Except.ok.inj source)
      exact ⟨_, eq.symm⟩
    obtain ⟨_, rfl⟩ := heap
    exact (physicalOfLane_related repr).ofSemanticValueAtAbi .object

theorem ValueRun.box {ctx scope declared kind decl raw symbolic fn labels code wasm hosts w runtime st ls reserve
    env operand value id ty middle}
    (annotation : unifiedAbi? decl.type = some declared)
    (source : decl.value = .box ty id) (admitted : checkLet ctx.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? ctx.program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok raw) (adapted : instructions symbolic fn labels raw = .ok code)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (calls : ConcreteRuntimeCallsAligned symbolic wasm hosts) (valid : hosts.env.Satisfies wasm.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime st w (FirBlueprint.Targets.ScalarFragment.scalarBoxAllocationBytes value + reserve))
    (frame : LocalFrame fn w env ls) (found : lookup env id = some operand)
    (boxed : Fir.LeanIR.Impure.box runtime ty operand = .ok (middle, value)) :
    ValueRun wasm.wasmModule hosts code st ls w middle kind value reserve := by
  cases hk : unifiedAbi? ty with
  | none => simp [source, checkLet, hk] at admitted
  | some lane =>
    have scalar : lane.isScalar = true := by simpa [source, checkLet, hk] using admitted
    obtain ⟨b, bty, bk, _, host⟩ := scalarClass hk scalar
    cases read : findLocalKind? scope id <;> cases upstream : upstreamBoxResultKind? ty <;>
      simp [supportedLetDeclKind?, abiValueKind?, abiOfUnified annotation, source, read, upstream, abiOfUnified hk] at selected
    rename_i input precise
    obtain ⟨⟨⟨rfl, _⟩, h⟩, rfl⟩ := selected
    have allowed : declared = .tobject ∨ upstreamBoxResultKind? ty = some declared := by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (h.symm ▸ upstream)
    have get := align read
    have rawKind : letValueKind decl = .ok (boxResultKind ty declared) := by
      simp [letValueKind, source, checkedAbi annotation, Bind.bind, Except.bind, pure, Except.pure]
    obtain rfl := Except.ok.inj (compiled.symm.trans (compileLetValue_box source rawKind get (checkedAbi hk)))
    obtain ⟨slot, indexed, atSlot⟩ := layout get
    obtain ⟨physical, loaded, repr⟩ := frame.read found indexed atSlot
    rw [← bk] at repr
    obtain ⟨s, sk, rfl, rfl⟩ := repr.boxedScalar_of_kind
    have tyEq := (congrArg BoxedScalarKind.semanticType sk).trans bty
    have boxEq := tyEq.symm ▸ boxed
    obtain ⟨after, word, next, grows, invoked, post, result⟩ := state.boxScalar boxEq
    obtain ⟨idx, call, rfl⟩ := unary indexed adapted
    obtain ⟨imp, row, hi, contract, params, count⟩ := calls call
    rw [resolvedContract?, host] at contract
    have step : (boxFn b (boxResultKind ty declared)).invoke st [physicalOfLane s.lane] =
        .Return [physicalOfLane (.word32 word)] after := by
      rw [← sk]
      exact invoked
    have final := boxAtDeclared (w := next) (word := word) (by simp [tyEq, hk]) (tyEq.symm ▸ allowed) boxEq result
    exact ValueRun.host (.localGet loaded .nil) frame.empty row valid hi contract params count step grows post (tyEq ▸ final)

end FirBlueprint.Targets.UnifiedFragment
