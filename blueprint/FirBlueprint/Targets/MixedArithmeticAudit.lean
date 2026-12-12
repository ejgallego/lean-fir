import FirBlueprint.Targets.MixedArithmeticPressure

/-! Use the generated local frame with an empty live heap at an arbitrary valid frontier. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

variable {ctx : Fir.Wasm.Context} {a b : Nat} {rt : RuntimeState}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts}

open NumericFault NatFragment.Body UnifiedFragment
open NatFragment.Provider (witness)

variable {cursor : Nat}

noncomputable def startAt (sym : Fir.Wasm.Module) (m : Wasm.Module) (handler : ConcreteExternalImpl) (cursor : Nat) :=
  replaceHeap (initialStore sym m handler) (consumed cursor)

def lanes (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload) :=
  params (Word32.encodeImmediate a ha) (Word32.encodeImmediate b hb)

theorem encoded (w : RefinementWitness) (ha : a ≤ maxImmediatePayload) :
    ValueRel w .tagged (.word32 (Word32.encodeImmediate a ha)) (input a) := by
  have payload := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt ha
    (by decide : maxImmediatePayload < UInt64.size))
  have small : (UInt64.ofNat a).toNat ≤ maxImmediatePayload := by simpa [payload] using ha
  simpa only [input,payload] using
    (ValueRel.tagged (TaggedReferenceRel.immediate (witness := w) (UInt64.ofNat a) small))

theorem prepareAt {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {label : String} {impl : ExternalImpl}
    (row : ConcreteGeneratedInternalDeclaration p d ctx code sym fn target)
    (spec : ConcreteSupportedExport p ctx code sym fn target hosts label)
    (kinds : declarationParameterKinds? p d = some #[.tagged,.tagged])
    (bound : bindParams d.params #[input a,input b] = .ok (inputs a b))
    (noCache : sym.initializers = #[] ∧ LazyCacheValidationFacts sym)
    (same : spec.targetFunction = row.targetFunction) (valid : AtCursor cursor)
    (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload)
    {table : ConcreteExternalImpl}
    (laws : table.IntegerResultRefines impl ∧
      FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines table impl ∧
      FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines table impl) :
    LCNFEntryCondition spec impl [] 0 {} (inputs a b)
      (startAt sym target.wasmModule table cursor) (witness sym) (lanes ha hb) := by
  let st := startAt sym target.wasmModule table cursor
  have repr : ConstructorArgumentsRelated (witness sym) [.tagged,.tagged]
      (lanes ha hb).reverse [input a,input b] :=
    .cons (.word32 (encoded _ ha)) (.cons (.word32 (encoded _ hb)) .nil)
  obtain ⟨entry,count⟩ := generatedEntryFrame row kinds bound repr
  obtain ⟨empty,space⟩ := emptyAt sym valid
  have state : StateRelated fn {} (inputs a b) st
      (row.targetFunction.toLocals (lanes ha hb).reverse) (witness sym) :=
    ⟨ConcreteRuntimeRel.initial empty rfl rfl rfl (cacheDeclarations sym),rfl,entry.related⟩
  have cache : LazyCacheGlobalsRel (witness sym) sym {} st := by
    refine LazyCacheGlobalsRel.empty noCache.2 rfl (ConcreteGlobals.staticLayout_declare _) ?_ ?_ <;>
      simp [noCache.1]
  unfold LCNFEntryCondition
  rw [same]
  refine ⟨count.symm, ⟨⟨⟨⟨state.withEmptyReuseCapacity, ?_, ?_, space⟩, laws⟩,rfl⟩,
    cache,rfl,rfl⟩, ClosureAllocationsAbiAligned.initial ctx.program _ _⟩
  · intro _ _ _ _ h
    cases h
  · obtain ⟨params, locals, _⟩ := function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, params] at count
    simp [ConcreteLocalFrameAligned, Wasm.Function.toLocals, locals, count]

end FirBlueprint.Targets.MixedArithmetic

/-! Read the failing binder from the length of the actual import trace. No source arguments enter the reader. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

variable {ctx : Fir.Wasm.Context} {a b : Nat} {rt : RuntimeState}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts}

open NumericFault NatFragment.Body UnifiedFragment
open NatFragment.Provider (witness)

variable {cursor : Nat}

inductive Report where
  | returned (answer : Int) (trace : List Int) (cursor : Nat)
  | trapped (stop : Stop)
  deriving BEq

def audit? (m : Wasm.Module) (hosts : ResolvedHosts) (st : Wasm.Store Host)
    (args : List Wasm.Value) (gas : Nat) : Option Report := do
  let index ← m.findExport name.toString
  match Wasm.run gas m index st args hosts.env with
  | .Success vs last =>
    return .returned (← read? .add last vs) (← inspect? last.host.runtime)
      last.host.runtime.heap.heapCursor
  | .Trap last _ =>
    let some (.runtime (.target (.memory (.addressSpaceExhausted endAt)))) :=
      last.host.failure? | none
    let completed := last.host.runtime.trace.size
    let cursor := last.host.runtime.heap.heapCursor
    return .trapped ⟨← site? completed,cursor,endAt-cursor,completed,.addressSpaceExhausted endAt⟩
  | _ => none

def expected (z cursor : Nat) : Report :=
  match pressure z cursor with
  | none => .returned (-↑z) (history ↑z) (cursor + cost z)
  | some stop => .trapped stop

theorem site {z : Nat} {s : Stop} (h : pressure z cursor = some s) :
    site? s.completed = some s.binder ∧ s.error = .addressSpaceExhausted (s.cursor + s.bytes) := by
  unfold pressure at h
  split at h
  · contradiction
  · dsimp only at h
    obtain ⟨i,found,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨found,rfl⟩

theorem audit (spec : Compiled ctx fn target hosts)
    (root : spec.sourceResultKind = .tobject)
    (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload) (valid : AtCursor cursor)
    (runs : Boundary spec {} (inputs a b) (startAt symbolic target.wasmModule NumericBody.provider cursor)
      (lanes ha hb) (prediction a b)) (gas : Nat) :
    audit? target.wasmModule hosts (startAt symbolic target.wasmModule NumericBody.provider cursor)
      (lanes ha hb) gas = if gas = 0 then none else some (expected (a+b) cursor) := by
  have a32 := Nat.le_trans ha (show maxImmediatePayload ≤ 4294967295 by decide)
  have b32 := Nat.le_trans hb (show maxImmediatePayload ≤ 4294967295 by decide)
  simp only [Boundary] at runs
  obtain ⟨zero,exactly,space,post,trap⟩ := runs
  simp only [audit?,spec.exported,Option.bind_eq_bind,Option.bind_some]
  cases gas with
  | zero => rw [zero]; rfl
  | succ k =>
    have scanned := scan a32 b32 valid.2.2
    have cur : (startAt symbolic target.wasmModule NumericBody.provider cursor).host.runtime.heap.heapCursor =
        cursor := rfl
    simp only [cur,scanned,root] at space trap post
    rw [expected]
    cases h : pressure (a+b) cursor with
    | none =>
      obtain ⟨vs,last,success⟩ := (exactly (k+1)).mpr ⟨by omega,space.mp h⟩
      obtain ⟨refines,moved⟩ := post _ _ _ success
      have answer := decoded refines
      obtain ⟨_,_,rel,_⟩ := refines
      change last.host.runtime.heap.heapCursor = cursor + cost (a+b) at moved
      simp [success,answer,inspect a32 b32 rel,moved]
    | some stop =>
      obtain ⟨_,before,msg,atEnd,count,denied⟩ := trap stop h
      obtain ⟨found,err⟩ := site h
      rw [denied k,err]
      simp [failed,ConcreteError.toTrap,atEnd,count,found]
      rw [← err]


theorem allCursors :
    ∃ target hosts ctx fn,
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      target.wasmModule = physical ∧
      ∃ spec : Compiled ctx fn target hosts,
      ∀ a b cursor, ∀ (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload),
        AtCursor cursor →
        let seed := startAt symbolic target.wasmModule NumericBody.provider cursor
        let args := lanes ha hb
        LCNFEntryCondition spec NumericBody.source [] 0 {} (inputs a b) seed (witness symbolic) args ∧
        (∀ k, (∃ vs last, Wasm.run k target.wasmModule spec.targetFunctionIndex seed args hosts.env =
          .Success vs last) ↔ 0 < k ∧ cursor + cost (a+b) ≤ wordModulus) ∧
        ∀ gas, audit? target.wasmModule hosts seed args gas =
          if gas = 0 then none else some (expected (a+b) cursor) := by
  obtain ⟨target,hosts,ctx,fn,ad,res,layout,row,spec,same,root,_⟩ := compiled
  refine ⟨_,_,_,_,ad,res,layout,spec,?_⟩
  intro a b cursor ha hb valid
  have noCache : symbolic.initializers = #[] ∧ LazyCacheValidationFacts symbolic := by
    refine ⟨rfl,rfl,?_⟩
    intro _ h; contradiction
  have entry := prepareAt (impl := NumericBody.source) (table := NumericBody.provider)
    row spec static.2.1 rfl noCache same valid ha hb
    ⟨NumericBody.integer,NumericBody.natural,NumericBody.scalar⟩
  have limit : maxImmediatePayload ≤ 4294967295 := by decide
  have runs := boundary plan spec row.contextCaches root entry rejects
    (calculated (ha.trans limit) (hb.trans limit))
  exact ⟨entry,runs.2.1,audit spec root ha hb valid runs⟩

/-! Change one input by one at fixed free space. The newly charged
positive results move the failure to the fourth import. -/

theorem edge :
    AtCursor (wordModulus-120) ∧
    expected 2147483647 (wordModulus-120) =
      .returned (-2147483647) (history 2147483647) wordModulus ∧
    expected 2147483648 (wordModulus-120) =
      .trapped ⟨twice,wordModulus,40,3,.addressSpaceExhausted (wordModulus+40)⟩ := by
  exact ⟨by unfold AtCursor; decide,rfl,rfl⟩

end FirBlueprint.Targets.MixedArithmetic
