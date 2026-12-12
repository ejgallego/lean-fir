import FirBlueprint.Targets.UnpaidBoundary

/-! A proof-only table replacing address errors. The three successful result laws still hold. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.TaggedCalls
open FirBlueprint.Targets.MixedArithmetic (startAt lanes prepareAt encoded)
open FirBlueprint.Targets.NatFragment.Body (AtCursor consumed)
open FirBlueprint.Targets.NatFragment.Provider (witness)
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.Unpaid

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}
  {rt : RuntimeState} {env : Env} {impl : ExternalImpl} {a b cursor : Nat}
  {w : RefinementWitness} {st : Wasm.Store Host} {l r : Word32}

def replaceError (original : ConcreteExternalImpl) (word : Word32) : ConcreteExternalImpl where
  call req state :=
    match original.call req state with
    | .error (.target (.addressSpaceExhausted _)) =>
      .ok (concreteIntegerExternalResponse state state.heap word)
    | other => other

theorem unchanged {original : ConcreteExternalImpl} (word : Word32)
    (ok : Laws original impl) : Laws (replaceError original word) impl := by
  refine ⟨?_,?_,?_⟩
  · intro before w rt req src z heap out rel matched called paid
    simp [replaceError,ok.1 rel matched called paid]
  · intro before w rt req src n heap out rel matched called paid
    simp [replaceError,ok.2.1 rel matched called paid]
  · intro before w rt req src scalar rel matched called
    simp [replaceError,ok.2.2 rel matched called]

theorem dispatch (test : Test) (c : ConcreteRuntimeState) (l r : Word32) :
    NumericBody.provider.call (actual test l r) c = (handler test).call (actual test l r) c := by
  cases test <;> rfl

theorem arbitrary (word : Word32)
    (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (use : st.host.externals = replaceError NumericBody.provider word)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (short : wordModulus < st.host.runtime.heap.heapCursor + price (answer test a b))
    (gas : Nat) (tail : List Wasm.Value) :
    Wasm.run (gas+1) target.wasmModule 1 st (params l r ++ tail) hosts.env =
      .Success (physicalOfLane (.word32 word) :: tail)
        (finish test st l r st.host.runtime.heap word) := by
  have err := (space test ha hb rel.heap.frontier valid).2 short
  rw [raw low ad res,use]
  simp only [replaceError,dispatch,provider test rel left right ha hb,err]
  rfl

theorem notRejects (word : Word32) (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (use : st.host.externals = replaceError NumericBody.provider word)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (short : wordModulus < st.host.runtime.heap.heapCursor + price (answer test a b)) :
    ¬ NumericFault.Rejects st.host.externals := by
  intro rejects
  have impossible := denied test rel rejects left right ha hb valid short
  have err := (space test ha hb rel.heap.frontier valid).2 short
  simp [use,replaceError,dispatch,provider test rel left right ha hb,err,Bind.bind,Except.bind] at impossible

theorem widen {n : Nat} (w : RefinementWitness) (hn : n ≤ maxImmediatePayload) :
    ValueRel w .tobject (.word32 (Word32.encodeImmediate n hn)) (input n) := by
  cases encoded w hn with
  | tagged h => exact .tobject (.tagged h)

theorem readWord {n : Nat} (test : Test) (hn : n ≤ maxImmediatePayload)
    (rel : LiveHeapRel st.host.runtime.heap w rt) :
    read? test st [physicalOfLane (.word32 (Word32.encodeImmediate n hn))] = some (Int.ofNat n) := by
  have limit : n < 2147483648 := by unfold maxImmediatePayload at hn; omega
  obtain ⟨nat,signed⟩ := operands32 rt (show n ≤ 4294967295 by omega)
  have a := decodeNaturalLane_refines rel (widen w hn) nat
  have b := Signed.read_refines rel (widen w hn) signed
  rw [Signed.signed,ite_eq_left limit] at b
  cases test <;> simp [read?,physicalOfLane,Word32.ofUInt32_ofNat_value,a,b,Except.toOption]

theorem wrong {n : Nat} (test : Test) (hn : n ≤ maxImmediatePayload)
    (rel : ConcreteRuntimeRel st.host.runtime w rt) (l r : Word32)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (short : wordModulus < st.host.runtime.heap.heapCursor + price (answer test a b)) :
    let word := Word32.encodeImmediate n hn
    let last := finish test st l r st.host.runtime.heap word
    let vs := [physicalOfLane (.word32 word)]
    read? test last vs = some ↑n ∧ last? test last = some ↑n ∧
    ↑n ≠ answer test a b ∧
    ¬RefinedReturnPost (final test a b rt) (output test a b rt) .tobject [] last vs := by
  let word := Word32.encodeImmediate n hn
  let last := finish test st l r st.host.runtime.heap word
  have read := readWord (st := last) (rt := rt) (w := w) test hn rel.heap
  have ne : (n : Int) ≠ answer test a b := by
    intro eq
    have old := valid.2
    have fit : 0 ≤ (n:Int) ∧ (n:Int) ≤ 2147483647 := by unfold maxImmediatePayload at hn; omega
    rw [← eq,price,ite_eq_left fit] at short
    omega
  refine ⟨read,?_,ne,fun post => ne (Option.some.inj (read.symm.trans (decoded post)))⟩
  have h : last.host.runtime.trace = st.host.runtime.trace.push
      ((actual test l r).event (.word32 word)) := rfl
  change last? test last = _
  rw [last?,h,Array.back?_push]
  exact read

variable {n : Nat}

def Difference (spec : Export test ctx sym fn target hosts)
    (cursor : Nat) (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload)
    (hn : n ≤ maxImmediatePayload) : Prop :=
  let word := Word32.encodeImmediate n hn
  let honest := startAt sym target.wasmModule NumericBody.provider cursor
  let other := startAt sym target.wasmModule (replaceError NumericBody.provider word) cursor
  let args := lanes ha hb
  let entry := fun st => LCNFEntryCondition spec NumericBody.source [] 0 {} (inputs a b)
    st (witness sym) args
  (∀ fuel obs, runProgram fuel validationExternals (program test) name #[input a,input b] {} =
    .done obs ↔ 6 ≤ fuel ∧ obs = expected test a b {}) ∧
  entry honest ∧ entry other ∧
  honest.host.runtime = other.host.runtime ∧
  NumericFault.Rejects honest.host.externals ∧ ¬ NumericFault.Rejects other.host.externals ∧
  (∀ gas, fault? (Wasm.run (gas+1) target.wasmModule 1 honest args hosts.env) =
    some (.addressSpaceExhausted (cursor + price (answer test a b)))) ∧
  ∃ vs last,
    (∀ gas, Wasm.run (gas+1) target.wasmModule 1 other args hosts.env = .Success vs last) ∧
    last.host.runtime.heap = other.host.runtime.heap ∧
    read? test last vs = some ↑n ∧ last? test last = some ↑n ∧
    ↑n ≠ answer test a b ∧
    ¬RefinedReturnPost (final test a b {}) (output test a b {}) .tobject [] last vs

theorem difference (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (row : Row test ctx sym fn target) (spec : Export test ctx sym fn target hosts)
    (same : spec.targetFunction = row.targetFunction) (root : spec.sourceResultKind = .tobject)
    (localEq : ctx.localKinds = bindings)
    (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload) (hn : n ≤ maxImmediatePayload)
    (valid : AtCursor cursor) (short : wordModulus < cursor + price (answer test a b)) :
    Difference spec cursor ha hb hn := by
  let word := Word32.encodeImmediate n hn
  let honest := startAt sym target.wasmModule NumericBody.provider cursor
  let other := startAt sym target.wasmModule (replaceError NumericBody.provider word) cursor
  have limit : maxImmediatePayload ≤ 4294967295 := by decide
  have a32 := ha.trans limit
  have b32 := hb.trans limit
  have source := (invocation low ad res row spec same root localEq a32 b32).2.1
  have laws : Laws NumericBody.provider NumericBody.source :=
    ⟨NumericBody.integer,NumericBody.natural,NumericBody.scalar⟩
  have frame := fun {table} (ok : Laws table NumericBody.source) =>
    prepareAt (impl := NumericBody.source) (table := table) row spec (signature test).2.1
      rfl (empty low) same valid ha hb ok
  have first := frame laws
  have second := frame (unchanged word laws)
  have rel : ConcreteRuntimeRel other.host.runtime (witness sym) {} :=
    second.2.cacheFrame.stateRelated.stateRelated.1
  have room : other.host.runtime.heap.AddressSpaceBudget 0 := second.2.cacheFrame.budget
  have left := widen (witness sym) ha
  have right := widen (witness sym) hb
  refine ⟨source,first,second,rfl,NumericFault.rejects,
    notRejects (test := test) word rel rfl left right a32 b32 room short,?_,?_⟩
  · intro gas
    have err := denied (st := honest) (w := witness sym) (rt := {}) test rel NumericFault.rejects
      left right a32 b32 room short
    exact (error_iff low ad res honest _ _ gas [] _).mpr err
  · have success := arbitrary word low ad res rel rfl left right a32 b32 room short
    exact ⟨_,_,fun gas => success gas [],rfl,wrong test hn rel _ _ room short⟩

theorem difference_iff (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (row : Row test ctx sym fn target) (spec : Export test ctx sym fn target hosts)
    (same : spec.targetFunction = row.targetFunction) (root : spec.sourceResultKind = .tobject)
    (localEq : ctx.localKinds = bindings)
    (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload) (hn : n ≤ maxImmediatePayload)
    (valid : AtCursor cursor) :
    Difference spec cursor ha hb hn ↔ wordModulus < cursor + price (answer test a b) := by
  refine ⟨?_,difference low ad res row spec same root localEq ha hb hn valid⟩
  intro diff
  obtain ⟨_,first,_,_,_,_,trap,_⟩ := diff
  let st := startAt sym target.wasmModule NumericBody.provider cursor
  have rel : ConcreteRuntimeRel st.host.runtime (witness sym) {} :=
    first.2.cacheFrame.stateRelated.stateRelated.1
  have validHeap : st.host.runtime.heap.AddressSpaceBudget 0 := first.2.cacheFrame.budget
  have limit : maxImmediatePayload ≤ 4294967295 := by decide
  have l := widen (witness sym) ha
  have r := widen (witness sym) hb
  have a32 := ha.trans limit
  have b32 := hb.trans limit
  by_contra h
  obtain ⟨heap,word,made,_⟩ := (space test a32 b32 rel.heap.frontier validHeap).1
    (Nat.le_of_not_gt h)
  have impossible := (error_iff low ad res st (Word32.encodeImmediate _ ha)
    (Word32.encodeImmediate _ hb) 0 [] _).mp (trap 0)
  rw [show st.host.externals = NumericBody.provider from rfl,dispatch,
    provider test rel l r a32 b32,made] at impossible
  contradiction

theorem attainable (test : Test) (valid : AtCursor cursor) :
    (∃ a b, a ≤ maxImmediatePayload ∧ b ≤ maxImmediatePayload ∧
        wordModulus < cursor + price (answer test a b)) ↔
      test ≠ .cast ∧ wordModulus < cursor + 40 := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have old := valid.2.2
    constructor
    · rintro rfl
      have small : 0 ≤ (a:Int) ∧ (a:Int) ≤ 2147483647 := by unfold maxImmediatePayload at ha; omega
      simp [answer,price,small] at h
      omega
    · unfold price at h
      split at h <;> omega
  · rintro ⟨ne,short⟩
    cases test with
    | cast => contradiction
    | plus | add => exact ⟨2147483647,1,by decide,by decide,short⟩
    | neg => exact ⟨1,0,by decide,by decide,short⟩
    | sub => exact ⟨0,1,by decide,by decide,short⟩

theorem separation (test : Test) :
    ∃ sym target hosts ctx fn,
      lowerSupported (program test) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      target.wasmModule.findExport name.toString = some 1 ∧
      ∃ spec : Export test ctx sym fn target hosts,
        ∀ a b n cursor, ∀ (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload)
          (hn : n ≤ maxImmediatePayload), AtCursor cursor →
          (Difference spec cursor ha hb hn ↔ wordModulus < cursor + price (answer test a b)) := by
  obtain ⟨sym,target,hosts,ctx,fn,low,valid,ad,res,row,spec,same,root,eq⟩ := compiled test
  refine ⟨_,_,_,_,_,low,valid,ad,res,?_,spec,
    fun _ _ _ _ => difference_iff low ad res row spec same root eq⟩
  rw [layout low ad]
  simp [physical,Wasm.Module.findExport]

end FirBlueprint.Targets.Unpaid
