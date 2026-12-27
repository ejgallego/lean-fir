import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointStringPosRaw
import FirTalos.Binary.LinkerNatAddSubAlloc

/-!
# Allocating Joint-Table Entries for `Nat.{log2, land, lor, shiftRight}` over `tableHostIn`

Constructs complete, unconditional `HelperEntry tablePrimitives tableHostIn` entries
(with ZERO argument conditions in `covers`), covering both observing and bounded execution
modes (`JointTable.Mode`) across immediate fast paths, released-block reuse, frontier bump
allocation, and marked OOM:

1. **`log2Entry : HelperEntry tablePrimitives tableHostIn`** (`Nat.log2`, out-of-line,
   `.natShiftAvailable`, `ResidentNatShift.log2Function`):
   - `n.log2 ≤ maxImmediatePayload`: immediate path via `terminatesWith_log2_immediate`.
   - `maxImmediatePayload < n.log2`: always 1 limb (`< 64 * 536870908 < 2^64`), 40-byte
     allocation via `ResidentNumeric.makeNaturalFunction` or marked OOM.
2. **`lorEntry : HelperEntry tablePrimitives tableHostIn`** (`Nat.lor`, out-of-line,
   `.natArithmeticAvailable`, `ResidentNatArithmetic.lorFunction`):
   - `x ||| y ≤ maxImmediatePayload`: immediate path via `terminatesWith_lor_immediate`.
   - `maxImmediatePayload < x ||| y`: 1-limb (`makeNatural`) or multi-limb (`bigAllocate` +
     `lorWriteLoop`, always `max cx cy < 536870908`) with reuse/bump/OOM.
3. **`landEntry : HelperEntry tablePrimitives tableHostIn`** (`Nat.land`, inline-cold,
   `.natArithmeticAvailable`, `landCallSiteRewrite` + `ResidentNatArithmetic.landFunction`):
   - Inline fast path for two immediates: `(wL &&& wR)` in zero calls.
   - Cold fallback `landFunction`: immediate path via `terminatesWith_land_immediate`,
     or allocating 1-limb / multi-limb (`landScanLoop` + `landWriteLoop`, `1 ≤ last ≤ min cx cy < 536870908`).
4. **`shiftRightEntry : HelperEntry tablePrimitives tableHostIn`** (`Nat.shiftRight`,
   inline-cold, `.natShiftAvailable`, `shiftRightCallSiteRewrite` + `ResidentNatShift.function`):
   - Inline fast path for two immediates: `count < 32` shift-box or `count ≥ 32` immediate `0`.
   - Cold fallback `ResidentNatShift.function`: immediate path via
     `terminatesWith_shiftRight_immediate`, or allocating 1-limb / multi-limb
     (`resultCount ≤ cx < 536870908`, `shiftWriteLoop`).
5. **`entry : HelperEntry tablePrimitives tableHostIn`**:
   Combined table entry unioning all four (`log2Entry`, `landEntry`, `lorEntry`, `shiftRightEntry`).

Note on `Nat.shiftLeft`: As documented in `JointReleased.lean`, `ResidentNatArithmetic.shiftLeftFunction`
computes `factor := pow(2, right)` and `result := mul(left, factor)` before releasing `factor`,
allocating intermediate heap blocks and leaving freed blocks on the Wasm free list that do not
match `tableHostIn`'s single-result allocation model. `Nat.shiftLeft` therefore stays outside
`tableHostIn`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatBitwise

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  prune_shape place)

open private applyStep applySteps applyStepsPlanned applyPersistentPlan isTailCallStep
  requiresMaterializedBodies helperTailCalls sourceTailCalls callSiteRewritesForStep
  callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open private landCallSiteRewrite inlineLeftLocal inlineRightLocal
  retypeTaggedWord binaryImmediateTest binaryFallback binaryPrefix
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private shiftRightCallSiteRewrite inlineValueLocal inlineCountParamLocal
  inlineCountLocal boxImmediateRaw
  from Fir.Wasm.Emit.ResidentNatShift
open private array_to_two allLent_of_all_borrow CodeSlots CodeSlots.refl CodeSlots.trans
  CodeSlots.append CodeSlots.of_track CodeSlots.of_map CodeSlots.of_callSite_rewrite
  from FirTalos.Binary.NatDecisionContract
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private natShift_internalizeAvailable_extract from FirTalos.Binary.LinkerNatArith

private abbrev landInlineResultLocal : FVarId := ⟨`_fir_inline_Nat_binary_result⟩
private abbrev shiftRightInlineResultLocal : FVarId := ⟨`inlineNatShiftRightResult⟩

/-! ## Section 1: Host Side (`Served`), `TypedCall` Unpacking, and Shared Step Helpers -/

section HostSide

private theorem array_to_one {α : Type} {a : Array α} (h : a.size = 1) :
    ∃ x, a = #[x] := by
  rcases a with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x l1 =>
    cases l1 with
    | nil => exact ⟨x, rfl⟩
    | cons _ _ => simp at h

/-- The declaration takes one lent object and returns an object. -/
def OneObject (m : Spec.Module) (n : Name) : Prop :=
  ∃ d attr, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧ ImpureType.ofExpr? d.type = some .tobject

/-- The table answers a typed request of a unary primitive, whatever the result is. -/
theorem one_total {α β : Type} [Leaf α] [Leaf β] {S : Spec.ArgType} (first : Reads S α)
    {f : α → β} {m : Spec.Module} {entry : Name} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat)
    (p : ProgramFacts m entry) (decl : OneObject m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (row : leafTable q.name = some (fn1 f)) (none_ : isArrayRead q.name = false)
    (types : Spec.argTypes .bits32 q.name = some [S]) (owned : Spec.resultModeFor q.name = .owned)
    (object : ∀ x : β, (build h (Leaf.give x)).2.matchesType .tobject = true) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨_, d, found, ext, params, result, pub, mode, env, bound⟩ := wf
  obtain ⟨d', _, found', _, _, tys, borrow, ret⟩ := decl
  cases found.symm.trans found'
  have io : q.publicIO = false := pub.symm.trans (p.priv _ d found _ ext)
  have owned' : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start p.accepted).1).mode found).trans owned)
  have res : q.result = .tobject := Option.some.inj (result.symm.trans ret)
  have lent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow borrow
  have count : q.args.size = 1 := by
    have := congrArg List.length tys
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using this
  obtain ⟨v₀, args⟩ := array_to_one count
  simp only [Spec.Request.typed, io, types, args, Bool.false_or, Bool.and_eq_true] at typed
  have hAd : S.admits h v₀ = true := by simpa using typed.1
  obtain ⟨c₀, x, e₀, r₀⟩ := first hAd fun l at_ => live l (.root (by simp [args]) at_)
  have got : contents h q.args = some [c₀] := by simp [contents, args, e₀]
  refine ⟨(build h (Leaf.give (f x))).2, (build h (Leaf.give (f x))).1, ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, none_, Bool.false_eq_true, ↓reduceIte]
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
  have run : fn1 f [c₀] = some (Leaf.give (f x)) := by simp [fn1, fn1?, r₀]
  simp [leafMeaning, lent, owned', got, row, run, res, object, Leaf.allowed,
    show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]

/-- Source declaration signature for `Nat.log2`. -/
def Log2.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.log2 ∧ OneObject m n

/-- Source declaration signature for `Nat.land`. -/
def Land.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.land ∧ TwoObjects m n

/-- Source declaration signature for `Nat.lor`. -/
def Lor.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.lor ∧ TwoObjects m n

/-- Source declaration signature for `Nat.shiftRight`. -/
def ShiftRight.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.shiftRight ∧ TwoObjects m n

theorem Log2.served : Served tablePrimitives tableHostIn Log2.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    one_total reads_nat (f := Nat.log2) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

theorem Land.served : Served tablePrimitives tableHostIn Land.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.land) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

theorem Lor.served : Served tablePrimitives tableHostIn Lor.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.lor) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

theorem ShiftRight.served : Served tablePrimitives tableHostIn ShiftRight.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.shiftRight) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

private theorem nat_value_dec_of_admits {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {c : Content} {n : Nat}
    (hContent : content h v = some c)
    (hRead : Leaf.read (α := Nat) c = some n) :
    (∃ hb, v = .object (.tagged n hb)) ∨
    (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .natural n) := by
  cases v with
  | erased => simp [content] at hContent; subst hContent; simp [Leaf.read] at hRead
  | scalar _ => simp [content] at hContent; subst hContent; simp [Leaf.read] at hRead
  | object ref =>
    cases ref with
    | tagged m hb =>
      simp [content] at hContent; subst hContent
      simp [Leaf.read] at hRead; subst hRead
      exact .inl ⟨hb, rfl⟩
    | heap l =>
      unfold content at hContent
      dsimp only at hContent
      cases hAt : h[l]? with
      | none => simp [hAt] at hContent
      | some cell =>
        rw [hAt] at hContent
        simp only [Option.bind_eq_bind, Option.bind_some] at hContent
        cases hLv : cell.live with
        | false => simp [hLv] at hContent
        | true =>
          rw [hLv] at hContent
          cases hObj : cell.object with
          | natural m =>
            simp only [hObj, isLeaf] at hContent
            cases hContent
            simp only [Leaf.read, Option.some.injEq] at hRead
            cases hRead
            exact .inr ⟨l, cell, rfl, hAt, hObj⟩
          | _ =>
            simp only [hObj, isLeaf] at hContent
            split at hContent
            · cases hContent; simp [Leaf.read] at hRead
            · cases hContent

/-- Recover canonical `NaturalRep`, `LiveNaturalBlock`, and exact `tableHostIn` behavior for
any unary `Nat → Nat` primitive from `TypedCall`. -/
private theorem typedCall_natUnary_facts {mod : Spec.Module} {entry : Name}
    {tables : ClosureTables} {s t : MemoryState} {start : Nat} {nm : Name} {w0 : Word32}
    {opFn : Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable nm = some (fn1 opFn))
    (hNotRead : isArrayRead nm = false)
    (hArgTypes : Spec.argTypes .bits32 nm = some [.nat])
    (hOwnedFor : Spec.resultModeFor nm = .owned)
    (hOne : OneObject mod nm)
    (hView : Mirrors start s t)
    (hBase : heapBase ≤ start)
    (hCall : TypedCall mod tables nm #[.word32 w0] s) :
    ∃ x : Nat,
      NaturalRep t w0 x ∧
      LiveNaturalBlock s w0 x ∧
      ∀ w : Nat,
        tableHostIn mod nm #[.word32 w0] s w =
          if hFits : opFn x ≤ maxImmediatePayload then
            .ok (.word32 (Word32.encodeImmediate (opFn x) hFits)) s w none
          else
            Primitives.place "allocate a primitive result" (cellBytes (Spec.HeapObject.natural (opFn x)))
              (allocateNatural · (opFn x)) s w := by
  obtain ⟨q, h, am, rfl, wf, typed, live, mem, vals⟩ := hCall
  obtain ⟨_, d, found, ext, params, _, pub, mode, _, bound⟩ := wf
  obtain ⟨d', _, found', _, _, _, hBorrow, hRet⟩ := hOne
  cases found.symm.trans found'
  have hIO : q.publicIO = false := pub.symm.trans (prog.priv _ d found _ ext)
  have hSz : q.args.size = 1 := by simpa using vals.1.symm
  obtain ⟨v0, hArgs⟩ := array_to_one hSz
  simp only [Spec.Request.typed, hIO, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true] at typed
  have hAd0 : Spec.ArgType.nat.admits h v0 = true := by simpa using typed.1
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c0, x, hC0, hR0⟩ := reads_nat hAd0 hLive0
  have hVal0 : SpecValueRel am (.word32 w0) v0 := by
    have := vals.2 0 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hDec0 := nat_value_dec_of_admits hC0 hR0
  have hCanon : CanonicalNaturalHeap h s am :=
    StringPosRaw.canonicalNaturalHeap_of_memRel hView hBase mem
  obtain ⟨hRep0, hBlk0⟩ :=
    liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal0 hLive0 hDec0
  refine ⟨x, hRep0, hBlk0, fun w => ?_⟩
  have hOwned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start prog.accepted).1).mode found).trans hOwnedFor)
  have hLent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow hBorrow
  have hContents : contents h q.args = some [c0] := by simp [contents, hArgs, hC0]
  have hRun : fn1 opFn [c0] = some (Leaf.give (opFn x)) := by simp [fn1, fn1?, hR0]
  have hHostEq : tableHostIn mod q.name #[.word32 w0] s w = answerIn s w (Leaf.give (opFn x)) := by
    simp only [tableHostIn, hNotRead, Bool.false_eq_true, ↓reduceIte]
    unfold leafHostIn
    obtain ⟨hSameC, hLentAt⟩ := arguments_eq mem.heap (fun _ m => LiveArgs.value live m) bound vals
    simp only [found, ← params, hLentAt, hLent, mode, hOwned,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      Bool.and_self, ↓reduceIte, hSameC, hContents, Option.bind_some]
    have hSc : scalarTable q.name [c0] = some (Leaf.give (opFn x)) := by
      change (do (← leafTable q.name) [c0]) = _
      simp [hRow, hRun]
    rw [hSc]
    have hHasTy : hasType (Leaf.give (opFn x)) .tobject = true := by
      unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
    simp [hRet, hHasTy, Leaf.allowed]
  rw [hHostEq]
  unfold Leaf.give instLeafNat; dsimp only
  by_cases hFits : opFn x ≤ maxImmediatePayload
  · simp [hFits, answerIn, answer]
  · simp [hFits, answerIn, allocateLeaf]

/-- Recover canonical `NaturalRep`, `LiveNaturalBlock`, and exact `tableHostIn` behavior for
any binary `Nat → Nat → Nat` primitive from `TypedCall`. -/
private theorem typedCall_natPair_facts {mod : Spec.Module} {entry : Name}
    {tables : ClosureTables} {s t : MemoryState} {start : Nat} {nm : Name} {wL wR : Word32}
    {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable nm = some (fn2 opFn))
    (hNotRead : isArrayRead nm = false)
    (hArgTypes : Spec.argTypes .bits32 nm = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor nm = .owned)
    (hTwo : TwoObjects mod nm)
    (hView : Mirrors start s t)
    (hBase : heapBase ≤ start)
    (hCall : TypedCall mod tables nm #[.word32 wL, .word32 wR] s) :
    ∃ x y : Nat,
      NaturalRep t wL x ∧ NaturalRep t wR y ∧
      LiveNaturalBlock s wL x ∧ LiveNaturalBlock s wR y ∧
      ∀ w : Nat,
        tableHostIn mod nm #[.word32 wL, .word32 wR] s w =
          if hFits : opFn x y ≤ maxImmediatePayload then
            .ok (.word32 (Word32.encodeImmediate (opFn x y) hFits)) s w none
          else
            Primitives.place "allocate a primitive result" (cellBytes (Spec.HeapObject.natural (opFn x y)))
              (allocateNatural · (opFn x y)) s w := by
  obtain ⟨q, h, am, rfl, wf, typed, live, mem, vals⟩ := hCall
  obtain ⟨_, d, found, ext, params, _, pub, mode, _, bound⟩ := wf
  obtain ⟨d', _, found', _, _, _, hBorrow, hRet⟩ := hTwo
  cases found.symm.trans found'
  have hIO : q.publicIO = false := pub.symm.trans (prog.priv _ d found _ ext)
  have hSz : q.args.size = 2 := by simpa using vals.1.symm
  obtain ⟨v0, v1, hArgs⟩ := array_to_two hSz
  simp only [Spec.Request.typed, hIO, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true] at typed
  have hBoth : Spec.ArgType.nat.admits h v0 = true ∧ Spec.ArgType.nat.admits h v1 = true := by
    simpa using typed.1
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hLive1 : LiveValue h v1 := fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c0, x, hC0, hR0⟩ := reads_nat hBoth.1 hLive0
  obtain ⟨c1, y, hC1, hR1⟩ := reads_nat hBoth.2 hLive1
  have hVal0 : SpecValueRel am (.word32 wL) v0 := by
    have := vals.2 0 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hVal1 : SpecValueRel am (.word32 wR) v1 := by
    have := vals.2 1 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hDec0 := nat_value_dec_of_admits hC0 hR0
  have hDec1 := nat_value_dec_of_admits hC1 hR1
  have hCanon : CanonicalNaturalHeap h s am :=
    StringPosRaw.canonicalNaturalHeap_of_memRel hView hBase mem
  obtain ⟨hRepL, hBlkL⟩ :=
    liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal0 hLive0 hDec0
  obtain ⟨hRepR, hBlkR⟩ :=
    liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal1 hLive1 hDec1
  refine ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, fun w => ?_⟩
  have hOwned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start prog.accepted).1).mode found).trans hOwnedFor)
  have hLent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow hBorrow
  have hContents : contents h q.args = some [c0, c1] := by simp [contents, hArgs, hC0, hC1]
  have hRun : fn2 opFn [c0, c1] = some (Leaf.give (opFn x y)) := by simp [fn2, fn2?, hR0, hR1]
  have hHostEq : tableHostIn mod q.name #[.word32 wL, .word32 wR] s w = answerIn s w (Leaf.give (opFn x y)) := by
    simp only [tableHostIn, hNotRead, Bool.false_eq_true, ↓reduceIte]
    unfold leafHostIn
    obtain ⟨hSameC, hLentAt⟩ := arguments_eq mem.heap (fun _ m => LiveArgs.value live m) bound vals
    simp only [found, ← params, hLentAt, hLent, mode, hOwned,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      Bool.and_self, ↓reduceIte, hSameC, hContents, Option.bind_some]
    have hSc : scalarTable q.name [c0, c1] = some (Leaf.give (opFn x y)) := by
      change (do (← leafTable q.name) [c0, c1]) = _
      simp [hRow, hRun]
    rw [hSc]
    have hHasTy : hasType (Leaf.give (opFn x y)) .tobject = true := by
      unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
    simp [hRet, hHasTy, Leaf.allowed]
  rw [hHostEq]
  unfold Leaf.give instLeafNat; dsimp only
  by_cases hFits : opFn x y ≤ maxImmediatePayload
  · simp [hFits, answerIn, answer]
  · simp [hFits, answerIn, allocateLeaf]

/-- In a bounded run (`s'.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536`), if `allocateIn`
succeeded for a heap `Natural`, the OOM condition `hNoRoom` of `NatOpOutcome.oom` is impossible. -/
private theorem bounded_contradicts_oom {n : Wasm.Module} {s s' : MemoryState}
    {rest : ReleasedBlockIndex} {addr : Word32} {b : Store Unit} {value : Nat}
    (hAlloc : allocateIn (allocateNatural · value) s.released s = .ok (s', rest, addr))
    (hLarge : maxImmediatePayload < value)
    (hCurLt : s'.heapCursor < UInt32.size)
    (hCap : b.memoryCap n 0 = 65536)
    (hNoRoom :
      536870908 ≤ (naturalLimbs value).length ∨
      (ReleasedBlockIndex.takeExact s.released
          (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) = none ∧
        (UInt32.size ≤ s.heapCursor +
            align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ∨
          (b.mem.pages < pagesFor (s.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) ∧
            b.memoryCap n 0 < pagesFor (s.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)))))) :
    False := by
  set bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)
  have hBytesEq : bytes = headerBytes + naturalLimbBytes * (naturalLimbs value).length := by
    simp only [bytes, headerBytes, naturalLimbBytes, align8]; omega
  have hNotSmall : ¬ value ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
    have : Fir.LeanIR.Impure.maxTaggedPayload = maxImmediatePayload := rfl
    omega
  have hAllocPlain : ∀ s0 t0 a0, allocateNatural s0 value = .ok (t0, a0) →
      t0.heapCursor = align8 s0.heapCursor + bytes ∧ align8 s0.heapCursor + bytes ≤ wordModulus := by
    intro s0 t0 a0 hOk
    unfold allocateNatural at hOk
    rw [ite_eq_right hNotSmall] at hOk
    obtain ⟨lc, _, hOk⟩ := Linker.bind_ok hOk
    obtain ⟨⟨midState, addr0⟩, hLift, hOk⟩ := Linker.bind_ok hOk
    obtain ⟨mem', _, hOk⟩ := Linker.bind_ok hOk
    cases hOk
    have hAO : s0.allocateObject .natural (naturalLimbBytes * (naturalLimbs value).length)
        false bigNaturalMarker lc = .ok (midState, a0) := by
      unfold liftMemory at hLift
      cases hEq : s0.allocateObject .natural (naturalLimbBytes * (naturalLimbs value).length)
          false bigNaturalMarker lc with
      | error _ => rw [hEq] at hLift; cases hLift
      | ok res => rw [hEq] at hLift; cases hLift; rfl
    obtain ⟨mid, hAllocMid, _, hCurEq, _⟩ :=
      MemoryState.allocateObject_header s0 midState .natural
        (naturalLimbBytes * (naturalLimbs value).length) false bigNaturalMarker lc 0 0 a0 hAO
    have hPost := MemoryState.allocate_spec s0 mid bytes a0 hAllocMid
    refine ⟨?_, ?_⟩
    · dsimp only; rw [hCurEq, hPost.cursor, align8_align8]
    · have hEnd := hPost.endWithinAddressSpace
      rw [hPost.addressValue, align8_align8] at hEnd
      exact hEnd
  have hAlignGe : ∀ k, k ≤ align8 k := fun k => by unfold align8; omega
  have hInitAlign : align8 MemoryState.initial.heapCursor = MemoryState.initial.heapCursor := by
    decide +kernel
  have hInitCurPos : 32 ≤ MemoryState.initial.heapCursor := by decide +kernel
  have hWm : wordModulus = 4294967296 := rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hLB : naturalLimbBytes = 8 := rfl
  unfold allocateIn at hAlloc
  dsimp only at hAlloc
  cases hInit : allocateNatural .initial value with
  | error _ =>
    rw [hInit] at hAlloc
    cases hBump : allocateNatural s value with
    | error _ => simp [hBump, Except.map] at hAlloc
    | ok res =>
      obtain ⟨bMem, bAddr⟩ := res
      rw [hBump] at hAlloc
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAlloc
      obtain ⟨rfl, _, _⟩ := hAlloc
      have ⟨hBCur, _⟩ := hAllocPlain s bMem bAddr hBump
      have hGe : s.heapCursor + bytes ≤ bMem.heapCursor := by
        rw [hBCur]; have := hAlignGe s.heapCursor; omega
      have hCountLt : (naturalLimbs value).length < 536870908 := by
        rw [hBytesEq, hHB, hLB] at hGe; rw [hU32] at hCurLt; omega
      rcases hNoRoom with hBig | ⟨_, hExceed⟩
      · omega
      · rcases hExceed with hSize | ⟨_, hCapLt⟩
        · rw [hU32] at hCurLt hSize; omega
        · rw [hCap] at hCapLt
          unfold pagesFor wasmPageBytes at hCapLt
          rw [hU32] at hCurLt; omega
  | ok q =>
    obtain ⟨qMem, qAddr⟩ := q
    rw [hInit] at hAlloc
    dsimp only at hAlloc
    have ⟨hQCur, hQEnd⟩ := hAllocPlain .initial qMem qAddr hInit
    have hCountLt : (naturalLimbs value).length < 536870908 := by
      rw [hInitAlign, hBytesEq, hHB, hLB, hWm] at hQEnd; omega
    rcases hNoRoom with hBig | ⟨hNone, hExceed⟩
    · omega
    · have hBytesQ : qMem.heapCursor - MemoryState.initial.heapCursor = bytes := by
        rw [hQCur, hInitAlign]; omega
      simp only [hBytesQ, hNone] at hAlloc
      cases hBump : allocateNatural s value with
      | error _ => simp [hBump, Except.map] at hAlloc
      | ok res =>
        obtain ⟨bMem, bAddr⟩ := res
        rw [hBump] at hAlloc
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAlloc
        obtain ⟨rfl, _, _⟩ := hAlloc
        have ⟨hBCur, _⟩ := hAllocPlain s bMem bAddr hBump
        have hGe : s.heapCursor + bytes ≤ bMem.heapCursor := by
          rw [hBCur]; have := hAlignGe s.heapCursor; omega
        rcases hExceed with hSize | ⟨_, hCapLt⟩
        · rw [hU32] at hCurLt hSize; omega
        · rw [hCap] at hCapLt
          unfold pagesFor wasmPageBytes at hCapLt
          rw [hU32] at hCurLt; omega

/-- Unpack an `externalFn op .tobject` invocation returning against `tableHostIn` for a unary `Nat` op. -/
private theorem unpack_natUnary_return {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args vs : List Wasm.Value} {opFn : Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn1 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hOne : OneObject mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Return vs a') :
    ∃ (u0 : UInt32) (x : Nat) (e : ConcreteExternalEvent),
      args = [.i32 u0] ∧
      NaturalRep tMem (Word32.ofUInt32 u0) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 u0) x ∧
      hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none ∧
      ((∃ hFits : opFn x ≤ maxImmediatePayload,
          vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (opFn x) hFits).value)] ∧
          a' = replaceRuntime (clearFailure a)
            { a.host.runtime with trace := a.host.runtime.trace.push e }) ∨
       (∃ (_ : maxImmediatePayload < opFn x) (s' : MemoryState)
          (rest : ReleasedBlockIndex) (addr : Word32),
          allocateIn (allocateNatural · (opFn x)) a.host.runtime.heap.released a.host.runtime.heap =
            .ok (s', rest, addr) ∧
          vs = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime (setHeap (clearFailure a) s' rest)
            { (setHeap (clearFailure a) s' rest).host.runtime with
              trace := a.host.runtime.trace.push e })) := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject]).toList = [.tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject] args with
  | error err => simp [hDec, trap] at hInv
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | cons _ _ =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | nil =>
        cases v0 with
        | i32 u0 =>
          simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
            bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
          subst hDec
          have hArrMap : Array.map ConcreteValue.ofLaneValue
              #[LaneValue.word32 (Word32.ofUInt32 u0)] =
              #[ConcreteValue.word32 (Word32.ofUInt32 u0)] := by
            simp [ConcreteValue.ofLaneValue]
          simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
            concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
            typedTarget] at hInv
          rw [hArrMap] at hInv
          by_cases hTC : TypedCall mod tables op.name
              #[.word32 (Word32.ofUInt32 u0)] a.host.runtime.heap
          · obtain ⟨x, hRep0, hBlk0, hTgt⟩ :=
              typedCall_natUnary_facts prog hRow hNotRead hArgTypes hOwnedFor hOne hView hBase hTC
            have hCallEq := hTgt a.host.runtime.world
            simp only [hTC, ↓reduceIte, hCallEq] at hInv
            by_cases hFits : opFn x ≤ maxImmediatePayload
            · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
              cases hInv
              refine ⟨u0, x, _, rfl, hRep0, hBlk0, ?_, .inl ⟨hFits, rfl, rfl⟩⟩
              simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                typedTarget, hTC, hCallEq, hFits]
            · simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
              cases hAl : allocateIn (allocateNatural · (opFn x))
                  a.host.runtime.heap.released a.host.runtime.heap with
              | error err =>
                rw [hAl] at hInv
                by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor <
                    cellBytes (Spec.HeapObject.natural (opFn x))
                · simp [hLack, trap] at hInv
                · simp [hLack, trap] at hInv
              | ok res =>
                obtain ⟨s', rest, addr⟩ := res
                rw [hAl] at hInv
                simp only [bind, Except.bind, pure, Except.pure,
                  ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                  physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                cases hInv
                refine ⟨u0, x, _, rfl, hRep0, hBlk0, ?_,
                  .inr ⟨Nat.lt_of_not_le hFits, s', rest, addr, hAl, rfl, rfl⟩⟩
                simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                  typedTarget, hTC, hCallEq, hFits, Primitives.place, hAl]
          · simp only [hTC, ↓reduceIte, trap] at hInv
            cases hInv
        | _ =>
          simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
            bind, Except.bind] at hDec

/-- Unpack an `externalFn op .tobject` invocation trapping with `HostedExhausted a'`
for a unary `Nat` op. -/
private theorem unpack_natUnary_trap {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args : List Wasm.Value} {msg : String} {opFn : Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn1 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hOne : OneObject mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Trap a' msg)
    (hEx : HostedExhausted a') :
    ∃ (u0 : UInt32) (x : Nat),
      args = [.i32 u0] ∧
      NaturalRep tMem (Word32.ofUInt32 u0) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 u0) x ∧
      maxImmediatePayload < opFn x ∧
      ∃ err, allocateIn (allocateNatural · (opFn x)) a.host.runtime.heap.released a.host.runtime.heap =
        .error err := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject]).toList = [.tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject] args with
  | error err =>
    rw [hDec] at hInv; simp only [trap] at hInv; cases hInv
    have hBad := decodePhysicalLanes_error_not_runtime hDec
    rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (hBad _))
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | cons _ _ =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | nil =>
        cases v0 with
        | i32 u0 =>
          simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
            bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
          subst hDec
          have hArrMap : Array.map ConcreteValue.ofLaneValue
              #[LaneValue.word32 (Word32.ofUInt32 u0)] =
              #[ConcreteValue.word32 (Word32.ofUInt32 u0)] := by
            simp [ConcreteValue.ofLaneValue]
          simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
            concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
            typedTarget] at hInv
          rw [hArrMap] at hInv
          by_cases hTC : TypedCall mod tables op.name
              #[.word32 (Word32.ofUInt32 u0)] a.host.runtime.heap
          · obtain ⟨x, hRep0, hBlk0, hTgt⟩ :=
              typedCall_natUnary_facts prog hRow hNotRead hArgTypes hOwnedFor hOne hView hBase hTC
            have hCallEq := hTgt a.host.runtime.world
            simp only [hTC, ↓reduceIte, hCallEq] at hInv
            by_cases hFits : opFn x ≤ maxImmediatePayload
            · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                physicalOfLane] at hInv
              cases hInv
            · have hLarge : maxImmediatePayload < opFn x := Nat.lt_of_not_le hFits
              simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
              cases hAl : allocateIn (allocateNatural · (opFn x))
                  a.host.runtime.heap.released a.host.runtime.heap with
              | ok res =>
                rw [hAl] at hInv
                simp only [bind, Except.bind, pure, Except.pure,
                  ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                  physicalOfLane] at hInv
                cases hInv
              | error err =>
                exact ⟨u0, x, rfl, hRep0, hBlk0, hLarge, err, hAl⟩
          · simp only [hTC, ↓reduceIte, trap] at hInv
            cases hInv
            rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h
        | _ =>
          simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
            bind, Except.bind] at hDec

/-- Unpack an `externalFn op .tobject` invocation returning against `tableHostIn` for a binary `Nat` op. -/
private theorem unpack_natPair_return {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args vs : List Wasm.Value} {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn2 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hTwo : TwoObjects mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Return vs a') :
    ∃ (uL uR : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧ NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none ∧
      ((∃ hFits : opFn x y ≤ maxImmediatePayload,
          vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (opFn x y) hFits).value)] ∧
          a' = replaceRuntime (clearFailure a)
            { a.host.runtime with trace := a.host.runtime.trace.push e }) ∨
       (∃ (_ : maxImmediatePayload < opFn x y) (s' : MemoryState)
          (rest : ReleasedBlockIndex) (addr : Word32),
          allocateIn (allocateNatural · (opFn x y)) a.host.runtime.heap.released a.host.runtime.heap =
            .ok (s', rest, addr) ∧
          vs = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime (setHeap (clearFailure a) s' rest)
            { (setHeap (clearFailure a) s' rest).host.runtime with
              trace := a.host.runtime.trace.push e })) := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error err => simp [hDec, trap] at hInv
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap] at hInv
              by_cases hTC : TypedCall mod tables op.name
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hTgt⟩ :=
                  typedCall_natPair_facts prog hRow hNotRead hArgTypes hOwnedFor hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : opFn x y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                  cases hInv
                  refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, ?_,
                    .inl ⟨hFits, rfl, rfl⟩⟩
                  simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                    typedTarget, hTC, hCallEq, hFits]
                · simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (opFn x y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | error err =>
                    rw [hAl] at hInv
                    by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor <
                        cellBytes (Spec.HeapObject.natural (opFn x y))
                    · simp [hLack, trap] at hInv
                    · simp [hLack, trap] at hInv
                  | ok res =>
                    obtain ⟨s', rest, addr⟩ := res
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                    cases hInv
                    refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, ?_,
                      .inr ⟨Nat.lt_of_not_le hFits, s', rest, addr, hAl, rfl, rfl⟩⟩
                    simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                      typedTarget, hTC, hCallEq, hFits, Primitives.place, hAl]
              · simp only [hTC, ↓reduceIte, trap] at hInv
                cases hInv
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

/-- Unpack an `externalFn op .tobject` invocation trapping with `HostedExhausted a'`
for a binary `Nat` op. -/
private theorem unpack_natPair_trap {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args : List Wasm.Value} {msg : String} {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn2 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hTwo : TwoObjects mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Trap a' msg)
    (hEx : HostedExhausted a') :
    ∃ (uL uR : UInt32) (x y : Nat),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧ NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      maxImmediatePayload < opFn x y ∧
      ∃ err, allocateIn (allocateNatural · (opFn x y)) a.host.runtime.heap.released a.host.runtime.heap =
        .error err := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error err =>
    rw [hDec] at hInv; simp only [trap] at hInv; cases hInv
    have hBad := decodePhysicalLanes_error_not_runtime hDec
    rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (hBad _))
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap] at hInv
              by_cases hTC : TypedCall mod tables op.name
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hTgt⟩ :=
                  typedCall_natPair_facts prog hRow hNotRead hArgTypes hOwnedFor hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : opFn x y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane] at hInv
                  cases hInv
                · have hLarge : maxImmediatePayload < opFn x y := Nat.lt_of_not_le hFits
                  simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (opFn x y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | ok res =>
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane] at hInv
                    cases hInv
                  | error err =>
                    exact ⟨uL, uR, x, y, rfl, hRepL, hRepR, hBlkL, hBlkR, hLarge, err, hAl⟩
              · simp only [hTC, ↓reduceIte, trap] at hInv
                cases hInv
                rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

private theorem natRep_imm_of_odd {tMem : MemoryState} {u : UInt32} {n : Nat}
    (hRep : NaturalRep tMem (Word32.ofUInt32 u) n)
    (hOdd : (1 : UInt32) &&& u ≠ 0) :
    ∃ hFits : n ≤ maxImmediatePayload, Word32.ofUInt32 u = Word32.encodeImmediate n hFits := by
  cases hRep with
  | immediate hF hW => exact ⟨hF, hW⟩
  | heap hdr hAdm =>
    exfalso
    have hRead := hAdm.headerRead
    unfold MemoryState.readLiveHeader at hRead
    by_cases hCls : (Word32.ofUInt32 u).classify = .heap
    · have hEven : (Word32.ofUInt32 u).value % 2 = 0 := by
        unfold Word32.classify at hCls
        simp only [Word32.ofUInt32] at hCls ⊢
        by_cases hZ : u.toNat = 0
        · simp [hZ] at hCls
        · simp only [hZ, ↓reduceIte] at hCls
          by_cases hO : u.toNat % 2 = 1
          · simp [hO] at hCls
          · omega
      have hZero : (1 : UInt32) &&& u = 0 := by
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_and, UInt32.reduceToNat, Nat.and_comm 1, Nat.and_one_is_mod]
        simpa [Word32.ofUInt32] using hEven
      exact hOdd hZero
    · simp [hCls, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRead

private theorem natRep_odd_left_of_both {uL uR : UInt32} (hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0) :
    (1 : UInt32) &&& uL ≠ 0 := by
  intro h; rw [h] at hBoth; simp at hBoth

private theorem natRep_odd_right_of_both {uL uR : UInt32} (hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0) :
    (1 : UInt32) &&& uR ≠ 0 := by
  intro h; rw [h] at hBoth; simp at hBoth

/-- Extract exact `ExternalOperation` and `externalFn op .tobject` from `Site` for a unary `Nat` op. -/
private theorem natUnary_external_host {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {before p s : FwModule}
    {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    {l : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl} {nm : Name}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (orig : hosted.symbolic.imports[l]? = some row)
    (at_ : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external nm)
    (hOne : OneObject mod nm) :
    ∃ op : ExternalOperation,
      hosts.env.funcs[l]? = some (externalFn op .tobject) ∧
      op.name = nm ∧
      op.isPanicCore = false ∧
      op.signature.params = #[.tobject] ∧
      imp.params.length = 1 ∧
      imp.results.length = 1 := by
  have memSrc : row ∈ art.source.imports := by
    rw [← site.imports.same]; exact Array.mem_of_getElem? orig
  obtain ⟨decl, attr, found, ext, emitted⟩ :=
    sourceExternal_of_key site.program.accepted site.compiled memSrc hKey
  obtain ⟨decl', attr', found', ext', hNotPanic, hParamTys, _, hRetTy⟩ := hOne
  cases Option.some.inj (found.symm.trans found')
  cases (by injection ext.symm.trans ext' : attr = attr')
  have hDName : decl.name = nm := by
    have hK := (Fir.Wasm.externalImport_names emitted).1
    rw [hKey] at hK
    exact (Fir.Wasm.ImportKey.external.inj hK).symm
  unfold Fir.Wasm.externalImport at emitted
  obtain ⟨sig, hSig, hImpEq⟩ := Linker.bind_ok emitted
  cases hImpEq
  have hSigEq : sig = { params := #[.tobject], results := #[.tobject] } := by
    unfold Fir.Wasm.ExternalTypes.signature at hSig
    dsimp only at hSig
    obtain ⟨ps, hPs, hSig⟩ := Linker.bind_ok hSig
    obtain ⟨rs, hRs, hSig⟩ := Linker.bind_ok hSig
    cases hSig
    have hPsEq : ps = #[.tobject] := by
      have hList : decl.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject] :=
        hParamTys
      rcases hDps : decl.params.toList with _ | ⟨p0, _ | _⟩ <;> simp [hDps] at hList
      have hAbi0 := Fir.Wasm.abiKind?_eq_impureType_ofExpr? p0.type .tobject hList
      rw [← Array.foldlM_toList, Array.toList_map, hDps] at hPs
      simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
        hAbi0, Fir.Wasm.impureTypeToAbiKind?,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Array.push] at hPs
      cases hPs; rfl
    have hRsEq : rs = #[.tobject] := by
      have hAbiR := Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type .tobject hRetTy
      unfold Fir.Wasm.resultKinds at hRs
      simp only [hAbiR, Fir.Wasm.impureTypeToAbiKind?,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hRs
      cases hRs; rfl
    rw [hPsEq, hRsEq]
  obtain ⟨types, resKind?, host, hTypes, hResEq, _, hHostAt, hFnEq⟩ :=
    Concrete.resolveHostsIn_external_at site.resolved orig hKey
  have hResKind : resKind? = some .tobject := by
    rw [hSigEq] at hResEq
    cases resKind? with
    | none => simp at hResEq
    | some k => simp only [Array.mk.injEq, List.cons.injEq, and_true] at hResEq; subst hResEq; rfl
  subst hResKind
  have hIsPanicFalse : types.isPanicCore = false := by
    simp only [ext, Option.some.injEq] at hTypes
    rw [← hTypes, hDName]; exact hNotPanic
  have hEnvAt : hosts.env.funcs[l]? = some host.function := by
    simp [Concrete.ResolvedHosts.env, hHostAt]
  obtain ⟨srcImp', srcAt', _, hParamsAdapt, hResultsAdapt⟩ :=
    import_of_adapted_at (hosted := hosted) at_
  cases Option.some.inj (orig.symm.trans srcAt')
  let op : ExternalOperation := {
    name := nm, paramTypes := types.params, resultType := types.result,
    signature := sig, isPanicCore := types.isPanicCore }
  refine ⟨op, by rw [hEnvAt, hFnEq], rfl, hIsPanicFalse, by dsimp [op]; rw [hSigEq], ?_, ?_⟩
  · rw [hParamsAdapt, hSigEq]; rfl
  · rw [hResultsAdapt, hSigEq]; rfl

/-- Extract exact `ExternalOperation` and `externalFn op .tobject` from `Site` for a binary `Nat` op. -/
private theorem natPair_external_host {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {before p s : FwModule}
    {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    {l : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl} {nm : Name}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (orig : hosted.symbolic.imports[l]? = some row)
    (at_ : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external nm)
    (hTwo : TwoObjects mod nm) :
    ∃ op : ExternalOperation,
      hosts.env.funcs[l]? = some (externalFn op .tobject) ∧
      op.name = nm ∧
      op.isPanicCore = false ∧
      op.signature.params = #[.tobject, .tobject] ∧
      imp.params.length = 2 ∧
      imp.results.length = 1 := by
  have memSrc : row ∈ art.source.imports := by
    rw [← site.imports.same]; exact Array.mem_of_getElem? orig
  obtain ⟨decl, attr, found, ext, emitted⟩ :=
    sourceExternal_of_key site.program.accepted site.compiled memSrc hKey
  obtain ⟨decl', attr', found', ext', hNotPanic, hParamTys, _, hRetTy⟩ := hTwo
  cases Option.some.inj (found.symm.trans found')
  cases (by injection ext.symm.trans ext' : attr = attr')
  have hDName : decl.name = nm := by
    have hK := (Fir.Wasm.externalImport_names emitted).1
    rw [hKey] at hK
    exact (Fir.Wasm.ImportKey.external.inj hK).symm
  unfold Fir.Wasm.externalImport at emitted
  obtain ⟨sig, hSig, hImpEq⟩ := Linker.bind_ok emitted
  cases hImpEq
  have hSigEq : sig = { params := #[.tobject, .tobject], results := #[.tobject] } := by
    unfold Fir.Wasm.ExternalTypes.signature at hSig
    dsimp only at hSig
    obtain ⟨ps, hPs, hSig⟩ := Linker.bind_ok hSig
    obtain ⟨rs, hRs, hSig⟩ := Linker.bind_ok hSig
    cases hSig
    have hPsEq : ps = #[.tobject, .tobject] := by
      have hList : decl.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject] :=
        hParamTys
      rcases hDps : decl.params.toList with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp [hDps] at hList
      have hAbi0 := Fir.Wasm.abiKind?_eq_impureType_ofExpr? p0.type .tobject hList.1
      have hAbi1 := Fir.Wasm.abiKind?_eq_impureType_ofExpr? p1.type .tobject hList.2
      rw [← Array.foldlM_toList, Array.toList_map, hDps] at hPs
      simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
        hAbi0, hAbi1, Fir.Wasm.impureTypeToAbiKind?,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Array.push] at hPs
      cases hPs; rfl
    have hRsEq : rs = #[.tobject] := by
      have hAbiR := Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type .tobject hRetTy
      unfold Fir.Wasm.resultKinds at hRs
      simp only [hAbiR, Fir.Wasm.impureTypeToAbiKind?,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hRs
      cases hRs; rfl
    rw [hPsEq, hRsEq]
  obtain ⟨types, resKind?, host, hTypes, hResEq, _, hHostAt, hFnEq⟩ :=
    Concrete.resolveHostsIn_external_at site.resolved orig hKey
  have hResKind : resKind? = some .tobject := by
    rw [hSigEq] at hResEq
    cases resKind? with
    | none => simp at hResEq
    | some k => simp only [Array.mk.injEq, List.cons.injEq, and_true] at hResEq; subst hResEq; rfl
  subst hResKind
  have hIsPanicFalse : types.isPanicCore = false := by
    simp only [ext, Option.some.injEq] at hTypes
    rw [← hTypes, hDName]; exact hNotPanic
  have hEnvAt : hosts.env.funcs[l]? = some host.function := by
    simp [Concrete.ResolvedHosts.env, hHostAt]
  obtain ⟨srcImp', srcAt', _, hParamsAdapt, hResultsAdapt⟩ :=
    import_of_adapted_at (hosted := hosted) at_
  cases Option.some.inj (orig.symm.trans srcAt')
  let op : ExternalOperation := {
    name := nm, paramTypes := types.params, resultType := types.result,
    signature := sig, isPanicCore := types.isPanicCore }
  refine ⟨op, by rw [hEnvAt, hFnEq], rfl, hIsPanicFalse, by dsimp [op]; rw [hSigEq], ?_, ?_⟩
  · rw [hParamsAdapt, hSigEq]; rfl
  · rw [hResultsAdapt, hSigEq]; rfl

/-! ### 1a. `Walk` / `Exhausts` composition helpers -/

private theorem walk_before_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b b' : Store Unit} {x y z : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y) (hStore : y.store = b)
    (hRest : Walk n (Quiet view depth b') (Quiet view depth b) y z) :
    Walk n (Quiet view depth b') (Quiet view depth b) x z :=
  .before hStep (.inr (congrArg view hStore)) hRest

private theorem walk_after_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b' : Store Unit} {x y z : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y) (hStore : y.store = b')
    (hRest : Walk n (Quiet view depth b') (Quiet view depth b') y z) :
    Walk n (Quiet view depth b') (Quiet view depth b') x z :=
  .after hStep (.inr (congrArg view hStore)) hRest

private theorem walk_trans_after {n : Wasm.Module} {new old : StructuredWasmState Unit → Prop}
    {x y z : StructuredWasmState Unit}
    (h1 : Walk n new old x y) (hNew : new y) (h2 : Walk n new new y z) :
    Walk n new old x z := by
  induction h1 with
  | one step => exact .after step hNew h2
  | before step hOld _ ih => exact .before step hOld (ih hNew h2)
  | after step hN _ ih => exact .after step hN (ih hNew h2)

private theorem walk_call_alloc {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b b' : Store Unit} {s : Wasm.Locals} {vs' : List Wasm.Value} {i N : Nat}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Success vs' b') :
    Walk n (Quiet view (Binary.Endless.callDepth frames) b')
      (Quiet view (Binary.Endless.callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b', .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨count, path⟩ := FirTalos.ExecSteps.run_steps (rest := []) (frames := []) emitted hRun
  generalize e : (⟨b', .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have hStoreY : y.store = b' := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tailPath =>
    cases first with
    | atomic atom => exact atom.elim
    | importedCall imp' => rw [closed] at imp'; simp at imp'
    | enterCall none' found' =>
      have hLift := lift_path tailPath (by rw [← e]) rest frames
        (old := Quiet view (Binary.Endless.callDepth frames) b')
        (new := Quiet view (Binary.Endless.callDepth frames) b')
        (fun w hw => .inl hw) (fs := []) rfl
      rw [hStoreY] at hLift
      exact .after (.enterCall none' found') (.inl (by simp [Binary.Endless.callDepth])) hLift

private theorem exhausts_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {cut : Store Unit → Prop} {b : Store Unit} {x y : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y)
    (hEx : Exhausts n view cut b y) : Exhausts n view cut b x := by
  obtain ⟨last, st, msg, path, trap, hCut, hView⟩ := hEx
  exact ⟨last, st, msg, (finiteReaches_of_step hStep).trans path, trap, hCut, hView⟩

private theorem exhausts_call_trap {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {cut : Store Unit → Prop} {b b' : Store Unit} {s : Wasm.Locals} {i N : Nat} {msg : String}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (emitted : FirTalos.ExecSteps.Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Trap b' msg)
    (hCut : cut b') (hView : view b' = view b) :
    Exhausts n view cut b ⟨b, .running s (.call i :: rest), frames⟩ := by
  obtain ⟨last, path, trap⟩ := FirTalos.ExecSteps.run_traps (rest := rest) (frames := frames) emitted hRun
  exact ⟨last, b', msg, path, trap, hCut, hView⟩

private theorem setWith_values {u u' : Wasm.Locals} {idx : Nat} {v : Wasm.Value}
    (vs : List Wasm.Value) (hSet : u.set? idx v = some u') :
    ({ u with values := vs } : Wasm.Locals).set? idx v = some { u' with values := vs } := by
  unfold Wasm.Locals.set? at hSet ⊢
  split at hSet
  · cases hSet; simp_all
  · split at hSet
    · cases hSet; simp_all
    · cases hSet

end HostSide

/-! ## Section 2: Linker Shipping & Single-Step `HelperInstalled` for All 4 Ops -/

section LinkerShipping

private theorem has_stay_settled {a b : Array FwFunction} {fs : List FwFunction}
    (hHas : Has a fs) (hSet : ∀ f ∈ fs, Settled f) (hStay : Stay a b) : Has b fs := by
  intro f hf
  obtain ⟨g, hg, hSame⟩ := hHas f hf
  obtain ⟨h, hh, hSame'⟩ := hStay g hg (hSame.settled (hSet f hf))
  exact ⟨h, hh, hSame.trans hSame'⟩

private theorem applySteps_has_target {target : ResidentLinker.Step}
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)) :
    ∀ (xs : List ResidentLinker.Step) (m out : FwModule),
      target ∈ xs → applySteps false xs m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
  | [], _, _, hMem, _ => by cases hMem
  | s :: xs, m, out, hMem, ok => by
    rw [applySteps] at ok
    obtain ⟨mid, hFirst, hRest⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · obtain ⟨fs, hP, hSet, hHas, hReal⟩ := hStepInstall m mid hFirst
      exact ⟨fs, hP, hSet, has_stay_settled hHas hSet (HelperStays.steps xs mid out hRest), hReal⟩
    · exact applySteps_has_target P hStepInstall xs mid out hTail hRest

private theorem plan_has_target {target : ResidentLinker.Step}
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true))
    {pending : Array ResidentLinker.Step} {m out : FwModule}
    (hIn : target ∈ pending.toList) (ok : applyPersistentPlan pending m = .ok out) :
    ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs := by
  rcases persistentPlan pending m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
  · cases pending with
    | mk l =>
      cases l with
      | nil => cases hIn
      | cons _ _ => simp [Array.isEmpty] at hEmpty
  · obtain ⟨fs, hP, hSet, hHasP, hReal⟩ :=
      applySteps_has_target P hStepInstall pending.toList (probeModule m) p hIn r.steps
    exact ⟨fs, hP, hSet, plan_new r hHasP hReal⟩

private theorem planned_after_prefix (base : Nat) {Q : FwModule → Prop} :
    ∀ (pre rest : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base (pre ++ rest) pending m = .ok out →
      (∀ p' m', applyStepsPlanned base rest p' m' = .ok out → Q out) →
      Q out
  | [], rest, pending, m, out, ok, hRest => hRest pending m ok
  | s :: pre, rest, pending, m, out, ok, hRest => by
    rw [List.cons_append, applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, _, hRun⟩ := bind_ok ok
      exact planned_after_prefix base pre rest #[] (helperTailCalls base a) out hRun hRest
    · split at ok
      · obtain ⟨a, _, hMore⟩ := bind_ok ok
        obtain ⟨b, _, hRun⟩ := bind_ok hMore
        exact planned_after_prefix base pre rest #[] b out hRun hRest
      · exact planned_after_prefix base pre rest (pending.push s) m out ok hRest

private theorem planned_tail_batch_has {target : ResidentLinker.Step}
    {fs : List FwFunction}
    (hSet : ∀ f ∈ fs, Settled f)
    (hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
    (hInstall : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    (base : Nat) :
    ∀ (tail : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base (tail ++ [.directSelfTailCallsAvailable]) pending m = .ok out →
      (∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false) →
      (target ∈ pending.toList ∨ target ∈ tail) →
      Has out.functions fs
  | [], pending, m, out, ok, _, hIn => by
    have hPend : target ∈ pending.toList := hIn.resolve_right (by simp)
    rw [List.nil_append, applyStepsPlanned] at ok
    simp only [isTailCallStep, ↓reduceIte] at ok
    obtain ⟨a, hPlan, hRun⟩ := bind_ok ok
    rw [applyStepsPlanned] at hRun
    have hEqOut : out = helperTailCalls base a := by
      simp [applyPersistentPlan, pure, Except.pure] at hRun
      exact hRun.symm
    obtain ⟨_, rfl, _, hHasA⟩ :=
      plan_has_target (· = fs) (fun m0 out0 h0 => ⟨fs, rfl, hSet, hInstall m0 out0 h0, hReal⟩)
        hPend hPlan
    rw [hEqOut]
    exact has_stay_settled hHasA hSet (tails_stay base a)
  | s :: tail, pending, m, out, ok, hNoBar, hIn => by
    have ⟨hNT, hNM⟩ := hNoBar s (by simp)
    rw [List.cons_append, applyStepsPlanned] at ok
    simp only [hNT, hNM, Bool.false_eq_true, ↓reduceIte] at ok
    refine planned_tail_batch_has hSet hReal hInstall base tail (pending.push s) m out ok
      (fun x hx => hNoBar x (by simp [hx])) ?_
    rcases hIn with hPend | hMem
    · exact .inl (by simp [hPend])
    · rcases List.mem_cons.mp hMem with rfl | hRest
      · exact .inl (by simp)
      · exact .inr hRest

private theorem link_tail_batch_ships {target : ResidentLinker.Step}
    {fs : List FwFunction}
    (hSet : ∀ f ∈ fs, Settled f)
    (hStill : ∀ f ∈ fs, Still f.body)
    (hFree : ∀ f ∈ fs, Linker.Free f.name)
    (hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
    (hInstall : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : FwModule} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hSplit : ∃ pre tail,
      policy.steps.toList = pre ++ (tail ++ [.directSelfTailCallsAvailable]) ∧
      target ∈ tail ∧
      ∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    Kept out.functions fs := by
  obtain ⟨pre, tail, hStepsEq, hMemTail, hNoBar⟩ := hSplit
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨l, hLinked, ok⟩ := bind_ok ok
  obtain ⟨r, hLast, ok⟩ := bind_ok ok
  cases ok
  have hLinked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l :=
    CompiledAbi.mapError_ok hLinked
  have hHasFromPlanned : ∀ base s x,
      applyStepsPlanned base policy.steps.toList #[] s = .ok x → Has x.functions fs := by
    intro base s x hRun
    rw [hStepsEq] at hRun
    exact planned_after_prefix base (Q := fun y => Has y.functions fs)
      pre (tail ++ [.directSelfTailCallsAvailable]) #[] s x hRun
      (fun p' m' hTailRun => planned_tail_batch_has hSet hReal hInstall base tail p' m' x hTailRun
        hNoBar (.inr hMemTail))
  have hKeptL : Kept l.functions fs := by
    unfold ResidentLinker.linkModule at hLinked'
    rw [once] at hLinked'
    simp only [Bool.false_eq_true, ↓reduceIte] at hLinked'
    obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
    split at hLinked'
    case h_2 => cases hLinked'
    cases pub : policy.publicExports with
    | none =>
      simp only [pub, Option.map_none] at hLinked'
      obtain ⟨_, h1, hLinked'⟩ := bind_ok hLinked'; cases h1
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨s, _, hLinked'⟩ := bind_ok hLinked'
      split at hLinked'
      case h_2 => cases hLinked'
      obtain ⟨x, hSteps, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, h2, hLinked'⟩ := bind_ok hLinked'; cases h2
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      cases hLinked'
      exact Kept.of_has (hHasFromPlanned _ s _ hSteps)
    | some exports =>
      simp only [pub, Option.map_some] at hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨s, _, hLinked'⟩ := bind_ok hLinked'
      split at hLinked'
      case h_2 => cases hLinked'
      obtain ⟨x, hSteps, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨y, hPruned, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      cases hLinked'
      have hHas := hHasFromPlanned _ s x hSteps
      obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape (CompiledAbi.mapError_ok hPruned)
      generalize place names at_ old new _ = ρ at pruned
      intro f hf ⟨h, hThere, hName⟩
      obtain ⟨k, hIn, hSame⟩ := hHas f hf
      have hThereList : h ∈ l.functions.toList := by simpa using hThere
      rw [pruned.functions] at hThereList
      obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hThereList
      have hAlive := (List.mem_filter.mp hMem').2
      refine ⟨{ k with body := Linker.regl ρ k.body }, ?_,
        hSame.name, hSame.params, hSame.results, hSame.locals, ?_⟩
      · have hInOut : { k with body := Linker.regl ρ k.body } ∈ l.functions.toList := by
          rw [pruned.functions]
          refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using hIn, ?_⟩, rfl⟩
          have hNameK : k.name = h'.name := hSame.name.trans hName.symm
          have hLive : live k.name = live h'.name := congrArg live hNameK
          rw [hLive]; exact hAlive
        simpa using hInOut
      · dsimp only; rw [hSame.body, hStill f hf ρ]
  intro f hf ⟨h, hAt, hName⟩
  have hF := hFree f hf
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hF.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKeptL f hf hThere
  have hNamed : Linker.Free k.name := hSame.name ▸ hF
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

private theorem closedFamily_split (source : FwModule) (target : ResidentLinker.Step)
    (hMem : target ∈ ResidentLinker.closedApplicationFamilySteps.toList.dropLast) :
    ∃ pre tail,
      (ResidentLinker.availableCommonSteps source ++ ResidentLinker.closedApplicationFamilySteps).toList =
        pre ++ (tail ++ [.directSelfTailCallsAvailable]) ∧
      target ∈ tail ∧
      ∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false := by
  refine ⟨(ResidentLinker.availableCommonSteps source).toList,
    ResidentLinker.closedApplicationFamilySteps.toList.dropLast, ?_, hMem, ?_⟩
  · rw [Array.toList_append]; congr 1
  · intro s hs
    have hAll : ∀ s ∈ ResidentLinker.closedApplicationFamilySteps.toList.dropLast,
        isTailCallStep s = false ∧ requiresMaterializedBodies s = false := by decide +kernel
    exact hAll s hs

private def numericCoreHelpers : List FwFunction :=
  [ResidentNumeric.allocateOneLimbFunction, ResidentNumeric.makeNaturalFunction]

private def bigCoreHelpers : List FwFunction :=
  [ResidentBigNumeric.validateCommonFunction,
   ResidentBigNumeric.validateNaturalFunction,
   ResidentBigNumeric.naturalCountFunction,
   ResidentBigNumeric.naturalLowFunction,
   ResidentBigNumeric.naturalHighFunction,
   ResidentBigNumeric.allocateFunction]

private theorem numericCoreHelpers_inv : ∀ f ∈ numericCoreHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [numericCoreHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact allocateOneLimb_invariants
  · exact makeNatural_invariants

private theorem bigCoreHelpers_inv : ∀ f ∈ bigCoreHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [bigCoreHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bigValidateCommon_invariants
  · exact bigValidateNatural_invariants
  · exact bigNaturalCount_invariants
  · exact bigNaturalLow_invariants
  · exact bigNaturalHigh_invariants
  · exact bigAllocate_invariants

private theorem numericCoreHelpers_real :
    ∀ f ∈ numericCoreHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [numericCoreHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩

private theorem bigCoreHelpers_real :
    ∀ f ∈ bigCoreHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [bigCoreHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩

private theorem compiled_numericCore_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (ok : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions numericCoreHelpers := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  refine link_tail_batch_ships (target := .numericAvailable)
    (fun f hf => (numericCoreHelpers_inv f hf).settled)
    (fun f hf => (numericCoreHelpers_inv f hf).still)
    (fun f hf => (numericCoreHelpers_inv f hf).free)
    numericCoreHelpers_real ?_ rfl ?_ (CompiledAbi.mapError_ok hMade)
  · intro m0 out0 h0
    have ⟨hMake, hOne, _⟩ := numeric_step_installs_core (Or.inl rfl) h0
    intro f hf
    simp only [numericCoreHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨_, hOne, .refl _⟩
    · exact ⟨_, hMake, .refl _⟩
  · simpa [ResidentLinker.closedApplicationAvailablePolicy] using
      closedFamily_split (prepare source) .numericAvailable
        (by simp [ResidentLinker.closedApplicationFamilySteps])

private theorem compiled_bigCore_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (ok : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions bigCoreHelpers := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  refine link_tail_batch_ships (target := .bigNumeric)
    (fun f hf => (bigCoreHelpers_inv f hf).settled)
    (fun f hf => (bigCoreHelpers_inv f hf).still)
    (fun f hf => (bigCoreHelpers_inv f hf).free)
    bigCoreHelpers_real ?_ rfl ?_ (CompiledAbi.mapError_ok hMade)
  · intro m0 out0 h0
    have ⟨hInt, _⟩ := bigNumeric_step_installs_all h0
    intro f hf
    simp only [bigCoreHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨_, hInt _ ?_, .refl _⟩;
       simp [ResidentBigNumeric.internalFunctions,
         ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions])
  · simpa [ResidentLinker.closedApplicationAvailablePolicy] using
      closedFamily_split (prepare source) .bigNumeric
        (by simp [ResidentLinker.closedApplicationFamilySteps])

private theorem callee_mem_of_valid {linked : FwModule} {f : FwFunction} {callee : Name}
    (valid : Fir.Wasm.validateModule linked = .ok ())
    (closed : linked.imports = #[])
    (mem : f ∈ linked.functions)
    (called : .declaration callee ∈ FirTalos.Renaming.callees f.body) :
    ∃ h ∈ linked.functions, h.name = callee := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule linked f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := Fir.Wasm.validateFunction_facts ok
  obtain ⟨_, sig⟩ := FirTalos.Renaming.checked_calls checked (.declaration callee) called
  have sig' := (FirTalos.Renaming.checkIndex_signature linked (.declaration callee)).symm.trans sig
  simp only [Fir.Wasm.Module.callSignature?, closed, Array.find?_empty] at sig'
  cases hF : linked.functions.find? (·.name == callee) with
  | none => simp [hF] at sig'
  | some h => exact ⟨h, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp (by simpa using Array.find?_some hF)⟩

private theorem callIndex_of_mem_name {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {nm : Name}
    (d : Decoded linked bytes rows decoded)
    (hThere : ∃ h ∈ linked.functions, h.name = nm) :
    ∃ idx, FirTalos.callIndex? linked (.declaration nm) = some idx := by
  obtain ⟨h, hMem, hNm⟩ := hThere
  obtain ⟨idx, _, hCall, _, _, _⟩ := decoded_func_of_mem d hMem
  rw [hNm] at hCall; exact ⟨idx, hCall⟩

private theorem kept_decode_same {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {fs : List FwFunction}
    (d : Decoded linked bytes rows decoded)
    (hKept : Kept linked.functions fs) {u : FwFunction} (hu : u ∈ fs)
    (hThere : ∃ h ∈ linked.functions, h.name = u.name) :
    ∃ idx actual fn,
      actual ∈ linked.functions ∧
      Same u actual ∧
      FirTalos.callIndex? linked (.declaration u.name) = some idx ∧
      FirTalos.function linked actual = .ok fn ∧
      (translated linked rows).funcs[idx]? = some fn := by
  obtain ⟨actual, hMem, hSame⟩ := hKept u hu hThere
  obtain ⟨idx, fn, hCall, _, hAdapt, hAt⟩ := decoded_func_of_mem d hMem
  rw [hSame.name] at hCall
  exact ⟨idx, actual, fn, hMem, hSame, hCall, hAdapt, hAt⟩

/-- Minimal installed core for `Nat.log2` (no `ResidentBigNumeric.allocateFunction` needed!). -/
structure Log2CoreInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
  closed : n.imports = []
  memory32 : n.memIs64 = false
  core : NatCoreInstalled sm n
  allocIdx : Nat
  oneLimbIdx : Nat
  allocFn : Wasm.Function
  oneLimbFn : Wasm.Function
  makeNatFn : Wasm.Function
  allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx
  oneLimbCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn
  allocFound : n.funcs[allocIdx]? = some allocFn
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  oneLimbFound : n.funcs[oneLimbIdx]? = some oneLimbFn
  makeNatAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeNatFn
  makeNatFound : n.funcs[core.makeNaturalIdx]? = some makeNatFn

/-- Minimal installed core for `Nat.land`, `Nat.lor`, and `Nat.shiftRight`. -/
structure BitwiseCoreInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
  base : Log2CoreInstalled sm n g
  oomIdx : Nat
  bigAllocIdx : Nat
  bigAllocFn : Wasm.Function
  oomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx
  bigAllocCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  bigAllocFound : n.funcs[bigAllocIdx]? = some bigAllocFn

private theorem log2CoreInstalled_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName)
    (hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName)
    (hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName)
    (hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName)
    (hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName) :
    Nonempty (Log2CoreInstalled art.linked (translated art.linked rows) g) := by
  have hKeptNum := compiled_numericCore_ships compiled
  have hKeptBig := compiled_bigCore_ships compiled
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocAt⟩ :=
    decoded_func_of_mem d frontier.allocator
  obtain ⟨mnIdx, mnAct, mnFn, hMnMem, hMnSame, hMnCall, hMnAdapt, hMnAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.makeNaturalFunction) (by simp [numericCoreHelpers]) hMN
  have hOneThere : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.allocateOneLimbName :=
    callee_mem_of_valid d.valid d.closed hMnMem (hMnSame.body ▸ (by decide +kernel))
  obtain ⟨oneIdx, oneAct, oneFn, _, hOneSame, hOneCall, hOneAdapt, hOneAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.allocateOneLimbFunction) (by simp [numericCoreHelpers]) hOneThere
  obtain ⟨vnIdx, vnAct, vnFn, hVnMem, hVnSame, hVnCall, hVnAdapt, hVnAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateNaturalFunction) (by simp [bigCoreHelpers]) hVN
  have hVC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  obtain ⟨vcIdx, vcAct, vcFn, _, hVcSame, hVcCall, hVcAdapt, hVcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateCommonFunction) (by simp [bigCoreHelpers]) hVC
  obtain ⟨ncIdx, ncAct, ncFn, _, hNcSame, hNcCall, hNcAdapt, hNcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalCountFunction) (by simp [bigCoreHelpers]) hNC
  obtain ⟨nlIdx, nlAct, nlFn, _, hNlSame, hNlCall, hNlAdapt, hNlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalLowFunction) (by simp [bigCoreHelpers]) hNL
  obtain ⟨nhIdx, nhAct, nhFn, _, hNhSame, hNhCall, hNhAdapt, hNhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalHighFunction) (by simp [bigCoreHelpers]) hNH
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    unfold Wasm.Module.memIs64 translated
    cases art.linked.memory <;> rfl
  let hCore : NatCoreInstalled art.linked (translated art.linked rows) := {
    validateCommonIdx := vcIdx, validateNaturalIdx := vnIdx,
    naturalCountIdx := ncIdx, naturalLowIdx := nlIdx, naturalHighIdx := nhIdx,
    makeNaturalIdx := mnIdx,
    validateCommonActual := vcAct, validateNaturalActual := vnAct,
    naturalLowActual := nlAct, naturalHighActual := nhAct,
    validateCommonFn := vcFn, validateNaturalFn := vnFn,
    naturalCountFn := ncFn, naturalLowFn := nlFn, naturalHighFn := nhFn,
    makeNaturalFn := mnFn,
    validateCommonSame := hVcSame, validateNaturalSame := hVnSame,
    naturalLowSame := hNlSame, naturalHighSame := hNhSame,
    validateCommonFound := hVcCall, validateNaturalFound := hVnCall,
    naturalCountFound := hNcCall, naturalLowFound := hNlCall, naturalHighFound := hNhCall,
    makeNaturalFound := hMnCall,
    validateCommonAdapted := hVcAdapt, validateNaturalAdapted := hVnAdapt,
    naturalCountAdapted := naturalCount_adapt_of_same hNcSame hNcAdapt,
    naturalLowAdapted := hNlAdapt, naturalHighAdapted := hNhAdapt,
    makeNaturalAdapted := makeNatural_adapt_of_same hMnSame hMnAdapt,
    validateCommonNotImp := by simp [hClosed], validateNaturalNotImp := by simp [hClosed],
    naturalCountNotImp := by simp [hClosed], naturalLowNotImp := by simp [hClosed],
    naturalHighNotImp := by simp [hClosed], makeNaturalNotImp := by simp [hClosed],
    validateCommonAt := by simpa [hClosed] using hVcAt,
    validateNaturalAt := by simpa [hClosed] using hVnAt,
    naturalCountAt := by simpa [hClosed] using hNcAt,
    naturalLowAt := by simpa [hClosed] using hNlAt,
    naturalHighAt := by simpa [hClosed] using hNhAt,
    makeNaturalAt := by simpa [hClosed] using hMnAt }
  have hMakeNatAt : (translated art.linked rows).funcs[hCore.makeNaturalIdx]? = some mnFn := hMnAt
  exact ⟨{
    closed := hClosed, memory32 := hMem32, core := hCore,
    allocIdx := allocIdx, oneLimbIdx := oneIdx,
    allocFn := allocFn, oneLimbFn := oneFn, makeNatFn := mnFn,
    allocCall := hAllocCall, oneLimbCall := hOneCall,
    allocAdapted := hAllocAdapt, allocFound := hAllocAt,
    oneLimbAdapted := allocateOneLimb_adapt_of_same hOneSame hOneAdapt,
    oneLimbFound := hOneAt,
    makeNatAdapted := makeNatural_adapt_of_same hMnSame hMnAdapt,
    makeNatFound := hMakeNatAt }⟩

private theorem bitwiseCoreInstalled_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName)
    (hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName)
    (hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName)
    (hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName)
    (hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName)
    (hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName) :
    Nonempty (BitwiseCoreInstalled art.linked (translated art.linked rows) g) := by
  obtain ⟨base⟩ := log2CoreInstalled_of_mem compiled d frontier hVN hNC hNL hNH hMN
  have hKeptBig := compiled_bigCore_ships compiled
  obtain ⟨baIdx, baAct, baFn, hBaMem, hBaSame, hBaCall, hBaAdapt, hBaAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.allocateFunction) (by simp [bigCoreHelpers]) hBA
  have hOomThere : ∃ h ∈ art.linked.functions, h.name = ResidentAllocator.oomTrapName :=
    callee_mem_of_valid d.valid d.closed hBaMem (hBaSame.body ▸ (by decide +kernel))
  obtain ⟨oomIdx, hOomCall⟩ := callIndex_of_mem_name d hOomThere
  exact ⟨{
    base := base, oomIdx := oomIdx, bigAllocIdx := baIdx, bigAllocFn := baFn,
    oomCall := hOomCall, bigAllocCall := hBaCall,
    bigAllocAdapted := bigAllocate_adapt_of_same hBaSame hBaAdapt,
    bigAllocFound := hBaAt }⟩

/-! ### 2a. Single-step `HelperInstalled` for `Nat.log2`, `Nat.lor`, `Nat.land`, `Nat.shiftRight` -/

private theorem mem_name_of_array_any {fs : Array FwFunction} {nm : Name}
    (h : fs.any (·.name == nm) = true) : ∃ f ∈ fs, f.name = nm := by
  obtain ⟨f, hMem, hEq⟩ := Array.any_eq_true'.mp h
  exact ⟨f, hMem, beq_iff_eq.mp hEq⟩

private theorem for_check_mem_name {xs : Array Name} {fs : Array FwFunction} {err : Type}
    (mkErr : Name → err) {u : PUnit}
    (hOk : (forIn (m := Except err) xs PUnit.unit fun name _ =>
        if (fs.any (·.name == name)) = true then Except.ok (ForInStep.yield PUnit.unit)
        else (Except.error (mkErr name) >>= fun (_ : PUnit) => Except.ok (ForInStep.yield PUnit.unit))) =
        Except.ok u) :
    ∀ name ∈ xs, ∃ f ∈ fs, f.name = name := by
  intro name hMem
  have hL : ∀ (l : List Name) (v : PUnit),
      (forIn (m := Except err) l PUnit.unit fun x _ =>
        if (fs.any (·.name == x)) = true then Except.ok (ForInStep.yield PUnit.unit)
        else (Except.error (mkErr x) >>= fun (_ : PUnit) => Except.ok (ForInStep.yield PUnit.unit))) =
        Except.ok v →
      ∀ x ∈ l, ∃ f ∈ fs, f.name = x := by
    intro l
    induction l with
    | nil => intro _ _ _ hx; cases hx
    | cons a as ih =>
      intro v h x hx
      simp only [List.forIn_cons] at h
      cases hAny : fs.any (·.name == a) with
      | false => simp [hAny, Bind.bind, Except.bind] at h
      | true =>
        simp only [hAny, ↓reduceIte, Bind.bind, Except.bind] at h
        rcases List.mem_cons.mp hx with rfl | hTail
        · exact mem_name_of_array_any hAny
        · exact ih v h x hTail
  have hArr : (forIn (m := Except err) xs.toList PUnit.unit fun x _ =>
      if (fs.any (·.name == x)) = true then Except.ok (ForInStep.yield PUnit.unit)
      else (Except.error (mkErr x) >>= fun (_ : PUnit) => Except.ok (ForInStep.yield PUnit.unit))) =
      Except.ok u := by
    have hEq := Array.forIn_toList (m := Except err) (xs := xs) (b := PUnit.unit)
      (f := fun x _ =>
        if (fs.any (·.name == x)) = true then Except.ok (ForInStep.yield PUnit.unit)
        else (Except.error (mkErr x) >>= fun (_ : PUnit) => Except.ok (ForInStep.yield PUnit.unit)))
    exact hEq.trans hOk
  exact hL xs.toList u hArr name (Array.mem_toList_iff.mpr hMem)

private theorem natShift_required_names {m out : FwModule} {nm : Name}
    (hRun : ResidentNatShift.internalizeAvailable m false = .ok out)
    (hNeed : (m.imports.any (·.declaration? == some ResidentNatShift.declaration) = true ∧
        nm ∈ #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
          ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
          ResidentBigNumeric.allocateName, ResidentNumeric.makeNaturalName]) ∨
      (m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) = true ∧
        nm ∈ #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
          ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
          ResidentNumeric.makeNaturalName])) :
    ∃ g ∈ out.functions, g.name = nm := by
  have hTrack : Track (W := fun _ => False) m.functions out.functions :=
    HelperStays.natShift m out hRun
  unfold ResidentNatShift.internalizeAvailable at hRun
  simp only [Bool.false_eq_true, ↓reduceIte] at hRun
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at hRun
  | true =>
    simp only [hMem, ↓reduceIte] at hRun
    have hNotBoth : (!(m.imports.any (·.declaration? == some ResidentNatShift.declaration)) &&
        !(m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) = false := by
      rcases hNeed with ⟨hSR, _⟩ | ⟨hL2, _⟩
      · simp [hSR]
      · simp [hL2]
    simp only [hNotBoth, Bool.false_eq_true, ↓reduceIte] at hRun
    obtain ⟨u, hFor, _⟩ := bind_ok hRun
    have hInM : ∃ f ∈ m.functions, f.name = nm := by
      have hReq := for_check_mem_name ResidentNatShift.LinkError.missingNumericHelper
        (xs := (if m.imports.any (·.declaration? == some ResidentNatShift.declaration) then
            #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
              ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
              ResidentBigNumeric.allocateName]
          else #[]) ++
         (if m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) then
            #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
              ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName]
          else #[]) ++
         #[ResidentNumeric.makeNaturalName]) (u := u) hFor
      apply hReq
      rcases hNeed with ⟨hSR, hNm⟩ | ⟨hL2, hNm⟩
      · simp only [hSR, ↓reduceIte, Array.mem_append]
        simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hNm
        rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl
        · left; left; simp
        · left; left; simp
        · left; left; simp
        · left; left; simp
        · left; left; simp
        · right; simp
      · simp only [hL2, ↓reduceIte, Array.mem_append]
        simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hNm
        rcases hNm with rfl | rfl | rfl | rfl | rfl
        · left; right; simp
        · left; right; simp
        · left; right; simp
        · left; right; simp
        · right; simp
    obtain ⟨f, hf, hNm⟩ := hInM
    obtain ⟨k, hLt, rfl⟩ := Array.mem_iff_getElem.mp hf
    obtain ⟨g, hAtOut, hLink⟩ := hTrack k _ (Array.getElem?_eq_getElem hLt)
    exact ⟨g, Array.mem_of_getElem? hAtOut, hLink.name.trans hNm⟩

private theorem natArith_required_names {m out : FwModule} {nm : Name}
    (hRun : ResidentNatArithmetic.internalizeAvailable m false = .ok out)
    (hNonEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)).isEmpty = false)
    (hNm : nm ∈ #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
        ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
        ResidentBigNumeric.allocateName, ResidentNumeric.makeNaturalName]) :
    ∃ g ∈ out.functions, g.name = nm := by
  have hTrack : Track (W := fun _ => False) m.functions out.functions :=
    HelperStays.natArithmetic m out hRun
  unfold ResidentNatArithmetic.internalizeAvailable at hRun
  simp only [Bool.false_eq_true, ↓reduceIte] at hRun
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at hRun
  | true =>
    simp only [hMem, ↓reduceIte, hNonEmpty, Bool.false_eq_true] at hRun
    obtain ⟨u, hFor, _⟩ := bind_ok hRun
    have hInM : ∃ f ∈ m.functions, f.name = nm := by
      have hReq := for_check_mem_name ResidentNatArithmetic.LinkError.missingHelper
        (xs := #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
          ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
          ResidentBigNumeric.allocateName, ResidentBigNumeric.compareName,
          ResidentBigNumeric.externalName `Nat.add, ResidentBigNumeric.externalName `Nat.sub,
          ResidentNumeric.makeNaturalName, ResidentReferenceCount.incrementOnceName,
          ResidentRelease.decrementOnceName]) (u := u) hFor
      apply hReq
      simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hNm ⊢
      rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    obtain ⟨f, hf, hEq⟩ := hInM
    obtain ⟨k, hLt, rfl⟩ := Array.mem_iff_getElem.mp hf
    obtain ⟨g, hAtOut, hLink⟩ := hTrack k _ (Array.getElem?_eq_getElem hLt)
    exact ⟨g, Array.mem_of_getElem? hAtOut, hLink.name.trans hEq⟩

section NatShiftStepAt
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift

private theorem natShift_internalize_extract {m out : FwModule}
    (hRun : ResidentNatShift.internalizeAvailable m false = .ok out)
    (hNotBoth : (!(m.imports.any (·.declaration? == some ResidentNatShift.declaration)) &&
        !(m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) = false) :
    ∃ fs, ResidentCallSite.rewriteModuleFunctions
        (if m.imports.any (·.declaration? == some ResidentNatShift.declaration) then
          ResidentNatShift.callSiteRewrites else #[]) m = .ok fs ∧
      out.functions =
        (let sr := m.imports.any (·.declaration? == some ResidentNatShift.declaration)
         let l2 := m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration)
         let linked := fs.map fun candidate =>
           { candidate with body := candidate.body.map (rewriteInstruction sr l2) }
         let f1 := if sr then linked.push ResidentNatShift.function else linked
         if l2 then f1.push ResidentNatShift.log2Function else f1) := by
  obtain ⟨fs, hRw, hFns⟩ := natShift_internalizeAvailable_extract hRun hNotBoth
  exact ⟨fs, CompiledAbi.mapError_ok hRw, hFns⟩

private theorem natShift_log2_stepAt {m out : FwModule}
    (ok : applyStep false .natShiftAvailable m = .ok out) :
    StepAt (fun p fs => p = [.call (.declaration ResidentNatShift.log2HelperName)] ∧
        fs = [ResidentNatShift.log2Function]) (.declaration ``Nat.log2) m out := by
  have hRun : ResidentNatShift.internalizeAvailable m false = .ok out := CompiledAbi.mapError_ok ok
  cases hL2 : m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) with
  | false =>
    have hId : CodeSlots [.call (.declaration ``Nat.log2)] [.call (.declaration ``Nat.log2)]
        m.functions out.functions := by
      cases hSR : m.imports.any (·.declaration? == some ResidentNatShift.declaration) with
      | false =>
        unfold ResidentNatShift.internalizeAvailable at hRun
        simp only [Bool.false_eq_true, ↓reduceIte] at hRun
        cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
        | false => simp [hMem, Bind.bind, Except.bind] at hRun
        | true =>
          simp only [hMem, ↓reduceIte, hSR, hL2, Bool.not_false, Bool.and_self,
            pure, Except.pure] at hRun
          cases hRun; exact CodeSlots.refl _ _
      | true =>
        obtain ⟨fs, hRw, hFns⟩ := natShift_internalize_extract hRun (by simp [hSR])
        rw [hFns]; simp only [hSR, hL2, Bool.false_eq_true, ↓reduceIte] at hRw ⊢
        have hNone : ResidentNatShift.callSiteRewrites.find? (·.target == .declaration ``Nat.log2) = none := by
          rw [Array.find?_eq_none]
          intro x hx hEq
          simp only [ResidentNatShift.callSiteRewrites, Array.mem_def,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; have := beq_iff_eq.mp hEq; injection this with hN; exact absurd hN (by decide)
        have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.log2)
          (dstCode := [.call (.declaration ``Nat.log2)]) (by rw [hNone]) hRw
        have hS2 : CodeSlots [.call (.declaration ``Nat.log2)] [.call (.declaration ``Nat.log2)]
            fs (fs.map fun c => { c with body := c.body.map (rewriteInstruction true false) }) :=
          CodeSlots.of_map
            (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteInstruction, Instruction.mapCalls, ResidentNatShift.declaration,
              ResidentNatShift.log2Declaration]) fs
        have hPush : ∀ (a : Array FwFunction) (x : FwFunction), a.push x = a ++ #[x] := fun _ _ => by simp
        rw [hPush]
        exact CodeSlots.append _ (CodeSlots.trans hS1 hS2)
    refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hId i f at_
    exact ⟨g, there, (slot cells).2⟩
  | true =>
    have hMem : ResidentNatShift.log2Function ∈ out.functions :=
      (natShiftRight_step_installs ok).2 hL2
    have hRoot : Rooted out.functions ResidentNatShift.log2Function := by
      refine ⟨⟨_, hMem, .refl _⟩, natLog2_invariants.settled, ?_, natLog2_invariants.helper, by decide⟩
      exact natLog2_callees.imp (fun nm hNm => by
        refine natShift_required_names hRun (.inr ⟨hL2, ?_⟩)
        rcases hNm with rfl | rfl | rfl | rfl | rfl <;> simp) _
    obtain ⟨fs, hRw, hFns⟩ := natShift_internalize_extract hRun (by simp [hL2])
    set sr := m.imports.any (·.declaration? == some ResidentNatShift.declaration)
    have hAway : (if sr then ResidentNatShift.callSiteRewrites else #[]).find?
        (·.target == .declaration ``Nat.log2) = none := by
      rw [Array.find?_eq_none]
      intro x hx hEq
      split at hx
      · simp only [ResidentNatShift.callSiteRewrites, Array.mem_def,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; have := beq_iff_eq.mp hEq; injection this with hN; exact absurd hN (by decide)
      · simp at hx
    have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.log2)
      (dstCode := [.call (.declaration ``Nat.log2)]) (by rw [hAway]) hRw
    have hS2 : CodeSlots [.call (.declaration ``Nat.log2)]
        [.call (.declaration ResidentNatShift.log2HelperName)]
        fs (fs.map fun c => { c with body := c.body.map (rewriteInstruction sr true) }) :=
      CodeSlots.of_map
        (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
        (fun l => by
          cases sr <;>
            simp [rewriteInstruction, Instruction.mapCalls, ResidentNatShift.declaration, ResidentNatShift.log2Declaration]) fs
    have hOut : CodeSlots [.call (.declaration ``Nat.log2)]
        [.call (.declaration ResidentNatShift.log2HelperName)] m.functions out.functions := by
      rw [hFns]; simp only [hL2, ↓reduceIte]
      have hC := CodeSlots.trans hS1 hS2
      have hP : ∀ (a : Array FwFunction) (x : FwFunction), a.push x = a ++ #[x] := fun _ _ => by simp
      cases hSR : sr with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hP]; rw [hSR] at hC; exact CodeSlots.append _ hC
      | true =>
        simp only [↓reduceIte]
        rw [hP, hP]; rw [hSR] at hC; exact CodeSlots.append _ (CodeSlots.append _ hC)
    refine ⟨_, .inr ⟨[ResidentNatShift.log2Function], ⟨rfl, rfl⟩, by simpa using hRoot,
      by simp [Calls, CallsOne, ResidentNatShift.log2Function]⟩, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hOut i f at_
    exact ⟨g, there, (slot cells).2⟩

/-- `HelperInstalled` for `Nat.log2` (out-of-line, `.natShiftAvailable`). -/
def log2Installed : HelperInstalled (· = .declaration ``Nat.log2)
    (fun _ _ p fs => p = [.call (.declaration ResidentNatShift.log2HelperName)] ∧
      fs = [ResidentNatShift.log2Function]) :=
  .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (start := fun _ _ _ => ⟨trivial, trivial⟩)
    (step := by
      rintro _ _ rfl s nc light _ m out _ ok
      by_cases hS : s = .natShiftAvailable
      · subst hS; exact natShift_log2_stepAt ok
      · have hId := natLog2_other_step_slots_id nc light hS ok
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there ResidentNatShift.log2Function rfl)

private theorem natShift_shiftRight_stepAt {m out : FwModule}
    (ok : applyStep false .natShiftAvailable m = .ok out) :
    StepAt (fun p fs => p = shiftRightCallSiteRewrite.body ∧
        fs = [ResidentNatShift.function]) (.declaration ``Nat.shiftRight) m out := by
  have hRun : ResidentNatShift.internalizeAvailable m false = .ok out := CompiledAbi.mapError_ok ok
  cases hSR : m.imports.any (·.declaration? == some ResidentNatShift.declaration) with
  | false =>
    have hId : CodeSlots [.call (.declaration ``Nat.shiftRight)] [.call (.declaration ``Nat.shiftRight)]
        m.functions out.functions := by
      cases hL2 : m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) with
      | false =>
        unfold ResidentNatShift.internalizeAvailable at hRun
        simp only [Bool.false_eq_true, ↓reduceIte] at hRun
        cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
        | false => simp [hMem, Bind.bind, Except.bind] at hRun
        | true =>
          simp only [hMem, ↓reduceIte, hSR, hL2, Bool.not_false, Bool.and_self,
            pure, Except.pure] at hRun
          cases hRun; exact CodeSlots.refl _ _
      | true =>
        obtain ⟨fs, hRw, hFns⟩ := natShift_internalize_extract hRun (by simp [hL2])
        rw [hFns]; simp only [hSR, hL2, Bool.false_eq_true, ↓reduceIte] at hRw ⊢
        have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.shiftRight)
          (dstCode := [.call (.declaration ``Nat.shiftRight)]) (by simp) hRw
        have hS2 : CodeSlots [.call (.declaration ``Nat.shiftRight)]
            [.call (.declaration ``Nat.shiftRight)]
            fs (fs.map fun c => { c with body := c.body.map (rewriteInstruction false true) }) :=
          CodeSlots.of_map
            (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteInstruction, Instruction.mapCalls, ResidentNatShift.declaration,
              ResidentNatShift.log2Declaration]) fs
        have hP : ∀ (a : Array FwFunction) (x : FwFunction), a.push x = a ++ #[x] := fun _ _ => by simp
        rw [hP]; exact CodeSlots.append _ (CodeSlots.trans hS1 hS2)
    refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hId i f at_
    exact ⟨g, there, (slot cells).2⟩
  | true =>
    have hMem : ResidentNatShift.function ∈ out.functions :=
      (natShiftRight_step_installs ok).1 hSR
    have hRoot : Rooted out.functions ResidentNatShift.function := by
      refine ⟨⟨_, hMem, .refl _⟩, natShiftRight_invariants.settled, ?_,
        natShiftRight_invariants.helper, by decide⟩
      exact natShiftRight_callees.imp (fun nm hNm => by
        refine natShift_required_names hRun (.inl ⟨hSR, ?_⟩)
        rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) _
    have hCallsBody : Calls (fun nm => nm = ResidentNatShift.function.name) shiftRightCallSiteRewrite.body := by
      simp [shiftRightCallSiteRewrite, boxImmediateRaw, Calls, CallsOne, ResidentNatShift.function]
    obtain ⟨fs, hRw, hFns⟩ := natShift_internalize_extract hRun (by simp [hSR])
    set l2 := m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration)
    simp only [hSR, ↓reduceIte] at hRw
    have hFind : ResidentNatShift.callSiteRewrites.find? (·.target == .declaration ``Nat.shiftRight) =
        some shiftRightCallSiteRewrite := by
      simp [ResidentNatShift.callSiteRewrites, shiftRightCallSiteRewrite, ResidentNatShift.declaration]
    have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.shiftRight)
      (dstCode := shiftRightCallSiteRewrite.body) (by rw [hFind]) hRw
    have hCallsHelper : Calls (fun nm => isHelper nm = true) shiftRightCallSiteRewrite.body :=
      hCallsBody.imp (fun _ eq => by rw [eq]; exact natShiftRight_invariants.helper) _
    have hS2 : CodeSlots shiftRightCallSiteRewrite.body shiftRightCallSiteRewrite.body
        fs (fs.map fun c => { c with body := c.body.map (rewriteInstruction true l2) }) :=
      CodeSlots.of_track hCallsHelper (Track.map (W := fun _ => False) (shift_rewrites _ _))
    have hOut : CodeSlots [.call (.declaration ``Nat.shiftRight)] shiftRightCallSiteRewrite.body
        m.functions out.functions := by
      rw [hFns]; simp only [hSR, ↓reduceIte]
      have hC := CodeSlots.trans hS1 hS2
      have hP : ∀ (a : Array FwFunction) (x : FwFunction), a.push x = a ++ #[x] := fun _ _ => by simp
      cases hL2 : l2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hP]; rw [hL2] at hC; exact CodeSlots.append _ hC
      | true =>
        simp only [↓reduceIte]
        rw [hP, hP]; rw [hL2] at hC; exact CodeSlots.append _ (CodeSlots.append _ hC)
    refine ⟨_, .inr ⟨[ResidentNatShift.function], ⟨rfl, rfl⟩, by simpa using hRoot,
      by simpa using hCallsBody⟩, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hOut i f at_
    exact ⟨g, there, (slot cells).2⟩

/-- `HelperInstalled` for `Nat.shiftRight` (inline-cold, `.natShiftAvailable`). -/
def shiftRightInstalled : HelperInstalled (· = .declaration ``Nat.shiftRight)
    (fun _ _ p fs => p = shiftRightCallSiteRewrite.body ∧
      fs = [ResidentNatShift.function]) :=
  .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (start := fun _ _ _ => ⟨trivial, trivial⟩)
    (step := by
      rintro _ _ rfl s nc light _ m out _ ok
      by_cases hS : s = .natShiftAvailable
      · subst hS; exact natShift_shiftRight_stepAt ok
      · have hId := natArith_other_step_slots_id (n := ``Nat.shiftRight) (by simp [NatArithDecl])
          nc light (fun _ => hS) (fun h => by exact absurd h (by decide))
          (fun h => by exact absurd h (by decide)) ok
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there ResidentNatShift.function rfl)

end NatShiftStepAt

section NatArithStepAt
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic

private theorem natArith_present_nonempty {m : FwModule} {d : Name}
    (hMem : d ∈ ResidentNatArithmetic.externalDeclarations)
    (hImp : m.imports.any (·.declaration? == some d) = true) :
    (ResidentNatArithmetic.externalDeclarations.filter fun x =>
      m.imports.any (·.declaration? == some x)).isEmpty = false := by
  have hIn : d ∈ ResidentNatArithmetic.externalDeclarations.filter fun x =>
      m.imports.any (·.declaration? == some x) := Array.mem_filter.mpr ⟨hMem, hImp⟩
  have hPos := Array.size_pos_of_mem hIn
  cases hE : (ResidentNatArithmetic.externalDeclarations.filter fun x =>
      m.imports.any (·.declaration? == some x)).isEmpty
  · rfl
  · have hZ := Array.isEmpty_iff_size_eq_zero.mp hE; omega

private theorem natArith_lor_stepAt {m out : FwModule}
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    StepAt (fun p fs => p = [.call (.declaration ResidentNatArithmetic.lorFunction.name)] ∧
        fs = [ResidentNatArithmetic.lorFunction]) (.declaration ``Nat.lor) m out := by
  have hRun : ResidentNatArithmetic.internalizeAvailable m false = .ok out := CompiledAbi.mapError_ok ok
  cases hLor : m.imports.any (·.declaration? == some ``Nat.lor) with
  | false =>
    have hId : CodeSlots [.call (.declaration ``Nat.lor)] [.call (.declaration ``Nat.lor)]
        m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hMem, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hMem, ↓reduceIte] at hRun
        cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)).isEmpty with
        | true =>
          simp only [hEmpty, ↓reduceIte, pure, Except.pure] at hRun
          cases hRun; exact CodeSlots.refl _ _
        | false =>
          simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hRun
          obtain ⟨_, _, rest⟩ := bind_ok hRun
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨fs, hRw, finish⟩ := bind_ok rest
          cases finish
          set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)
          have hNoCont : present.contains ``Nat.lor = false := by
            cases hC : present.contains ``Nat.lor with
            | false => rfl
            | true =>
              have hM := Array.contains_iff_mem.mp hC
              have hI := (Array.mem_filter.mp hM).2
              rw [hLor] at hI; cases hI
          have hAway : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false).find? (·.target == .declaration ``Nat.lor) = none := by
            rw [Array.find?_eq_none]
            intro x hx hEq
            have hM := (Array.mem_filter.mp hx).1
            simp only [ResidentNatArithmetic.callSiteRewrites, Array.mem_def,
              List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with rfl | rfl | rfl <;>
              (have := beq_iff_eq.mp hEq; injection this with hN; exact absurd hN (by decide))
          have hRw' : ResidentCallSite.rewriteModuleFunctions
              (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
                match rw.target with
                | .declaration d => present.contains d
                | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
          have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.lor)
            (dstCode := [.call (.declaration ``Nat.lor)])
            (by rw [hAway]) hRw'
          have hS2 : CodeSlots [.call (.declaration ``Nat.lor)] [.call (.declaration ``Nat.lor)]
              fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
            CodeSlots.of_map
              (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
              (fun l => by simp only [List.map_cons, List.map_nil, rewriteInstruction, Instruction.mapCalls, hNoCont,
                Bool.false_eq_true, ↓reduceIte]) fs
          exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hId i f at_
    exact ⟨g, there, (slot cells).2⟩
  | true =>
    have hNonEmpty := natArith_present_nonempty
      (by simp [ResidentNatArithmetic.externalDeclarations]) hLor
    have hMem : ResidentNatArithmetic.lorFunction ∈ out.functions :=
      (natArithmetic_step_installs ok).2.1 hLor
    have hRoot : Rooted out.functions ResidentNatArithmetic.lorFunction := by
      refine ⟨⟨_, hMem, .refl _⟩, natLor_invariants.settled, ?_, natLor_invariants.helper, by decide⟩
      exact natLor_callees.imp (fun nm hNm => by
        refine natArith_required_names hRun hNonEmpty ?_
        rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) _
    have hOut : CodeSlots [.call (.declaration ``Nat.lor)]
        [.call (.declaration ResidentNatArithmetic.lorFunction.name)] m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hM : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hM, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hM, ↓reduceIte, hNonEmpty, Bool.false_eq_true] at hRun
        obtain ⟨_, _, rest⟩ := bind_ok hRun
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨fs, hRw, finish⟩ := bind_ok rest
        cases finish
        set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
          m.imports.any (·.declaration? == some d)
        have hCont : present.contains ``Nat.lor = true :=
          Array.contains_iff_mem.mpr (Array.mem_filter.mpr
            ⟨by simp [ResidentNatArithmetic.externalDeclarations], hLor⟩)
        have hAway : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
            match rw.target with
            | .declaration d => present.contains d
            | .runtime _ => false).find? (·.target == .declaration ``Nat.lor) = none := by
          rw [Array.find?_eq_none]
          intro x hx hEq
          have hMF := (Array.mem_filter.mp hx).1
          simp only [ResidentNatArithmetic.callSiteRewrites, Array.mem_def,
            List.mem_cons, List.not_mem_nil, or_false] at hMF
          rcases hMF with rfl | rfl | rfl <;>
            (have := beq_iff_eq.mp hEq; injection this with hN; exact absurd hN (by decide))
        have hRw' : ResidentCallSite.rewriteModuleFunctions
            (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
        have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.lor)
          (dstCode := [.call (.declaration ``Nat.lor)])
          (by rw [hAway]) hRw'
        have hS2 : CodeSlots [.call (.declaration ``Nat.lor)]
            [.call (.declaration ResidentNatArithmetic.lorFunction.name)]
            fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          CodeSlots.of_map
            (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
            (fun l => by
              simp only [List.map_cons, List.map_nil, rewriteInstruction, Instruction.mapCalls, hCont, ↓reduceIte]
              rfl) fs
        exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨_, .inr ⟨[ResidentNatArithmetic.lorFunction], ⟨rfl, rfl⟩, by simpa using hRoot,
      by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hOut i f at_
    exact ⟨g, there, (slot cells).2⟩

/-- `HelperInstalled` for `Nat.lor` (out-of-line, `.natArithmeticAvailable`). -/
def lorInstalled : HelperInstalled (· = .declaration ``Nat.lor)
    (fun _ _ p fs => p = [.call (.declaration ResidentNatArithmetic.lorFunction.name)] ∧
      fs = [ResidentNatArithmetic.lorFunction]) :=
  .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (start := fun _ _ _ => ⟨trivial, trivial⟩)
    (step := by
      rintro _ _ rfl s nc light _ m out _ ok
      by_cases hS : s = .natArithmeticAvailable
      · subst hS; exact natArith_lor_stepAt ok
      · have hId := natLor_other_step_slots_id nc light hS ok
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there ResidentNatArithmetic.lorFunction rfl)

private theorem natArith_land_stepAt {m out : FwModule}
    (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    StepAt (fun p fs => p = landCallSiteRewrite.body ∧
        fs = [ResidentNatArithmetic.landFunction]) (.declaration ``Nat.land) m out := by
  have hRun : ResidentNatArithmetic.internalizeAvailable m false = .ok out := CompiledAbi.mapError_ok ok
  cases hLand : m.imports.any (·.declaration? == some ``Nat.land) with
  | false =>
    have hId : CodeSlots [.call (.declaration ``Nat.land)] [.call (.declaration ``Nat.land)]
        m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hMem, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hMem, ↓reduceIte] at hRun
        cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)).isEmpty with
        | true =>
          simp only [hEmpty, ↓reduceIte, pure, Except.pure] at hRun
          cases hRun; exact CodeSlots.refl _ _
        | false =>
          simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hRun
          obtain ⟨_, _, rest⟩ := bind_ok hRun
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨_, _, rest⟩ := bind_ok rest
          obtain ⟨fs, hRw, finish⟩ := bind_ok rest
          cases finish
          set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
            m.imports.any (·.declaration? == some d)
          have hNoCont : present.contains ``Nat.land = false := by
            cases hC : present.contains ``Nat.land with
            | false => rfl
            | true =>
              have hM := Array.contains_iff_mem.mp hC
              have hI := (Array.mem_filter.mp hM).2
              rw [hLand] at hI; cases hI
          have hAway : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false).find? (·.target == .declaration ``Nat.land) = none := by
            rw [Array.find?_eq_none]
            intro x hx hEq
            have ⟨_, hPred⟩ := Array.mem_filter.mp hx
            have hTgt : x.target = .declaration ``Nat.land := beq_iff_eq.mp hEq
            rw [hTgt] at hPred
            simp only [hNoCont] at hPred
            cases hPred
          have hRw' : ResidentCallSite.rewriteModuleFunctions
              (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
                match rw.target with
                | .declaration d => present.contains d
                | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
          have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.land)
            (dstCode := [.call (.declaration ``Nat.land)])
            (by rw [hAway]) hRw'
          have hS2 : CodeSlots [.call (.declaration ``Nat.land)] [.call (.declaration ``Nat.land)]
              fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
            CodeSlots.of_map
              (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
              (fun l => by simp only [List.map_cons, List.map_nil, rewriteInstruction, Instruction.mapCalls, hNoCont,
                Bool.false_eq_true, ↓reduceIte]) fs
          exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hId i f at_
    exact ⟨g, there, (slot cells).2⟩
  | true =>
    have hNonEmpty := natArith_present_nonempty
      (by simp [ResidentNatArithmetic.externalDeclarations]) hLand
    have hMem : ResidentNatArithmetic.landFunction ∈ out.functions :=
      (natArithmetic_step_installs ok).1 hLand
    have hRoot : Rooted out.functions ResidentNatArithmetic.landFunction := by
      refine ⟨⟨_, hMem, .refl _⟩, natLand_invariants.settled, ?_, natLand_invariants.helper, by decide⟩
      exact natLand_callees.imp (fun nm hNm => by
        refine natArith_required_names hRun hNonEmpty ?_
        rcases hNm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) _
    have hCallsBody : Calls (fun nm => nm = ResidentNatArithmetic.landFunction.name) landCallSiteRewrite.body := by
      simp [landCallSiteRewrite, binaryPrefix, binaryImmediateTest, retypeTaggedWord, binaryFallback,
        Calls, CallsOne, ResidentNatArithmetic.landFunction]
    have hOut : CodeSlots [.call (.declaration ``Nat.land)] landCallSiteRewrite.body
        m.functions out.functions := by
      unfold ResidentNatArithmetic.internalizeAvailable at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      cases hM : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hM, Bind.bind, Except.bind] at hRun
      | true =>
        simp only [hM, ↓reduceIte, hNonEmpty, Bool.false_eq_true] at hRun
        obtain ⟨_, _, rest⟩ := bind_ok hRun
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨_, _, rest⟩ := bind_ok rest
        obtain ⟨fs, hRw, finish⟩ := bind_ok rest
        cases finish
        set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
          m.imports.any (·.declaration? == some d)
        have hCont : present.contains ``Nat.land = true :=
          Array.contains_iff_mem.mpr (Array.mem_filter.mpr
            ⟨by simp [ResidentNatArithmetic.externalDeclarations], hLand⟩)
        have hFind : (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
            match rw.target with
            | .declaration d => present.contains d
            | .runtime _ => false).find? (·.target == .declaration ``Nat.land) =
            some landCallSiteRewrite := by
          set arr := ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
            match rw.target with
            | .declaration d => present.contains d
            | .runtime _ => false
          have hL : arr.toList =
              landCallSiteRewrite ::
                ([ResidentNatArithmetic.callSiteRewrites[1],
                  ResidentNatArithmetic.callSiteRewrites[2]].filter fun rw =>
                  match rw.target with
                  | .declaration d => present.contains d
                  | .runtime _ => false) := by
            rw [Array.toList_filter]
            change ([landCallSiteRewrite, ResidentNatArithmetic.callSiteRewrites[1],
              ResidentNatArithmetic.callSiteRewrites[2]].filter _) = _
            simp only [List.filter_cons, landCallSiteRewrite, hCont, ↓reduceIte]
          have hPos : 0 < arr.size := by rw [← Array.length_toList, hL]; simp
          have hAt0 : arr[0]'hPos = landCallSiteRewrite := by
            have hGet : arr.toList[0]'(by rw [Array.length_toList]; exact hPos) = arr[0]'hPos :=
              Array.getElem_toList hPos
            have hList0 : arr.toList[0]? = some landCallSiteRewrite := by rw [hL]; rfl
            rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hPos)] at hList0
            exact hGet.symm.trans (Option.some.inj hList0)
          rw [Array.find?_eq_some_iff_getElem]
          exact ⟨by simp [landCallSiteRewrite],
            ⟨0, hPos, hAt0, fun j hj => by omega⟩⟩
        have hRw' : ResidentCallSite.rewriteModuleFunctions
            (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
              match rw.target with
              | .declaration d => present.contains d
              | .runtime _ => false) m = .ok fs := CompiledAbi.mapError_ok hRw
        have hS1 := CodeSlots.of_callSite_rewrite (n := ``Nat.land)
          (dstCode := landCallSiteRewrite.body)
          (by rw [hFind]) hRw'
        have hCallsHelper : Calls (fun nm => isHelper nm = true) landCallSiteRewrite.body :=
          hCallsBody.imp (fun _ eq => by rw [eq]; exact natLand_invariants.helper) _
        have hS2 : CodeSlots landCallSiteRewrite.body landCallSiteRewrite.body
            fs (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          CodeSlots.of_track hCallsHelper
            (Track.map (W := fun _ => False)
              (ResidentNatArithmetic_rewrites (absent_filter NatArithmetic_none _)))
        exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans hS1 hS2))
    refine ⟨_, .inr ⟨[ResidentNatArithmetic.landFunction], ⟨rfl, rfl⟩, by simpa using hRoot,
      by simpa using hCallsBody⟩, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := hOut i f at_
    exact ⟨g, there, (slot cells).2⟩

/-- `HelperInstalled` for `Nat.land` (inline-cold, `.natArithmeticAvailable`). -/
def landInstalled : HelperInstalled (· = .declaration ``Nat.land)
    (fun _ _ p fs => p = landCallSiteRewrite.body ∧
      fs = [ResidentNatArithmetic.landFunction]) :=
  .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (start := fun _ _ _ => ⟨trivial, trivial⟩)
    (step := by
      rintro _ _ rfl s nc light _ m out _ ok
      by_cases hS : s = .natArithmeticAvailable
      · subst hS; exact natArith_land_stepAt ok
      · have hId := natArith_other_step_slots_id (n := ``Nat.land) (by simp [NatArithDecl])
          nc light (fun h => by exact absurd h (by decide)) (fun _ => hS)
          (fun h => by exact absurd h (by decide)) ok
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, rfl⟩ _ there
      exact there ResidentNatArithmetic.landFunction rfl)

end NatArithStepAt

/-- Scratch locals for `Nat.land`. -/
def landScratch : CallTarget → List FVarId
  | .declaration `Nat.land => [inlineLeftLocal, inlineRightLocal, landInlineResultLocal]
  | _ => []

/-- Scratch locals for `Nat.shiftRight`. -/
def shiftRightScratch : CallTarget → List FVarId
  | .declaration `Nat.shiftRight =>
    [inlineValueLocal, inlineCountParamLocal, inlineCountLocal, shiftRightInlineResultLocal]
  | _ => []

private theorem policy_has_natArithmetic (art : BinaryArtifact) (entries : Array Name) :
    .natArithmeticAvailable ∈ (Linker.artifactFrontPolicy art entries).steps := by
  simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.closedApplicationFamilySteps]

private theorem policy_has_natShift (art : BinaryArtifact) (entries : Array Name) :
    .natShiftAvailable ∈ (Linker.artifactFrontPolicy art entries).steps := by
  simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.closedApplicationFamilySteps]

theorem landReserved {t : CallTarget} {v : FVarId} (mem : v ∈ landScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold landScratch at mem
  split at mem
  · refine ⟨.natArithmeticAvailable, policy_has_natArithmetic art entries,
      landCallSiteRewrite, ?_, rfl, ?_⟩
    · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentNatArithmetic.callSiteRewrites]
    · simp only [landCallSiteRewrite, Array.mem_def, Array.toList_map, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact mem
  · cases mem

theorem shiftRightReserved {t : CallTarget} {v : FVarId} (mem : v ∈ shiftRightScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold shiftRightScratch at mem
  split at mem
  · refine ⟨.natShiftAvailable, policy_has_natShift art entries,
      shiftRightCallSiteRewrite, ?_, rfl, ?_⟩
    · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentNatShift.callSiteRewrites]
    · simp only [shiftRightCallSiteRewrite, Array.mem_def, Array.toList_map, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact mem
  · cases mem

end LinkerShipping

/-! ## Section 3: Allocating & OOM Wasm Refinement for `Nat.log2`, `Nat.lor`, `Nat.land`, `Nat.shiftRight` -/

section AllocatingRefinement

/-! ### 3a. `Nat.log2` allocating & OOM refinement -/

/-- Execute the prefix of `ResidentNatShift.log2Function` up to right before
`.call core.makeNaturalIdx`, producing the exact 64-bit halves of `x.log2` on the stack. -/
private theorem wp_log2_prefix {sm : FwModule} {n : Wasm.Module}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Store Unit} {w : Word32} {x : Nat}
    {loc : Wasm.Locals} {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    (hMem : ResidentMemoryRel t b.mem)
    (hRep : NaturalRep t w x)
    (hPLen : loc.params.length = 1)
    (hLLen : loc.locals.length = 10)
    (hG0 : loc.get 0 = some (.i32 (UInt32.ofNat w.value)))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = 1 → loc'.locals.length = 10 →
      Wasm.wp n (.call core.makeNaturalIdx :: rest) Q b
        { loc' with values := [.i32 ((UInt64.ofNat x.log2) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat x.log2).toUInt32] } {}) :
    Wasm.wp n ([
      .localGet 0, .call core.validateNaturalIdx,
      .localGet 0, .call core.naturalCountIdx, .localSet 1,
      .localGet 1, .const 1, .sub, .localSet 2,
      .localGet 0, .localGet 2, .call core.naturalHighIdx, .localSet 3,
      .localGet 3, .const 0, .eq,
      .iff 0 0 [
        .localGet 0, .localGet 2, .call core.naturalLowIdx, .localSet 3,
        .const 0, .localSet 4] [
        .const 32, .localSet 4],
      .loop 0 0 log2LoopBodyProgram,
      .localGet 2, .extendUI32, .constI64 6, .shlI64,
      .localGet 4, .extendUI32, .orI64, .localSet 5,
      .localGet 5, .wrapI64, .localSet 6,
      .localGet 5, .constI64 32, .shrUI64, .wrapI64, .localSet 7,
      .localGet 6, .localGet 7, .call core.makeNaturalIdx] ++ rest)
      Q b { loc with values := [] } {} := by
  let limbs := naturalLimbs x
  let k := limbs.length
  have hKPos : 0 < k := naturalLimbs_length_pos x
  have hKLtMax : k < 536870908 := naturalRep_limbCount_lt_max hMem hRep
  have hKLt32 : k < UInt32.size := by change k < 4294967296; omega
  have hKSub : UInt32.ofNat k - 1 = UInt32.ofNat (k - 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le (UInt32.ofNat k) 1 (by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hKLt32]; change 1 ≤ k; omega),
      UInt32.toNat_ofNat_of_lt' hKLt32, UInt32.toNat_ofNat_of_lt' (by omega)]
    rfl
  let top : UInt64 := limbs[k - 1]'(by omega)
  have hTopAt : (naturalLimbs x)[k - 1]? = some top := List.getElem?_eq_getElem (by change k - 1 < k; omega)
  let lo : UInt32 := top.toUInt32
  let hi : UInt32 := (top >>> 32).toUInt32
  have hArith := nat_log2_of_naturalLimbs x
  have hLog2Eq : x.log2 = 64 * (k - 1) + (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) := by
    simpa [k, limbs, top, lo, hi] using hArith.1
  have hBitLt : (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) < 64 := by
    simpa [k, limbs, top, lo, hi] using hArith.2
  have hRes64Eq :
      (UInt64.ofNat (UInt32.ofNat (k - 1)).toNat <<< (6 % 64 : UInt64)) |||
        UInt64.ofNat ((if hi = 0 then (0 : UInt32) + UInt32.ofNat lo.toNat.log2
          else (32 : UInt32) + UInt32.ofNat hi.toNat.log2)).toNat =
      UInt64.ofNat x.log2 := by
    have hK1 : (UInt32.ofNat (k - 1)).toNat = k - 1 := UInt32.toNat_ofNat_of_lt' (by omega)
    have hBC : ((if hi = 0 then (0 : UInt32) + UInt32.ofNat lo.toNat.log2
        else (32 : UInt32) + UInt32.ofNat hi.toNat.log2)).toNat =
        if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2 := by
      split
      · simp only [UInt32.zero_add]
        have hLt : lo.toNat.log2 < 64 := by
          have : lo.toNat < 2 ^ 32 := lo.toNat_lt
          by_cases hZ : lo.toNat = 0
          · simp [hZ]
          · exact Nat.lt_trans ((Nat.log2_lt hZ).mpr this) (by decide)
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_trans hLt (by decide))
      · have hLt : hi.toNat.log2 < 32 := by
          have : hi.toNat < 2 ^ 32 := hi.toNat_lt
          by_cases hZ : hi.toNat = 0
          · simp [hZ]
          · exact (Nat.log2_lt hZ).mpr this
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans hLt (by decide))]
        change (32 + hi.toNat.log2) % 4294967296 = 32 + hi.toNat.log2
        exact Nat.mod_eq_of_lt (by omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hK1, hBC, hLog2Eq]
    have h6 : (6 % 64 : UInt64).toNat % 64 = 6 := rfl
    rw [h6]
    have hK1Lt64 : k - 1 < UInt64.size := Nat.lt_trans (by omega : k - 1 < 536870908) (by decide)
    have hBCLt64 : (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) < UInt64.size :=
      Nat.lt_trans hBitLt (by decide)
    have hSumLt64 : 64 * (k - 1) + (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) < UInt64.size := by
      have : UInt64.size = 18446744073709551616 := rfl; omega
    rw [UInt64.toNat_ofNat_of_lt' hK1Lt64, UInt64.toNat_ofNat_of_lt' hBCLt64,
      UInt64.toNat_ofNat_of_lt' hSumLt64]
    have hShl : ((k - 1) <<< 6) % 2 ^ 64 = 64 * (k - 1) := by
      rw [Nat.shiftLeft_eq]
      change ((k - 1) * 64) % 18446744073709551616 = 64 * (k - 1)
      omega
    rw [hShl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    have hEq64 : 64 * (k - 1) = 2 ^ 6 * (k - 1) := by omega
    rw [hEq64, Nat.testBit_two_pow_mul_add (k - 1) hBitLt i]
    have hMulBit : (2 ^ 6 * (k - 1)).testBit i = (decide (6 ≤ i) && (k - 1).testBit (i - 6)) := by
      rw [Nat.mul_comm, Nat.testBit_mul_two_pow]
    rw [hMulBit]
    by_cases hi6 : i < 6
    · simp [hi6, show ¬ (6 ≤ i) by omega]
    · have hGe6 : 6 ≤ i := Nat.le_of_not_lt hi6
      have hBLt : (if hi = 0 then lo.toNat.log2 else 32 + hi.toNat.log2) < 2 ^ i :=
        Nat.lt_of_lt_of_le hBitLt (Nat.pow_le_pow_right (by decide : 0 < 2) hGe6)
      simp [hi6, hGe6, Nat.testBit_lt_two_pow hBLt]
  have hG0' : ({ loc with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w.value)) := hG0
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons]
  rw [hG0']
  dsimp only
  apply Wasm.wp_call_tw (core.validateNatural hMem hRep (tail := []))
  intro f1 vs1 ⟨hf1, hvs1⟩; rw [hf1, hvs1]
  simp only [Wasm.wp_localGet_cons]
  rw [hG0']
  dsimp only
  apply Wasm.wp_call_tw (core.naturalCount hMem hRep (tail := []))
  intro f2 vs2 ⟨hf2, hvs2⟩; rw [hf2, hvs2]
  change Wasm.wp n (.localSet 1 :: _) _ b { loc with values := [.i32 (UInt32.ofNat k)] } {}
  obtain ⟨l1, hS1⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := [.i32 (UInt32.ofNat k)] }) (value := .i32 (UInt32.ofNat k)) (index := 1)
    (by dsimp only; omega)
  have hL1 := FirTalos.Correctness.locals_lengths_of_set? hS1; dsimp only at hL1
  have hU1 := FirTalos.Correctness.localUpdate_of_set? hS1
  simp only [Wasm.wp_localSet_cons, hS1, Wasm.wp_localGet_cons,
    show ({ l1 with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat k)) from hU1.1,
    Wasm.wp_const_cons, Wasm.wp_sub_cons, hKSub]
  obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l1 with values := [.i32 (UInt32.ofNat (k - 1))] }) (value := .i32 (UInt32.ofNat (k - 1))) (index := 2)
    (by dsimp only; omega)
  have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
  have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
  have hL2_0 : ({ l2 with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w.value)) := by
    change l2.get 0 = _; rw [hU2.2 (by decide)]; change l1.get 0 = _; rw [hU1.2 (by decide)]; exact hG0
  have hL2_2 : ({ l2 with values := [.i32 (UInt32.ofNat w.value)] } : Wasm.Locals).get 2 =
      some (.i32 (UInt32.ofNat (k - 1))) := hU2.1
  simp only [hS2, hL2_0, hL2_2]
  apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep hTopAt (tail := []))
  intro f3 vs3 ⟨hf3, hvs3⟩; rw [hf3, hvs3]
  change Wasm.wp n (.localSet 3 :: _) _ b { l2 with values := [.i32 hi] } {}
  obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l2 with values := [.i32 hi] }) (value := .i32 hi) (index := 3) (by dsimp only; omega)
  have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
  have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
  simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_localGet_cons,
    show ({ l3 with values := [] } : Wasm.Locals).get 3 = some (.i32 hi) from hU3.1,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  have hFinish : ∀ (lAfter : Wasm.Locals),
      lAfter.params.length = 1 → lAfter.locals.length = 10 →
      lAfter.get 2 = some (.i32 (UInt32.ofNat (k - 1))) →
      lAfter.get 3 = some (.i32 (if hi = 0 then lo else hi)) →
      lAfter.get 4 = some (.i32 (if hi = 0 then 0 else 32)) →
      Wasm.wp n (.loop 0 0 log2LoopBodyProgram ::
        .localGet 2 :: .extendUI32 :: .constI64 6 :: .shlI64 ::
        .localGet 4 :: .extendUI32 :: .orI64 :: .localSet 5 ::
        .localGet 5 :: .wrapI64 :: .localSet 6 ::
        .localGet 5 :: .constI64 32 :: .shrUI64 :: .wrapI64 :: .localSet 7 ::
        .localGet 6 :: .localGet 7 :: .call core.makeNaturalIdx :: rest) Q b
        { lAfter with values := [] } {} := by
    intro lAfter hPA hLA hA2 hA3 hA4
    refine wp_log2Loop (if hi = 0 then lo else hi) (if hi = 0 then 0 else 32) lAfter
      (by omega) hA3 hA4 ?_
    intro lLoop hPL hLL hOther hBC
    have hL2' : ({ lLoop with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt32.ofNat (k - 1))) := by
      change lLoop.get 2 = _; rw [hOther 2 (by decide) (by decide)]; exact hA2
    have hBCVal : (if hi = 0 then (0 : UInt32) else 32) +
        UInt32.ofNat (if hi = 0 then lo else hi).toNat.log2 =
        if hi = 0 then (0 : UInt32) + UInt32.ofNat lo.toNat.log2
        else (32 : UInt32) + UInt32.ofNat hi.toNat.log2 := by
      split <;> rfl
    rw [hBCVal] at hBC
    set bcOut := if hi = 0 then (0 : UInt32) + UInt32.ofNat lo.toNat.log2
      else (32 : UInt32) + UInt32.ofNat hi.toNat.log2
    simp only [Wasm.wp_localGet_cons, hL2', Wasm.wp_extendUI32_cons, Wasm.wp_constI64_cons,
      Wasm.wp_shlI64_cons,
      show ({ lLoop with values := [.i64 (UInt64.ofNat (UInt32.ofNat (k - 1)).toNat <<< (6 % 64 : UInt64))] } :
        Wasm.Locals).get 4 = some (.i32 bcOut) from hBC,
      Wasm.wp_orI64_cons, hRes64Eq]
    obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { lLoop with values := [.i64 (UInt64.ofNat x.log2)] })
      (value := .i64 (UInt64.ofNat x.log2)) (index := 5) (by dsimp only; omega)
    have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
    have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
    simp only [Wasm.wp_localSet_cons, hS5, Wasm.wp_localGet_cons,
      show ({ l5 with values := [] } : Wasm.Locals).get 5 = some (.i64 (UInt64.ofNat x.log2)) from hU5.1,
      Wasm.wp_wrapI64_cons]
    have hWrapLo : UInt32.ofNat ((UInt64.ofNat x.log2).toNat % 2 ^ 32) = (UInt64.ofNat x.log2).toUInt32 := by
      apply UInt32.toNat_inj.mp; simp
    rw [hWrapLo]
    obtain ⟨l6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l5 with values := [.i32 (UInt64.ofNat x.log2).toUInt32] })
      (value := .i32 (UInt64.ofNat x.log2).toUInt32) (index := 6) (by dsimp only; omega)
    have hL6 := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6
    have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
    have hL6_5 : ({ l6 with values := [] } : Wasm.Locals).get 5 = some (.i64 (UInt64.ofNat x.log2)) := by
      change l6.get 5 = _; rw [hU6.2 (by decide)]; exact hU5.1
    simp only [Wasm.wp_localSet_cons, hS6, Wasm.wp_localGet_cons, hL6_5,
      Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 from rfl,
      Wasm.wp_wrapI64_cons]
    have hWrapHi : UInt32.ofNat (((UInt64.ofNat x.log2) >>> (32 : UInt64)).toNat % 2 ^ 32) =
        ((UInt64.ofNat x.log2) >>> (32 : UInt64)).toUInt32 := by
      apply UInt32.toNat_inj.mp; simp
    rw [hWrapHi]
    obtain ⟨l7, hS7⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l6 with values := [.i32 ((UInt64.ofNat x.log2) >>> (32 : UInt64)).toUInt32] })
      (value := .i32 ((UInt64.ofNat x.log2) >>> (32 : UInt64)).toUInt32) (index := 7) (by dsimp only; omega)
    have hL7 := FirTalos.Correctness.locals_lengths_of_set? hS7; dsimp only at hL7
    have hU7 := FirTalos.Correctness.localUpdate_of_set? hS7
    have hL7_6 : ({ l7 with values := [] } : Wasm.Locals).get 6 =
        some (.i32 (UInt64.ofNat x.log2).toUInt32) := by
      change l7.get 6 = _; rw [hU7.2 (by decide)]; exact hU6.1
    have hL7_7 : ({ l7 with values := [.i32 (UInt64.ofNat x.log2).toUInt32] } : Wasm.Locals).get 7 =
        some (.i32 ((UInt64.ofNat x.log2) >>> (32 : UInt64)).toUInt32) := hU7.1
    simp only [hS7, hL7_6, hL7_7]
    exact hCont l7 (by omega) (by omega)
  by_cases hHi0 : hi = 0
  · rw [ite_eq_left hHi0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hL3_0 : ({ l3 with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat w.value)) := by
      change l3.get 0 = _; rw [hU3.2 (by decide)]; exact hL2_0
    have hL3_2 : ({ l3 with values := [.i32 (UInt32.ofNat w.value)] } : Wasm.Locals).get 2 =
        some (.i32 (UInt32.ofNat (k - 1))) := by
      change l3.get 2 = _; rw [hU3.2 (by decide)]; exact hU2.1
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hL3_0, hL3_2]
    apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep hTopAt (tail := []))
    intro f4 vs4 ⟨hf4, hvs4⟩; rw [hf4, hvs4]
    change Wasm.wp n (.localSet 3 :: _) _ b { l3 with values := [.i32 lo] } {}
    obtain ⟨l3', hS3'⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l3 with values := [.i32 lo] }) (value := .i32 lo) (index := 3) (by dsimp only; omega)
    have hL3' := FirTalos.Correctness.locals_lengths_of_set? hS3'; dsimp only at hL3'
    have hU3' := FirTalos.Correctness.localUpdate_of_set? hS3'
    obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l3' with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
    have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
    have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
    simp only [Wasm.wp_localSet_cons, hS3', Wasm.wp_const_cons, hS4, Wasm.wp_nil]
    refine hFinish l4 (by omega) (by omega) ?_ ?_ ?_
    · rw [hU4.2 (by decide)]; change l3'.get 2 = _; rw [hU3'.2 (by decide)]; exact hL3_2
    · rw [ite_eq_left hHi0, hU4.2 (by decide)]; exact hU3'.1
    · rw [ite_eq_left hHi0]; exact hU4.1
  · rw [ite_eq_right hHi0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l3 with values := [.i32 32] }) (value := .i32 32) (index := 4) (by dsimp only; omega)
    have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
    have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
      Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
    refine hFinish l4 (by omega) (by omega) ?_ ?_ ?_
    · rw [hU4.2 (by decide)]; change l3.get 2 = _; rw [hU3.2 (by decide)]; exact hU2.1
    · rw [ite_eq_right hHi0, hU4.2 (by decide)]; exact hU3.1
    · rw [ite_eq_right hHi0]; exact hU4.1

private theorem wp_weaken {host : Type} {module : Wasm.Module} {prog : Wasm.Program}
    {P Q : Wasm.Assertion host} {st : Wasm.Store host} {ls : Wasm.Locals} {env : Wasm.HostEnv host}
    (h : Wasm.wp module prog P st ls env) (imp : ∀ c, P c → Q c) :
    Wasm.wp module prog Q st ls env := by
  unfold Wasm.wp at h ⊢
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun fuel hle => imp _ (hN fuel hle)⟩

private theorem wp_retypeRawObject {n : Wasm.Module} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {loc : Wasm.Locals} (rawIdx savedIdx resultIdx : Nat) {v : UInt32}
    {rest : Wasm.Program}
    (hPages : 0 < st.mem.pages)
    (hRaw : rawIdx < loc.params.length + loc.locals.length)
    (hSaved : savedIdx < loc.params.length + loc.locals.length)
    (hRes : resultIdx < loc.params.length + loc.locals.length)
    (hNe1 : rawIdx ≠ savedIdx) (hNe2 : savedIdx ≠ resultIdx)
    (hRet : Q (.Return st [.i32 v])) :
    Wasm.wp n (ResidentNat.retypeRawObjectResultProgram rawIdx savedIdx resultIdx ++ rest) Q st
      { loc with values := [.i32 v] } {} := by
  obtain ⟨lR, hSR⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := [.i32 v] }) (value := .i32 v) (index := rawIdx) (by dsimp only; omega)
  have hLR := FirTalos.Correctness.locals_lengths_of_set? hSR; dsimp only at hLR
  have hUR := FirTalos.Correctness.localUpdate_of_set? hSR
  obtain ⟨lS, hSS⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { lR with values := [.i32 (st.mem.read32 0)] })
    (value := .i32 (st.mem.read32 0)) (index := savedIdx) (by dsimp only; omega)
  have hLS := FirTalos.Correctness.locals_lengths_of_set? hSS; dsimp only at hLS
  have hUS := FirTalos.Correctness.localUpdate_of_set? hSS
  obtain ⟨lF, hSF⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { lS with values := [.i32 v] }) (value := .i32 v) (index := resultIdx) (by dsimp only; omega)
  have hUF := FirTalos.Correctness.localUpdate_of_set? hSF
  have hBound0 : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
    simp; omega
  have hBoundW : ¬ ((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > (st.mem.write32 0 v).pages * 65536) := by
    simpa [Wasm.Mem.write32] using hBound0
  have hReadSelf : (st.mem.write32 0 v).read32 0 = v :=
    ResidentMemoryRel.read32_write32_self st.mem 0 v
  have hRestore : ((st.mem.write32 0 v).write32 0 (st.mem.read32 0)) = st.mem :=
    ResidentMemoryRel.write32_restore st.mem 0 v
  have hGetRaw : ({ lS with values := [.i32 0] } : Wasm.Locals).get rawIdx = some (.i32 v) := by
    change lS.get rawIdx = _; rw [hUS.2 hNe1]; exact hUR.1
  have hGetSaved : ({ lF with values := [.i32 0] } : Wasm.Locals).get savedIdx =
      some (.i32 (st.mem.read32 0)) := by
    change lF.get savedIdx = _; rw [hUF.2 hNe2]; exact hUS.1
  have hGetRes : ({ lF with values := [] } : Wasm.Locals).get resultIdx = some (.i32 v) := hUF.1
  simp only [ResidentNat.retypeRawObjectResultProgram, List.cons_append, List.nil_append,
    Wasm.wp_localSet_cons, hSR, Wasm.wp_const_cons, Wasm.wp_load32_cons, ite_eq_right hBound0,
    UInt32.add_zero, hSS, Wasm.wp_localGet_cons, hGetRaw, Wasm.wp_store32_cons, ite_eq_right hBoundW,
    hReadSelf, hSF, hGetSaved, hRestore, hGetRes, Wasm.wp_ret_cons]
  exact hRet

/-- Complete allocating & OOM Wasm refinement for `ResidentNatShift.log2Function` on
ALL canonical `NaturalRep` inputs (immediate + arbitrary-limb!). -/
theorem log2_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g log2Idx : Nat}
    {log2Actual : FwFunction} {log2Fn : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (inst : Log2CoreInstalled sm n g)
    (hSame : Same ResidentNatShift.log2Function log2Actual)
    (hAdapt : FirTalos.function sm log2Actual = .ok log2Fn)
    (hFound : n.funcs[log2Idx]? = some log2Fn)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {w : Word32} {x : Nat} {tail : List Wasm.Value}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem)
    (hRep : NaturalRep t w x) :
    NatOpOutcome n R view full g a b x.log2
      (fun b' res =>
        Wasm.TerminatesWith {} n log2Idx b ([.i32 (UInt32.ofNat w.value)] ++ tail)
          (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat res.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n log2Idx b ([.i32 (UInt32.ofNat w.value)] ++ tail) {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") := by
  have hAdaptOrig : FirTalos.function sm ResidentNatShift.log2Function = .ok log2Fn := by
    rwa [function_eq_of_same_ret hSame rfl] at hAdapt
  have hPagesPos : 0 < b.mem.pages := by
    have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
      Nat.le_trans alloc.startBase (alloc.startLe rel)
    obtain ⟨t', hRel', hMir'⟩ := (alloc.store rel).memory
    have hCur : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRel'.size_eq, ← hMir'.cursor]; exact hMir'.frontier.cursorInBounds
    unfold heapBase at hBase; unfold wasmPageBytes at hCur; omega
  by_cases hFits : x.log2 ≤ maxImmediatePayload
  · refine .immediate hFits ?_
    exact terminatesWith_log2_immediate inst.core hAdaptOrig (by simp [inst.closed])
      (by simpa [inst.closed] using hFound) hMem hPagesPos hRep hFits
  · have hLarge : maxImmediatePayload < x.log2 := Nat.lt_of_not_le hFits
    have hKLt : (naturalLimbs x).length < 536870908 := naturalRep_limbCount_lt_max hMem hRep
    have hLog2Lt64 : x.log2 < UInt64.size := by
      have hA := nat_log2_of_naturalLimbs x
      dsimp only at hA
      have hU64 : UInt64.size = 18446744073709551616 := rfl
      omega
    have hLen1 : (naturalLimbs x.log2).length = 1 :=
      (naturalLimbs_length_eq_one_iff x.log2).mpr hLog2Lt64
    have hLenLtMax : (naturalLimbs x.log2).length < 536870908 := by rw [hLen1]; decide
    have hBody : log2Fn.body =
        log2Program inst.core.validateNaturalIdx inst.core.naturalCountIdx
          inst.core.naturalHighIdx inst.core.naturalLowIdx inst.core.makeNaturalIdx ++
        FirTalos.functionTerminal sm ResidentNatShift.log2Function :=
      adapted_body_eq hAdaptOrig (instructions_log2Function inst.core.validateNaturalFound
        inst.core.naturalCountFound inst.core.naturalHighFound inst.core.naturalLowFound
        inst.core.makeNaturalFound)
    have hSig := FirTalos.Correctness.function_preserves_signature hAdaptOrig
    have hNP : log2Fn.numParams = 1 := by
      simp [Wasm.Function.numParams, hSig.1, ResidentNatShift.log2Function]
    have hNR : log2Fn.results.length = 1 := by
      simp [hSig.2.2, ResidentNatShift.log2Function]
    have hPLen : (log2Fn.toLocals (([Wasm.Value.i32 (UInt32.ofNat w.value)] ++ tail).take log2Fn.numParams).reverse).params.length = 1 := by
      simp [Wasm.Function.toLocals, hNP]
    have hLLen : (log2Fn.toLocals (([Wasm.Value.i32 (UInt32.ofNat w.value)] ++ tail).take log2Fn.numParams).reverse).locals.length = 10 := by
      simp [Wasm.Function.toLocals, hSig.2.1, ResidentNatShift.log2Function]
    have hG0 : (log2Fn.toLocals (([Wasm.Value.i32 (UInt32.ofNat w.value)] ++ tail).take log2Fn.numParams).reverse).get 0 =
        some (.i32 (UInt32.ofNat w.value)) := by
      simp [Wasm.Function.toLocals, hNP]
    rcases natural_allocBlock_dispatch alloc rel inst.allocAdapted
        (by simp [inst.closed]) (by simpa [inst.closed] using inst.allocFound)
        inst.memory32 hLarge hLenLtMax with
      ⟨s', rest', addr, b1, hAllocIn, hAddrFit, hAddrIn, hPagesLe, _, _, _, _, hAllocRun, hRel'⟩ |
      ⟨hNone, hExceed, hAllocOom, hFull, hViewOom⟩
    · have hBytesEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs x.log2).length) =
          headerBytes + naturalLimbBytes := by
        rw [hLen1]; decide
      rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
      have hMakeRun := makeNatural_oneLimb_runs inst.closed inst.oneLimbCall inst.allocCall
        inst.makeNatAdapted inst.makeNatFound inst.oneLimbAdapted inst.oneLimbFound
        hLarge hLog2Lt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
        (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
      refine .allocated hLarge s' rest' addr
        { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) x.log2 }
        hAllocIn hRel' ?_
      refine terminatesWith_of_wp_closed inst.closed hFound ?_
      rw [hBody]
      unfold log2Program
      rw [List.append_assoc]
      refine wp_log2_prefix inst.core hMem hRep hPLen hLLen hG0 ?_
      intro loc' hPL' hLL'
      apply Wasm.wp_call_tw hMakeRun
      rintro bFinal _ ⟨rfl, rfl⟩
      have hP1 : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) x.log2 } : Store Unit).mem.pages := by
        simp only [writeNaturalBytes_pages]; omega
      refine wp_retypeRawObject 8 9 10 hP1 (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by decide) (by decide) ?_
      simp [FunctionBodyPost, hNP, hNR]
    · have hBytesEq : UInt32.ofNat (align8 (headerBytes + naturalLimbBytes * (naturalLimbs x.log2).length)) =
          UInt32.ofNat (headerBytes + naturalLimbBytes) := by
        rw [hLen1]; decide
      have hAllocOom' : ∃ N, ∀ fuel ≥ N,
          Wasm.run fuel n inst.allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))] {} =
            .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
        rw [← hBytesEq]; exact hAllocOom
      have hMakeOom := makeNatural_oneLimb_oom_runs inst.closed inst.oneLimbCall inst.allocCall
        inst.makeNatAdapted inst.makeNatFound inst.oneLimbAdapted inst.oneLimbFound
        hLarge hLog2Lt64 hAllocOom' (tail := [])
      refine .oom hLarge (.inr ⟨hNone, hExceed⟩) hFull hViewOom ?_
      refine run_trap_of_wp_closed inst.closed hFound ?_
      rw [hBody]
      unfold log2Program
      rw [List.append_assoc]
      refine wp_log2_prefix inst.core hMem hRep hPLen hLLen hG0 ?_
      intro loc' _ _
      exact wp_call_trap hMakeOom rfl

/-! ### 3b. Pure limb-level arithmetic for `Nat.lor`, `Nat.land`, `Nat.shiftRight` -/

private theorem naturalLimbs_getElem_eq_div_mod (n j : Nat) (hj : j < (naturalLimbs n).length) :
    ((naturalLimbs n)[j]'hj).toNat = n / UInt64.size ^ j % UInt64.size := by
  induction j generalizing n with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one]
    have hHead : (naturalLimbs n)[0]'hj = UInt64.ofNat n := by
      have hU : naturalLimbs n = if n < UInt64.size then [UInt64.ofNat n] else
          UInt64.ofNat (n % UInt64.size) :: naturalLimbs (n / UInt64.size) := by
        conv_lhs => unfold naturalLimbs
        simp only [dite_eq_ite]
      by_cases hLt : n < UInt64.size
      · have hEq : naturalLimbs n = [UInt64.ofNat n] := by rw [hU, ite_eq_left hLt]
        have := congrArg (fun l => l[0]?) hEq
        rw [List.getElem?_eq_getElem hj] at this
        exact Option.some.inj this
      · have hEq : naturalLimbs n = UInt64.ofNat (n % UInt64.size) :: naturalLimbs (n / UInt64.size) := by
          rw [hU, ite_eq_right hLt]
        have := congrArg (fun l => l[0]?) hEq
        rw [List.getElem?_eq_getElem hj] at this
        have h1 := Option.some.inj this
        rw [h1]; apply UInt64.toNat_inj.mp; simp
    rw [hHead]; exact UInt64.toNat_ofNat
  | succ j ih =>
    have hGe : ¬ n < UInt64.size := by
      intro hLt
      have h1 : (naturalLimbs n).length = 1 := (naturalLimbs_length_eq_one_iff n).mpr hLt
      omega
    have hUnfold : naturalLimbs n = UInt64.ofNat (n % UInt64.size) :: naturalLimbs (n / UInt64.size) := by
      conv_lhs => unfold naturalLimbs
      simp [hGe]
    have hj' : j < (naturalLimbs (n / UInt64.size)).length := by
      have hL := congrArg List.length hUnfold; simp at hL; omega
    have hGet : (naturalLimbs n)[j + 1]'hj = (naturalLimbs (n / UInt64.size))[j]'hj' := by
      have hEq := congrArg (fun l => l[j + 1]?) hUnfold
      rw [List.getElem?_eq_getElem hj, List.getElem?_cons_succ, List.getElem?_eq_getElem hj'] at hEq
      exact Option.some.inj hEq
    rw [hGet, ih (n / UInt64.size) hj', Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem naturalLimbAt_toNat (n j : Nat) :
    (naturalLimbAt n j).toNat = n / UInt64.size ^ j % UInt64.size := by
  unfold naturalLimbAt
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < (naturalLimbs n).length
  · rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact naturalLimbs_getElem_eq_div_mod n j hj
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none, UInt64.toNat_zero]
    have hLt : n < UInt64.size ^ (naturalLimbs n).length := naturalLimbs_lt_pow n
    have hMono : UInt64.size ^ (naturalLimbs n).length ≤ UInt64.size ^ j :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hLt hMono), Nat.zero_mod]

private theorem naturalLimbs_length_eq_of_bounds {n k : Nat} (hk : 1 ≤ k)
    (hLt : n < UInt64.size ^ k) (hGe : k ≥ 2 → UInt64.size ^ (k - 1) ≤ n) :
    (naturalLimbs n).length = k := by
  have hPos := naturalLimbs_length_pos n
  by_contra hNe
  rcases Nat.lt_or_gt_of_ne hNe with hSmall | hBig
  · have hK2 : k ≥ 2 := by omega
    have h1 := naturalLimbs_lt_pow n
    have h2 : UInt64.size ^ (naturalLimbs n).length ≤ UInt64.size ^ (k - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := hGe hK2
    omega
  · have hL2 : 2 ≤ (naturalLimbs n).length := by omega
    have h1 := naturalLimbs_ge_pow_pred n hL2
    have h2 : UInt64.size ^ k ≤ UInt64.size ^ ((naturalLimbs n).length - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem nat_div_pow2_mod_pow2_testBit (n k m i : Nat) :
    (n / 2 ^ k % 2 ^ m).testBit i = (decide (i < m) && n.testBit (k + i)) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i k]

private theorem naturalLimbAt_lor (x y j : Nat) :
    naturalLimbAt (x ||| y) j = naturalLimbAt x j ||| naturalLimbAt y j := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, naturalLimbAt_toNat, naturalLimbAt_toNat, naturalLimbAt_toNat]
  apply Nat.eq_of_testBit_eq
  intro i
  have hU : UInt64.size = 2 ^ 64 := rfl
  rw [hU, ← Nat.pow_mul, Nat.testBit_or, nat_div_pow2_mod_pow2_testBit,
    nat_div_pow2_mod_pow2_testBit, nat_div_pow2_mod_pow2_testBit, Nat.testBit_or]
  cases decide (i < 64) <;> simp

private theorem naturalLimbAt_land (x y j : Nat) :
    naturalLimbAt (x &&& y) j = naturalLimbAt x j &&& naturalLimbAt y j := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, naturalLimbAt_toNat, naturalLimbAt_toNat, naturalLimbAt_toNat]
  apply Nat.eq_of_testBit_eq
  intro i
  have hU : UInt64.size = 2 ^ 64 := rfl
  rw [hU, ← Nat.pow_mul, Nat.testBit_and, nat_div_pow2_mod_pow2_testBit,
    nat_div_pow2_mod_pow2_testBit, nat_div_pow2_mod_pow2_testBit, Nat.testBit_and]
  cases decide (i < 64) <;> simp

private theorem naturalLimbs_lor_length (x y : Nat) :
    (naturalLimbs (x ||| y)).length = max (naturalLimbs x).length (naturalLimbs y).length := by
  set k := max (naturalLimbs x).length (naturalLimbs y).length
  have hPosX := naturalLimbs_length_pos x
  have hPosY := naturalLimbs_length_pos y
  have hK1 : 1 ≤ k := by omega
  have hLtX : x < 2 ^ (64 * k) := by
    have h1 := naturalLimbs_lt_pow x
    have h2 : UInt64.size ^ (naturalLimbs x).length ≤ UInt64.size ^ k :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hU : UInt64.size ^ k = 2 ^ (64 * k) := by
      show (2 ^ 64) ^ k = _; rw [← Nat.pow_mul]
    omega
  have hLtY : y < 2 ^ (64 * k) := by
    have h1 := naturalLimbs_lt_pow y
    have h2 : UInt64.size ^ (naturalLimbs y).length ≤ UInt64.size ^ k :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have hU : UInt64.size ^ k = 2 ^ (64 * k) := by
      show (2 ^ 64) ^ k = _; rw [← Nat.pow_mul]
    omega
  have hLtOr : x ||| y < UInt64.size ^ k := by
    have hU : UInt64.size ^ k = 2 ^ (64 * k) := by
      show (2 ^ 64) ^ k = _; rw [← Nat.pow_mul]
    rw [hU]
    exact Nat.or_lt_two_pow hLtX hLtY
  refine naturalLimbs_length_eq_of_bounds hK1 hLtOr (fun hK2 => ?_)
  have hMax : (naturalLimbs x).length = k ∨ (naturalLimbs y).length = k := by omega
  have hLeOrL : x ≤ x ||| y := Nat.left_le_or
  have hLeOrR : y ≤ x ||| y := Nat.right_le_or
  rcases hMax with hEq | hEq
  · exact Nat.le_trans (by rw [← hEq]; exact naturalLimbs_ge_pow_pred x (by omega)) hLeOrL
  · exact Nat.le_trans (by rw [← hEq]; exact naturalLimbs_ge_pow_pred y (by omega)) hLeOrR

private theorem u64_or_halves (a b : UInt64) :
    (a ||| b).toUInt32 = a.toUInt32 ||| b.toUInt32 ∧
    ((a ||| b) >>> (32 : UInt64)).toUInt32 =
      (a >>> (32 : UInt64)).toUInt32 ||| (b >>> (32 : UInt64)).toUInt32 := by
  constructor
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_or, UInt64.toNat_toUInt32, UInt64.toNat_or]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or]
    cases decide (i < 32) <;> simp
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_or, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_or, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
    cases decide (i < 32) <;> simp

private theorem u64_and_halves (a b : UInt64) :
    (a &&& b).toUInt32 = a.toUInt32 &&& b.toUInt32 ∧
    ((a &&& b) >>> (32 : UInt64)).toUInt32 =
      (a >>> (32 : UInt64)).toUInt32 &&& (b >>> (32 : UInt64)).toUInt32 := by
  constructor
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_and]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
    cases decide (i < 32) <;> simp
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_and, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
    cases decide (i < 32) <;> simp

private theorem writeLimbs32_outside (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat)
    (limbs : List UInt64) (z : Nat)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ UInt32.size)
    (hOut : z < addr.toNat + headerBytes + naturalLimbBytes * startIdx ∨
      addr.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ z) :
    (writeLimbs32 mem addr startIdx limbs).bytes z = mem.bytes z := by
  induction limbs generalizing mem startIdx with
  | nil => rfl
  | cons u rest ih =>
    unfold writeLimbs32
    dsimp only
    have hB : headerBytes = 32 := rfl
    have hL : naturalLimbBytes = 8 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    have hFit' : addr.toNat + 32 + 8 * (startIdx + (rest.length + 1)) ≤ 4294967296 := by
      simpa only [hB, hL, hU, List.length_cons] using hFit
    have hOut' : z < addr.toNat + 32 + 8 * startIdx ∨
        addr.toNat + 32 + 8 * (startIdx + (rest.length + 1)) ≤ z := by
      simpa only [hB, hL, List.length_cons] using hOut
    have hBaseToNat : (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)).toNat =
        addr.toNat + 32 + 8 * startIdx := by
      rw [UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
        UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega), hB, hL,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hHiToNat : ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)) + 4).toNat =
        addr.toNat + 32 + 8 * startIdx + 4 := by
      rw [UInt32.toNat_add, hBaseToNat]
      change (addr.toNat + 32 + 8 * startIdx + 4) % 4294967296 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [ih _ (startIdx + 1) (by rw [hB, hL, hU]; omega) (by rw [hB, hL]; omega)]
    have hNotIn1 : z < (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)).toNat ∨
        (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)).toNat + 4 ≤ z := by
      rw [hBaseToNat]; omega
    have hNotIn2 : z < ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)) + 4).toNat ∨
        ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)) + 4).toNat + 4 ≤ z := by
      rw [hHiToNat]; omega
    have hW2 : ∀ (m : Wasm.Mem) (p v : UInt32), (z < p.toNat ∨ p.toNat + 4 ≤ z) →
        (m.write32 p v).bytes z = m.bytes z := fun m p v hP => by
      rcases hP with h | h <;>
        simp [Wasm.Mem.write32, show z ≠ p.toNat by omega, show z ≠ p.toNat + 1 by omega,
          show z ≠ p.toNat + 2 by omega, show z ≠ p.toNat + 3 by omega]
    rw [hW2 _ _ _ hNotIn2, hW2 _ _ _ hNotIn1]

private theorem writeHeader32_outside_block (mem : Wasm.Mem) (addr k mk cnt sz : UInt32) (z : Nat)
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (hOut : z < addr.toNat ∨ addr.toNat + headerBytes ≤ z) :
    (writeHeader32 mem addr k mk cnt sz).bytes z = mem.bytes z := by
  have hB : headerBytes = 32 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hW : ∀ (m : Wasm.Mem) (off : Nat) (v : UInt32), off ≤ 28 →
      (m.write32 (addr + UInt32.ofNat off) v).bytes z = m.bytes z := fun m off v ho => by
    have hA : (addr + UInt32.ofNat off).toNat = addr.toNat + off := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
      exact Nat.mod_eq_of_lt (by rw [hB, hU] at hFit; omega)
    rcases hOut with h | h <;>
      simp [Wasm.Mem.write32, hA, show z ≠ addr.toNat + off by omega,
        show z ≠ addr.toNat + off + 1 by omega, show z ≠ addr.toNat + off + 2 by omega,
        show z ≠ addr.toNat + off + 3 by omega]
  unfold writeHeader32
  rw [hW _ headerAux3Offset _ (by decide), hW _ headerAux2Offset _ (by decide),
    hW _ headerAux1Offset _ (by decide), hW _ headerAux0Offset _ (by decide),
    hW _ headerAllocationBytesOffset _ (by decide), hW _ headerRefCountOffset _ (by decide),
    hW _ headerFlagsOffset _ (by decide), hW _ headerKindOffset _ (by decide)]

private theorem scale8_u32 (i : Nat) (hi : i < 536870908) :
    ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i)) +
    ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i)) =
    UInt32.ofNat (naturalLimbBytes * i) := by
  apply UInt32.toNat_inj.mp
  have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  rw [hL]
  simp only [UInt32.toNat_add,
    UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : i < UInt32.size),
    UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * i < UInt32.size)]
  omega

private theorem limbAddr_comm_add (addr : UInt32) (i : Nat) :
    UInt32.ofNat (naturalLimbBytes * i) + (UInt32.ofNat headerBytes + addr) =
      addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) := by
  rw [UInt32.add_comm (UInt32.ofNat headerBytes) addr, UInt32.add_comm]

/-! ### 3b'. Self-contained bitwise/shift instruction adapter -/

mutual
private def adaptBwInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : Fir.Wasm.Instruction → Option Wasm.Instruction
  | .i32Const _ v => some (.const v)
  | .i64Const _ v => some (.constI64 v)
  | .localGet fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
  | .globalGet i _ => some (.globalGet i)
  | .globalSet i _ => some (.globalSet i)
  | .call (.declaration nm) => (calls.lookup nm).map .call
  | .i32Eqz => some .eqz
  | .i32Eq => some .eq
  | .i32Ne => some .ne
  | .i32LtU => some .ltU
  | .i32GtU => some .gtU
  | .i32LeU => some .leU
  | .i32GeU => some .geU
  | .i32Add => some .add
  | .i32Sub => some .sub
  | .i32And => some .and
  | .i32Or => some .or
  | .i32Shl => some .shl
  | .i32ShrU => some .shrU
  | .i64Eqz => some .eqzI64
  | .i64Eq => some .eqI64
  | .i64Ne => some .neI64
  | .i64Or => some .orI64
  | .i64Shl => some .shlI64
  | .i64ShrU => some .shrUI64
  | .i64ExtendI32U _ => some .extendUI32
  | .i32WrapI64 _ => some .wrapI64
  | .i32Load _ off => some (.load32 off)
  | .i32Load8U _ off => some (.load8U off)
  | .i32Store _ off => some (.store32 off)
  | .i32Store8 _ off => some (.store8 off)
  | .block l body => (adaptBwInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (adaptBwInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match adaptBwInstrs locals calls (none :: labels) t,
            adaptBwInstrs locals calls (none :: labels) e with
      | some wt, some we => some (.iff 0 0 wt we)
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | .unreachable => some .unreachable
  | _ => none

private def adaptBwInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match adaptBwInstr locals calls labels i, adaptBwInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

private theorem lookup_mem_bw {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
      simp only [List.lookup] at h
      by_cases hk : (k == a) = true
      · simp only [hk, Option.some.injEq] at h
        have ha : k = a := eq_of_beq hk
        subst ha; subst h; exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (lookup_mem_bw xs k v h)

mutual
private theorem adaptBwInstr_sound (sm : FwModule) (f : FwFunction)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (i : Fir.Wasm.Instruction) (w : Wasm.Instruction),
    adaptBwInstr (f.params.toList ++ f.locals.toList) calls L i = some w →
    FirTalos.instruction sm f L i = .ok w
  | .i32Const _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Const _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .localGet _, _, h => by
      simp only [adaptBwInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localGetObject _, _, h => by
      simp only [adaptBwInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localSet _, _, h => by
      simp only [adaptBwInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .globalGet _ _, _, h => by cases h; unfold FirTalos.instruction; rfl
  | .globalSet _ _, _, h => by cases h; unfold FirTalos.instruction; rfl
  | .call (.declaration _), _, h => by
      simp only [adaptBwInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hLk, rfl⟩ := h
      have hMem := lookup_mem_bw calls _ idx hLk
      simp [FirTalos.instruction, hCalls _ hMem, pure, Except.pure]
  | .i32Eqz, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Eq, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Ne, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32LtU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32GtU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32LeU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32GeU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Add, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Sub, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32And, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Or, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Shl, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32ShrU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Eqz, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Eq, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Ne, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Or, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Shl, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64ShrU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64ExtendI32U _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32WrapI64 _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load8U _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store8 _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .block l body, _, h => by
      simp only [adaptBwInstr, Option.map_eq_some_iff] at h
      obtain ⟨wb, hB, rfl⟩ := h
      simp [FirTalos.instruction, adaptBwInstrs_sound sm f calls hCalls (some l :: L) body wb hB,
        Bind.bind, Except.bind, pure, Except.pure]
  | .loop l body, _, h => by
      simp only [adaptBwInstr, Option.map_eq_some_iff] at h
      obtain ⟨wb, hB, rfl⟩ := h
      simp [FirTalos.instruction, adaptBwInstrs_sound sm f calls hCalls (some l :: L) body wb hB,
        Bind.bind, Except.bind, pure, Except.pure]
  | .ifElse t e, _, h => by
      simp only [adaptBwInstr] at h
      cases ht : adaptBwInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) t with
      | none => simp [ht] at h
      | some wt =>
        cases he : adaptBwInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) e with
        | none => simp [ht, he] at h
        | some we =>
          simp only [ht, he, Option.some.injEq] at h; subst h
          simp [FirTalos.instruction,
            adaptBwInstrs_sound sm f calls hCalls (none :: L) t wt ht,
            adaptBwInstrs_sound sm f calls hCalls (none :: L) e we he,
            Bind.bind, Except.bind, pure, Except.pure]
  | .br l, _, h => by
      simp only [adaptBwInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .ret, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .unreachable, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .f32Const _, _, h | .f64Const _, _, h | .call (.runtime _), _, h
  | .i32LtS, _, h | .i32GtS, _, h | .i32LeS, _, h | .i32GeS, _, h
  | .i32Clz, _, h | .i32Ctz, _, h | .i32Popcnt, _, h | .i32Mul, _, h | .i32DivS, _, h | .i32DivU, _, h
  | .i32RemS, _, h | .i32RemU, _, h | .i32Xor, _, h | .i32ShrS, _, h
  | .i32Rotl, _, h | .i32Rotr, _, h | .i64LtS, _, h
  | .i64LtU, _, h | .i64GtS, _, h | .i64GtU, _, h | .i64LeS, _, h | .i64LeU, _, h | .i64GeS, _, h
  | .i64GeU, _, h | .i64Clz, _, h | .i64Ctz, _, h | .i64Popcnt, _, h | .i64Add, _, h | .i64Sub, _, h
  | .i64Mul, _, h | .i64DivS, _, h | .i64DivU, _, h | .i64RemS, _, h | .i64RemU, _, h | .i64And, _, h
  | .i64Xor, _, h | .i64ShrS, _, h | .i64Rotl, _, h
  | .i64Rotr, _, h | .f32Eq, _, h | .f32Ne, _, h | .f32Lt, _, h | .f32Gt, _, h | .f32Le, _, h
  | .f32Ge, _, h | .f32Abs, _, h | .f32Neg, _, h | .f32Ceil, _, h | .f32Floor, _, h | .f32Trunc, _, h
  | .f32Nearest, _, h | .f32Sqrt, _, h | .f32Add, _, h | .f32Sub, _, h | .f32Mul, _, h | .f32Div, _, h
  | .f32Min, _, h | .f32Max, _, h | .f32Copysign, _, h | .f64Eq, _, h | .f64Ne, _, h | .f64Lt, _, h
  | .f64Gt, _, h | .f64Le, _, h | .f64Ge, _, h | .f64Abs, _, h | .f64Neg, _, h | .f64Ceil, _, h
  | .f64Floor, _, h | .f64Trunc, _, h | .f64Nearest, _, h | .f64Sqrt, _, h | .f64Add, _, h
  | .f64Sub, _, h | .f64Mul, _, h | .f64Div, _, h | .f64Min, _, h | .f64Max, _, h | .f64Copysign, _, h
  | .i32Load8S _ _, _, h | .i32Load16S _ _, _, h | .i32Load16U _ _, _, h | .i64Load _ _, _, h
  | .i64Load8S _ _, _, h | .i64Load8U _ _, _, h | .i64Load16S _ _, _, h | .i64Load16U _ _, _, h
  | .i64Load32S _ _, _, h | .i64Load32U _ _, _, h | .f32Load _, _, h | .f64Load _, _, h
  | .i32Store16 _ _, _, h | .i64Store _ _, _, h | .i64Store8 _ _, _, h | .i64Store16 _ _, _, h
  | .i64Store32 _ _, _, h | .f32Store _, _, h | .f64Store _, _, h | .memorySize, _, h | .memoryGrow, _, h
  | .i64ExtendI32S _, _, h | .i32Extend8S _, _, h
  | .i32Extend16S _, _, h | .i64Extend8S _, _, h | .i64Extend16S _, _, h | .i64Extend32S _, _, h
  | .f32ConvertI32S, _, h | .f32ConvertI32U, _, h | .f32ConvertI64S, _, h | .f32ConvertI64U, _, h
  | .f64ConvertI32S, _, h | .f64ConvertI32U, _, h | .f64ConvertI64S, _, h | .f64ConvertI64U, _, h
  | .i32TruncF32S _, _, h | .i32TruncF32U _, _, h | .i32TruncF64S _, _, h | .i32TruncF64U _, _, h
  | .i64TruncF32S _, _, h | .i64TruncF32U _, _, h | .i64TruncF64S _, _, h | .i64TruncF64U _, _, h
  | .i32TruncSatF32S _, _, h | .i32TruncSatF32U _, _, h | .i32TruncSatF64S _, _, h
  | .i32TruncSatF64U _, _, h | .i64TruncSatF32S _, _, h | .i64TruncSatF32U _, _, h
  | .i64TruncSatF64S _, _, h | .i64TruncSatF64U _, _, h | .f32DemoteF64, _, h | .f64PromoteF32, _, h
  | .i32ReinterpretF32 _, _, h | .i64ReinterpretF64 _, _, h | .f32ReinterpretI32 _, _, h
  | .f64ReinterpretI64 _, _, h => by cases h

private theorem adaptBwInstrs_sound (sm : FwModule) (f : FwFunction)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (is : List Fir.Wasm.Instruction) (ws : Wasm.Program),
    adaptBwInstrs (f.params.toList ++ f.locals.toList) calls L is = some ws →
    FirTalos.instructions sm f L is = .ok ws
  | [], _, h => by cases h; simp [FirTalos.instructions, pure, Except.pure]
  | i :: is, _, h => by
      simp only [adaptBwInstrs] at h
      cases h1 : adaptBwInstr (f.params.toList ++ f.locals.toList) calls L i with
      | none => simp [h1] at h
      | some w =>
        cases h2 : adaptBwInstrs (f.params.toList ++ f.locals.toList) calls L is with
        | none => simp [h1, h2] at h
        | some ws =>
          simp only [h1, h2, Option.some.injEq] at h; subst h
          have hw := adaptBwInstr_sound sm f calls hCalls L i w h1
          have hws := adaptBwInstrs_sound sm f calls hCalls L is ws h2
          simp [FirTalos.instructions, hw, hws, Bind.bind, Except.bind, pure, Except.pure]
end

private theorem adapted_body_of_same_map_bw {sm : FwModule} {f actual : FwFunction}
    {g : Wasm.Function} {prog : Wasm.Program} (calls : List (Name × Nat))
    (same : Same f actual)
    (hAdapt : FirTalos.function sm actual = .ok g)
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hEq : adaptBwInstrs (f.params.toList ++ f.locals.toList) calls [] f.body = some prog) :
    g.params = f.params.toList.map (fun b => FirTalos.abiKind b.2) ∧
    g.locals = f.locals.toList.map (fun b => FirTalos.abiKind b.2) ∧
    g.results = f.results.toList.map FirTalos.abiKind ∧
    g.body = prog ++ FirTalos.functionTerminal sm actual :=
  function_decomp_of_same same hAdapt (adaptBwInstrs_sound sm f calls hCalls [] f.body prog hEq)

/-! ### 3c. `Nat.lor` allocating & OOM refinement -/

private def lorPartsProg (nlIdx nhIdx : Nat) : Wasm.Program := [
  .localGet 4, .localGet 2, .ltU,
  .iff 0 0 [.localGet 0, .localGet 4, .call nlIdx, .localSet 6] [.const 0, .localSet 6],
  .localGet 4, .localGet 3, .ltU,
  .iff 0 0 [.localGet 1, .localGet 4, .call nlIdx, .localSet 8] [.const 0, .localSet 8],
  .localGet 6, .localGet 8, .or, .localSet 10,
  .localGet 4, .localGet 2, .ltU,
  .iff 0 0 [.localGet 0, .localGet 4, .call nhIdx, .localSet 7] [.const 0, .localSet 7],
  .localGet 4, .localGet 3, .ltU,
  .iff 0 0 [.localGet 1, .localGet 4, .call nhIdx, .localSet 9] [.const 0, .localSet 9],
  .localGet 7, .localGet 9, .or, .localSet 11]

private def scale8Prog (src dst : Nat) : Wasm.Program := [
  .localGet src, .localGet src, .add, .localSet dst,
  .localGet dst, .localGet dst, .add, .localSet dst,
  .localGet dst, .localGet dst, .add, .localSet dst]

private def lorFullProg (vnIdx ncIdx nlIdx nhIdx mnIdx baIdx : Nat) : Wasm.Program := [
  .localGet 0, .call vnIdx,
  .localGet 1, .call vnIdx,
  .localGet 0, .call ncIdx, .localSet 2,
  .localGet 1, .call ncIdx, .localSet 3,
  .localGet 2, .localGet 3, .gtU,
  .iff 0 0 [.localGet 2, .localSet 5] [.localGet 3, .localSet 5],
  .localGet 5, .const 1, .eq,
  .iff 0 0 ([.const 0, .localSet 4] ++ lorPartsProg nlIdx nhIdx ++ [
    .localGet 10, .localGet 11, .call mnIdx] ++
    ResidentNat.retypeRawObjectResultProgram 13 14 15) [],
  .const 0, .localSet 4,
  .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 5,
  .call baIdx, .localSet 13,
  .loop 0 0 ([
    .localGet 4, .localGet 5, .eq,
    .iff 0 0 ([.localGet 13] ++ ResidentNat.retypeRawObjectResultProgram 13 14 15) []] ++
    lorPartsProg nlIdx nhIdx ++
    scale8Prog 4 12 ++ [
    .localGet 13, .const (UInt32.ofNat headerBytes), .add, .localGet 12, .add,
    .localGet 10, .store32 0] ++
    scale8Prog 4 12 ++ [
    .localGet 13, .const (UInt32.ofNat headerBytes), .add, .localGet 12, .add,
    .localGet 11, .store32 4,
    .localGet 4, .const 1, .add, .localSet 4,
    .br 0])]

set_option maxRecDepth 2048 in
private theorem lorFunction_body_adapted {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : BitwiseCoreInstalled sm n g)
    {actual : FwFunction} {fn : Wasm.Function}
    (hSame : Same ResidentNatArithmetic.lorFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok fn) :
    fn.numParams = 2 ∧ fn.results.length = 1 ∧ fn.locals = List.replicate 14 .i32 ∧
    fn.body = lorFullProg inst.base.core.validateNaturalIdx inst.base.core.naturalCountIdx
      inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx
      inst.base.core.makeNaturalIdx inst.bigAllocIdx ++ FirTalos.functionTerminal sm actual := by
  have hDec := adapted_body_of_same_map_bw [
    (ResidentBigNumeric.validateNaturalName, inst.base.core.validateNaturalIdx),
    (ResidentBigNumeric.naturalCountName, inst.base.core.naturalCountIdx),
    (ResidentBigNumeric.naturalLowName, inst.base.core.naturalLowIdx),
    (ResidentBigNumeric.naturalHighName, inst.base.core.naturalHighIdx),
    (ResidentNumeric.makeNaturalName, inst.base.core.makeNaturalIdx),
    (ResidentBigNumeric.allocateName, inst.bigAllocIdx)] hSame hAdapt
    (by simp [inst.base.core.validateNaturalFound, inst.base.core.naturalCountFound,
      inst.base.core.naturalLowFound, inst.base.core.naturalHighFound,
      inst.base.core.makeNaturalFound, inst.bigAllocCall]) rfl
  refine ⟨by rw [Wasm.Function.numParams, hDec.1]; rfl,
    by rw [hDec.2.2.1]; rfl,
    by rw [hDec.2.1]; rfl,
    hDec.2.2.2⟩

/-- Execute `lorPartsProg` at limb index `i`, writing the low and high 32-bit halves of
`naturalLimbAt (x ||| y) i` into locals 10 and 11 while leaving store unchanged. -/
private theorem wp_lorParts {sm : FwModule} {n : Wasm.Module}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Store Unit} {wL wR : Word32} {x y i : Nat}
    {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hILt : i < UInt32.size)
    (hPL : loc.params.length = 2) (hLL : loc.locals.length = 14)
    (h0 : loc.get 0 = some (.i32 (UInt32.ofNat wL.value)))
    (h1 : loc.get 1 = some (.i32 (UInt32.ofNat wR.value)))
    (h2 : loc.get 2 = some (.i32 (UInt32.ofNat (naturalLimbs x).length)))
    (h3 : loc.get 3 = some (.i32 (UInt32.ofNat (naturalLimbs y).length)))
    (h4 : loc.get 4 = some (.i32 (UInt32.ofNat i)))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = 2 → loc'.locals.length = 14 →
      (∀ k, k ∉ [6, 7, 8, 9, 10, 11] → loc'.get k = loc.get k) →
      loc'.get 10 = some (.i32 (naturalLimbAt (x ||| y) i).toUInt32) →
      loc'.get 11 = some (.i32 ((naturalLimbAt (x ||| y) i) >>> (32 : UInt64)).toUInt32) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (lorPartsProg core.naturalLowIdx core.naturalHighIdx ++ rest) Q b
      { loc with values := [] } {} := by
  have hCxLt : (naturalLimbs x).length < UInt32.size :=
    Nat.lt_trans (naturalRep_limbCount_lt_max hMem hRepL) (by decide)
  have hCyLt : (naturalLimbs y).length < UInt32.size :=
    Nat.lt_trans (naturalRep_limbCount_lt_max hMem hRepR) (by decide)
  have hStepLoad : ∀ (pLoc cLoc dstLoc : Nat) (part : ResidentBigNumeric.NaturalLimbPart)
      (w : Word32) (v : Nat) (hRep : NaturalRep t w v) (hCvLt : (naturalLimbs v).length < UInt32.size)
      (loc0 : Wasm.Locals) (progRest : Wasm.Program),
      pLoc < 2 → cLoc < 4 → 6 ≤ dstLoc → dstLoc < 10 →
      loc0.params.length = 2 → loc0.locals.length = 14 →
      loc0.get pLoc = some (.i32 (UInt32.ofNat w.value)) →
      loc0.get cLoc = some (.i32 (UInt32.ofNat (naturalLimbs v).length)) →
      loc0.get 4 = some (.i32 (UInt32.ofNat i)) →
      (∀ loc1 : Wasm.Locals, loc1.params.length = 2 → loc1.locals.length = 14 →
        (∀ k, k ≠ dstLoc → loc1.get k = loc0.get k) →
        loc1.get dstLoc = some (.i32 (match part with
          | .low => (naturalLimbAt v i).toUInt32
          | .high => ((naturalLimbAt v i) >>> (32 : UInt64)).toUInt32)) →
        Wasm.wp n progRest Q b { loc1 with values := [] } {}) →
      Wasm.wp n (.localGet 4 :: .localGet cLoc :: .ltU ::
        .iff 0 0 [.localGet pLoc, .localGet 4,
          .call (match part with | .low => core.naturalLowIdx | .high => core.naturalHighIdx),
          .localSet dstLoc]
          [.const 0, .localSet dstLoc] :: progRest) Q b { loc0 with values := [] } {} := by
    intro pLoc cLoc dstLoc part w v hRep hCvLt loc0 progRest _ _ _ hDstLt hP0 hL0 hGp hGc hG4 hNext
    simp only [Wasm.wp_localGet_cons,
      show ({ loc0 with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hG4,
      show ({ loc0 with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get cLoc =
        some (.i32 (UInt32.ofNat (naturalLimbs v).length)) from hGc,
      Wasm.wp_ltU_cons]
    by_cases hLt : i < (naturalLimbs v).length
    · have hLtU : UInt32.ofNat i < UInt32.ofNat (naturalLimbs v).length := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt, UInt32.toNat_ofNat_of_lt' hCvLt]
        exact hLt
      rw [ite_eq_left hLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        show ({ loc0 with values := [] } : Wasm.Locals).get pLoc = some (.i32 (UInt32.ofNat w.value)) from hGp,
        show ({ loc0 with values := [.i32 (UInt32.ofNat w.value)] } : Wasm.Locals).get 4 =
          some (.i32 (UInt32.ofNat i)) from hG4]
      have hAt : (naturalLimbs v)[i]? = some (naturalLimbAt v i) := by
        unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]; rfl
      cases part with
      | low =>
        apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep hAt (tail := []))
        rintro b' _ ⟨rfl, rfl⟩
        obtain ⟨loc1, hSet1⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc0 with values := [.i32 (naturalLimbAt v i).toUInt32] })
          (value := .i32 (naturalLimbAt v i).toUInt32) (index := dstLoc) (by dsimp only; omega)
        have hLen1 := FirTalos.Correctness.locals_lengths_of_set? hSet1; dsimp only at hLen1
        have hUpd1 := FirTalos.Correctness.localUpdate_of_set? hSet1
        simp only [Wasm.wp_localSet_cons, hSet1, Wasm.wp_nil]
        exact hNext loc1 (by omega) (by omega) (fun k hk => hUpd1.2 hk) hUpd1.1
      | high =>
        apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep hAt (tail := []))
        rintro b' _ ⟨rfl, rfl⟩
        obtain ⟨loc1, hSet1⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc0 with values := [.i32 ((naturalLimbAt v i) >>> (32 : UInt64)).toUInt32] })
          (value := .i32 ((naturalLimbAt v i) >>> (32 : UInt64)).toUInt32) (index := dstLoc) (by dsimp only; omega)
        have hLen1 := FirTalos.Correctness.locals_lengths_of_set? hSet1; dsimp only at hLen1
        have hUpd1 := FirTalos.Correctness.localUpdate_of_set? hSet1
        simp only [Wasm.wp_localSet_cons, hSet1, Wasm.wp_nil]
        exact hNext loc1 (by omega) (by omega) (fun k hk => hUpd1.2 hk) hUpd1.1
    · have hNotLtU : ¬ (UInt32.ofNat i < UInt32.ofNat (naturalLimbs v).length) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt, UInt32.toNat_ofNat_of_lt' hCvLt]
        exact hLt
      rw [ite_eq_right hNotLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hZero : naturalLimbAt v i = 0 := by
        unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hLt)]; rfl
      obtain ⟨loc1, hSet1⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { loc0 with values := [.i32 0] }) (value := .i32 0) (index := dstLoc) (by dsimp only; omega)
      have hLen1 := FirTalos.Correctness.locals_lengths_of_set? hSet1; dsimp only at hLen1
      have hUpd1 := FirTalos.Correctness.localUpdate_of_set? hSet1
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localSet_cons, hSet1, Wasm.wp_nil]
      refine hNext loc1 (by omega) (by omega) (fun k hk => hUpd1.2 hk) ?_
      rw [hZero]; cases part <;> exact hUpd1.1
  unfold lorPartsProg
  simp only [List.cons_append, List.nil_append]
  refine hStepLoad 0 2 6 .low wL x hRepL hCxLt loc _ (by decide) (by decide) (by decide) (by decide)
    hPL hLL h0 h2 h4 fun l6 hP6 hL6 hO6 hG6 => ?_
  refine hStepLoad 1 3 8 .low wR y hRepR hCyLt l6 _ (by decide) (by decide) (by decide) (by decide)
    hP6 hL6 (by rw [hO6 1 (by decide)]; exact h1) (by rw [hO6 3 (by decide)]; exact h3)
    (by rw [hO6 4 (by decide)]; exact h4) fun l8 hP8 hL8 hO8 hG8 => ?_
  have hL8_6 : ({ l8 with values := [] } : Wasm.Locals).get 6 = some (.i32 (naturalLimbAt x i).toUInt32) := by
    change l8.get 6 = _; rw [hO8 6 (by decide)]; exact hG6
  simp only [Wasm.wp_localGet_cons, hL8_6,
    show ({ l8 with values := [.i32 (naturalLimbAt x i).toUInt32] } : Wasm.Locals).get 8 =
      some (.i32 (naturalLimbAt y i).toUInt32) from hG8, Wasm.wp_or_cons]
  have hOrLo : (naturalLimbAt x i).toUInt32 ||| (naturalLimbAt y i).toUInt32 =
      (naturalLimbAt (x ||| y) i).toUInt32 := by
    rw [naturalLimbAt_lor, (u64_or_halves _ _).1]
  rw [hOrLo]
  obtain ⟨l10, hS10⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l8 with values := [.i32 (naturalLimbAt (x ||| y) i).toUInt32] })
    (value := .i32 (naturalLimbAt (x ||| y) i).toUInt32) (index := 10) (by dsimp only; omega)
  have hLen10 := FirTalos.Correctness.locals_lengths_of_set? hS10; dsimp only at hLen10
  have hUpd10 := FirTalos.Correctness.localUpdate_of_set? hS10
  simp only [Wasm.wp_localSet_cons, hS10]
  refine hStepLoad 0 2 7 .high wL x hRepL hCxLt l10 _ (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
    (by rw [hUpd10.2 (by decide)]; change l8.get 0 = _; rw [hO8 0 (by decide), hO6 0 (by decide)]; exact h0)
    (by rw [hUpd10.2 (by decide)]; change l8.get 2 = _; rw [hO8 2 (by decide), hO6 2 (by decide)]; exact h2)
    (by rw [hUpd10.2 (by decide)]; change l8.get 4 = _; rw [hO8 4 (by decide), hO6 4 (by decide)]; exact h4)
    fun l7 hP7 hL7 hO7 hG7 => ?_
  refine hStepLoad 1 3 9 .high wR y hRepR hCyLt l7 _ (by decide) (by decide) (by decide) (by decide)
    hP7 hL7
    (by rw [hO7 1 (by decide), hUpd10.2 (by decide)]; change l8.get 1 = _; rw [hO8 1 (by decide), hO6 1 (by decide)]; exact h1)
    (by rw [hO7 3 (by decide), hUpd10.2 (by decide)]; change l8.get 3 = _; rw [hO8 3 (by decide), hO6 3 (by decide)]; exact h3)
    (by rw [hO7 4 (by decide), hUpd10.2 (by decide)]; change l8.get 4 = _; rw [hO8 4 (by decide), hO6 4 (by decide)]; exact h4)
    fun l9 hP9 hL9 hO9 hG9 => ?_
  have hL9_7 : ({ l9 with values := [] } : Wasm.Locals).get 7 =
      some (.i32 ((naturalLimbAt x i) >>> (32 : UInt64)).toUInt32) := by
    change l9.get 7 = _; rw [hO9 7 (by decide)]; exact hG7
  simp only [Wasm.wp_localGet_cons, hL9_7,
    show ({ l9 with values := [.i32 ((naturalLimbAt x i) >>> (32 : UInt64)).toUInt32] } : Wasm.Locals).get 9 =
      some (.i32 ((naturalLimbAt y i) >>> (32 : UInt64)).toUInt32) from hG9, Wasm.wp_or_cons]
  have hOrHi : ((naturalLimbAt x i) >>> (32 : UInt64)).toUInt32 |||
      ((naturalLimbAt y i) >>> (32 : UInt64)).toUInt32 =
      ((naturalLimbAt (x ||| y) i) >>> (32 : UInt64)).toUInt32 := by
    rw [naturalLimbAt_lor, (u64_or_halves _ _).2]
  rw [hOrHi]
  obtain ⟨l11, hS11⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l9 with values := [.i32 ((naturalLimbAt (x ||| y) i) >>> (32 : UInt64)).toUInt32] })
    (value := .i32 ((naturalLimbAt (x ||| y) i) >>> (32 : UInt64)).toUInt32) (index := 11) (by dsimp only; omega)
  have hLen11 := FirTalos.Correctness.locals_lengths_of_set? hS11; dsimp only at hLen11
  have hUpd11 := FirTalos.Correctness.localUpdate_of_set? hS11
  simp only [Wasm.wp_localSet_cons, hS11]
  refine hCont l11 (by omega) (by omega) ?_ ?_ hUpd11.1
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨h6, h7, h8, h9, h10, h11⟩ := hk
    rw [hUpd11.2 h11]; change l9.get k = _
    rw [hO9 k h9, hO7 k h7, hUpd10.2 h10]; change l8.get k = _
    rw [hO8 k h8, hO6 k h6]
  · rw [hUpd11.2 (by decide)]; change l9.get 10 = _
    rw [hO9 10 (by decide), hO7 10 (by decide)]; exact hUpd10.1

/-- Complete allocating & OOM Wasm refinement for `ResidentNatArithmetic.lorFunction` on
ALL canonical `NaturalRep` inputs! -/
theorem lor_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g lorIdx : Nat}
    {lorActual : FwFunction} {lorFn : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (inst : BitwiseCoreInstalled sm n g)
    (hSame : Same ResidentNatArithmetic.lorFunction lorActual)
    (hAdapt : FirTalos.function sm lorActual = .ok lorFn)
    (hFound : n.funcs[lorIdx]? = some lorFn)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {wL wR : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hBlkR : LiveNaturalBlock a.host.runtime.heap wR y) :
    NatOpOutcome n R view full g a b (x ||| y)
      (fun b' res =>
        Wasm.TerminatesWith {} n lorIdx b ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat res.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n lorIdx b ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") := by
  have hPagesPos : 0 < b.mem.pages := by
    have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
      Nat.le_trans alloc.startBase (alloc.startLe rel)
    obtain ⟨t', hRel', hMir'⟩ := (alloc.store rel).memory
    have hCur : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRel'.size_eq, ← hMir'.cursor]; exact hMir'.frontier.cursorInBounds
    unfold heapBase at hBase; unfold wasmPageBytes at hCur; omega
  by_cases hFits : x ||| y ≤ maxImmediatePayload
  · refine .immediate hFits ?_
    exact terminatesWith_lor_immediate inst.base.core hSame hAdapt (by simp [inst.base.closed])
      (by simpa [inst.base.closed] using hFound) hMem hPagesPos hRepL hRepR hFits
  · have hLarge : maxImmediatePayload < x ||| y := Nat.lt_of_not_le hFits
    set cx := (naturalLimbs x).length
    set cy := (naturalLimbs y).length
    set k := (naturalLimbs (x ||| y)).length
    have hKEq : k = max cx cy := naturalLimbs_lor_length x y
    have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
    have hCyLt : cy < 536870908 := naturalRep_limbCount_lt_max hMem hRepR
    have hKLt : k < 536870908 := by omega
    have hKPos : 0 < k := naturalLimbs_length_pos (x ||| y)
    obtain ⟨hNP, hNR, hLocTy, hBody⟩ := lorFunction_body_adapted inst hSame hAdapt
    have hPrefix : ∀ (Q : Wasm.Assertion Unit),
        (∀ loc : Wasm.Locals,
          loc.params.length = 2 → loc.locals.length = 14 →
          loc.get 0 = some (.i32 (UInt32.ofNat wL.value)) →
          loc.get 1 = some (.i32 (UInt32.ofNat wR.value)) →
          loc.get 2 = some (.i32 (UInt32.ofNat cx)) →
          loc.get 3 = some (.i32 (UInt32.ofNat cy)) →
          loc.get 5 = some (.i32 (UInt32.ofNat k)) →
          Wasm.wp n ([
            .localGet 5, .const 1, .eq,
            .iff 0 0 ([.const 0, .localSet 4] ++
              lorPartsProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++ [
              .localGet 10, .localGet 11, .call inst.base.core.makeNaturalIdx] ++
              ResidentNat.retypeRawObjectResultProgram 13 14 15) [],
            .const 0, .localSet 4,
            .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 5,
            .call inst.bigAllocIdx, .localSet 13,
            .loop 0 0 ([
              .localGet 4, .localGet 5, .eq,
              .iff 0 0 ([.localGet 13] ++ ResidentNat.retypeRawObjectResultProgram 13 14 15) []] ++
              lorPartsProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++
              scale8Prog 4 12 ++ [
              .localGet 13, .const (UInt32.ofNat headerBytes), .add, .localGet 12, .add,
              .localGet 10, .store32 0] ++
              scale8Prog 4 12 ++ [
              .localGet 13, .const (UInt32.ofNat headerBytes), .add, .localGet 12, .add,
              .localGet 11, .store32 4,
              .localGet 4, .const 1, .add, .localSet 4,
              .br 0])] ++ FirTalos.functionTerminal sm lorActual) Q b { loc with values := [] } {}) →
        Wasm.wp n lorFn.body Q b
          (lorFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
            Wasm.Value.i32 (UInt32.ofNat wL.value)] ++ tail).take lorFn.numParams).reverse) {} := by
      intro Q hCont
      rw [hBody]
      set entry := lorFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
        Wasm.Value.i32 (UInt32.ofNat wL.value)] ++ tail).take lorFn.numParams).reverse
      have hEP : entry.params.length = 2 := by simp [entry, Wasm.Function.toLocals, hNP]
      have hEL : entry.locals.length = 14 := by simp [entry, Wasm.Function.toLocals, hLocTy]
      have hEV : entry = { entry with values := [] } := by simp [entry, Wasm.Function.toLocals]
      have hE0 : entry.get 0 = some (.i32 (UInt32.ofNat wL.value)) := by
        simp [entry, Wasm.Function.toLocals, hNP]
      have hE1 : entry.get 1 = some (.i32 (UInt32.ofNat wR.value)) := by
        simp [entry, Wasm.Function.toLocals, hNP]
      rw [hEV]
      unfold lorFullProg
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 =
          some (.i32 (UInt32.ofNat wL.value)) from hE0]
      apply Wasm.wp_call_tw (inst.base.core.validateNatural hMem hRepL (tail := []))
      intro f1 _ ⟨hf1, hvs1⟩; rw [hf1, hvs1]
      simp only [Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wR.value)) from hE1]
      apply Wasm.wp_call_tw (inst.base.core.validateNatural hMem hRepR (tail := []))
      intro f2 _ ⟨hf2, hvs2⟩; rw [hf2, hvs2]
      simp only [Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wL.value)) from hE0]
      apply Wasm.wp_call_tw (inst.base.core.naturalCount hMem hRepL (tail := []))
      intro f3 _ ⟨hf3, hvs3⟩; rw [hf3, hvs3]
      change Wasm.wp n (.localSet 2 :: _) _ b { entry with values := [.i32 (UInt32.ofNat cx)] } {}
      obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { entry with values := [.i32 (UInt32.ofNat cx)] })
        (value := .i32 (UInt32.ofNat cx)) (index := 2) (by dsimp only; omega)
      have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
      have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
      simp only [Wasm.wp_localSet_cons, hS2, Wasm.wp_localGet_cons,
        show ({ l2 with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wR.value)) from by
          change l2.get 1 = _; rw [hU2.2 (by decide)]; exact hE1]
      apply Wasm.wp_call_tw (inst.base.core.naturalCount hMem hRepR (tail := []))
      intro f4 _ ⟨hf4, hvs4⟩; rw [hf4, hvs4]
      change Wasm.wp n (.localSet 3 :: _) _ b { l2 with values := [.i32 (UInt32.ofNat cy)] } {}
      obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l2 with values := [.i32 (UInt32.ofNat cy)] })
        (value := .i32 (UInt32.ofNat cy)) (index := 3) (by dsimp only; omega)
      have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
      have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
      have hL3_2 : ({ l3 with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt32.ofNat cx)) := by
        change l3.get 2 = _; rw [hU3.2 (by decide)]; exact hU2.1
      simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_localGet_cons, hL3_2,
        show ({ l3 with values := [.i32 (UInt32.ofNat cx)] } : Wasm.Locals).get 3 =
          some (.i32 (UInt32.ofNat cy)) from hU3.1, Wasm.wp_gtU_cons]
      have hU32 : UInt32.size = 4294967296 := rfl
      by_cases hGt : cy < cx
      · have hGtU : UInt32.ofNat cx > UInt32.ofNat cy := by
          rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]; exact hGt
        have hKIsX : k = cx := by omega
        rw [ite_eq_left hGtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l3 with values := [.i32 (UInt32.ofNat cx)] })
          (value := .i32 (UInt32.ofNat cx)) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [Wasm.wp_localGet_cons, hL3_2]; dsimp only
        rw [Wasm.wp_localSet_cons]; dsimp only
        rw [hS5]; dsimp only
        rw [Wasm.wp_nil]; dsimp only
        simpa only [List.cons_append, List.nil_append] using hCont l5 (by omega) (by omega)
          (by rw [hU5.2 (by decide)]; change l3.get 0 = _; rw [hU3.2 (by decide)]; change l2.get 0 = _; rw [hU2.2 (by decide)]; exact hE0)
          (by rw [hU5.2 (by decide)]; change l3.get 1 = _; rw [hU3.2 (by decide)]; change l2.get 1 = _; rw [hU2.2 (by decide)]; exact hE1)
          (by rw [hU5.2 (by decide)]; change l3.get 2 = _; rw [hU3.2 (by decide)]; exact hU2.1)
          (by rw [hU5.2 (by decide)]; exact hU3.1)
          (by rw [hKIsX]; exact hU5.1)
      · have hNotGtU : ¬ (UInt32.ofNat cx > UInt32.ofNat cy) := by
          rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]; exact hGt
        have hKIsY : k = cy := by omega
        rw [ite_eq_right hNotGtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l3 with values := [.i32 (UInt32.ofNat cy)] })
          (value := .i32 (UInt32.ofNat cy)) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [Wasm.wp_localGet_cons,
          show ({ l3 with values := [] } : Wasm.Locals).get 3 = some (.i32 (UInt32.ofNat cy)) from hU3.1]
        dsimp only
        rw [Wasm.wp_localSet_cons]; dsimp only
        rw [hS5]; dsimp only
        rw [Wasm.wp_nil]; dsimp only
        simpa only [List.cons_append, List.nil_append] using hCont l5 (by omega) (by omega)
          (by rw [hU5.2 (by decide)]; change l3.get 0 = _; rw [hU3.2 (by decide)]; change l2.get 0 = _; rw [hU2.2 (by decide)]; exact hE0)
          (by rw [hU5.2 (by decide)]; change l3.get 1 = _; rw [hU3.2 (by decide)]; change l2.get 1 = _; rw [hU2.2 (by decide)]; exact hE1)
          (by rw [hU5.2 (by decide)]; change l3.get 2 = _; rw [hU3.2 (by decide)]; exact hU2.1)
          (by rw [hU5.2 (by decide)]; exact hU3.1)
          (by rw [hKIsY]; exact hU5.1)
    rcases natural_allocBlock_dispatch alloc rel inst.base.allocAdapted
        (by simp [inst.base.closed]) (by simpa [inst.base.closed] using inst.base.allocFound)
        inst.base.memory32 hLarge hKLt with
      ⟨s', rest', addr, b1, hAllocIn, hAddrFit, hAddrIn, hPagesLe, hCapB1, hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
      ⟨hNone, hExceed, hAllocOom, hFull, hViewOom⟩
    · refine .allocated hLarge s' rest' addr
        { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x ||| y) }
        hAllocIn hRel' ?_
      refine terminatesWith_of_wp_closed inst.base.closed hFound ?_
      refine hPrefix _ fun loc hPL hLL h0 h1 h2 h3 h5 => ?_
      by_cases hK1 : k = 1
      · have hLt64 : x ||| y < UInt64.size := (naturalLimbs_length_eq_one_iff (x ||| y)).mp hK1
        have hLimb0 : naturalLimbAt (x ||| y) 0 = UInt64.ofNat (x ||| y) := by
          apply UInt64.toNat_inj.mp
          rw [naturalLimbAt_toNat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hLt64,
            UInt64.toNat_ofNat_of_lt' hLt64]
        have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes := by
          rw [hK1]; decide
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hMakeRun := makeNatural_oneLimb_runs inst.base.closed inst.base.oneLimbCall inst.base.allocCall
          inst.base.makeNatAdapted inst.base.makeNatFound inst.base.oneLimbAdapted inst.base.oneLimbFound
          hLarge hLt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 5 = some (.i32 1) from by
            change loc.get 5 = _; rw [hK1] at h5; exact h5,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
        have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
        have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, List.append_assoc,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS4]
        refine wp_lorParts inst.base.core hMem hRepL hRepR (by decide) (by omega) (by omega)
          (by rw [hU4.2 (by decide)]; exact h0) (by rw [hU4.2 (by decide)]; exact h1)
          (by rw [hU4.2 (by decide)]; exact h2) (by rw [hU4.2 (by decide)]; exact h3) hU4.1
          fun lp hPp hLp _ hG10 hG11 => ?_
        rw [hLimb0] at hG10 hG11
        simp only [Wasm.wp_localGet_cons,
          show ({ lp with values := [] } : Wasm.Locals).get 10 =
            some (.i32 (UInt64.ofNat (x ||| y)).toUInt32) from hG10,
          show ({ lp with values := [.i32 (UInt64.ofNat (x ||| y)).toUInt32] } : Wasm.Locals).get 11 =
            some (.i32 ((UInt64.ofNat (x ||| y)) >>> (32 : UInt64)).toUInt32) from hG11]
        apply Wasm.wp_call_tw hMakeRun
        rintro bF _ ⟨rfl, rfl⟩
        have hP1 : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x ||| y) } : Store Unit).mem.pages := by
          simp only [writeNaturalBytes_pages]; omega
        refine wp_retypeRawObject 13 14 15 hP1 (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by decide) (by decide) ?_
        simp [FunctionBodyPost, hNP, hNR]
      · have hNe1 : UInt32.ofNat k ≠ 1 := by
          intro hEq
          have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1
          exact hK1 h1
        have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes * k := by
          unfold align8 headerBytes naturalLimbBytes; omega
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hAddrFit32 : (UInt32.ofNat addr.value).toNat + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hAddrIn32 : (UInt32.ofNat addr.value).toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hBigRun := bigAllocate_nat_runs inst.base.closed inst.oomCall inst.base.allocCall
          inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocRun hAddrIn32 (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat k)) from h5,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
        have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
        have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localSet_cons, hS4, Wasm.wp_localGet_cons,
          show ({ l4 with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat k)) from by
              change l4.get 5 = _; rw [hU4.2 (by decide)]; exact h5]
        apply Wasm.wp_call_tw hBigRun
        rintro bHdr _ ⟨rfl, rfl⟩
        set hdrMem := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
          bigNaturalMarker (UInt32.ofNat k) (UInt32.ofNat (headerBytes + naturalLimbBytes * k))
        obtain ⟨l13, hS13⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l4 with values := [.i32 (UInt32.ofNat addr.value)] })
          (value := .i32 (UInt32.ofNat addr.value)) (index := 13) (by dsimp only; omega)
        have hL13 := FirTalos.Correctness.locals_lengths_of_set? hS13; dsimp only at hL13
        have hU13 := FirTalos.Correctness.localUpdate_of_set? hS13
        simp only [Wasm.wp_localSet_cons, hS13]
        -- Loop invariant: after writing `i ≤ k` limbs, memory is `writeLimbs32 hdrMem addr 0 ((naturalLimbs (x ||| y)).take i)`
        let Inv : Wasm.AssertionF Unit := fun st s =>
          s.values = [] ∧ s.params.length = 2 ∧ s.locals.length = 14 ∧
          s.get 0 = some (.i32 (UInt32.ofNat wL.value)) ∧
          s.get 1 = some (.i32 (UInt32.ofNat wR.value)) ∧
          s.get 2 = some (.i32 (UInt32.ofNat cx)) ∧
          s.get 3 = some (.i32 (UInt32.ofNat cy)) ∧
          s.get 5 = some (.i32 (UInt32.ofNat k)) ∧
          s.get 13 = some (.i32 (UInt32.ofNat addr.value)) ∧
          ∃ i : Nat, i ≤ k ∧ s.get 4 = some (.i32 (UInt32.ofNat i)) ∧
            st = { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i) }
        let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
          match s.get 4 with
          | some (.i32 idx) => k - idx.toNat
          | _ => 0
        have hInv0 : Inv { b1 with mem := hdrMem } { l13 with values := [] } := by
          refine ⟨rfl, by dsimp only; omega, by dsimp only; omega,
            by change l13.get 0 = _; rw [hU13.2 (by decide)]; change l4.get 0 = _; rw [hU4.2 (by decide)]; exact h0,
            by change l13.get 1 = _; rw [hU13.2 (by decide)]; change l4.get 1 = _; rw [hU4.2 (by decide)]; exact h1,
            by change l13.get 2 = _; rw [hU13.2 (by decide)]; change l4.get 2 = _; rw [hU4.2 (by decide)]; exact h2,
            by change l13.get 3 = _; rw [hU13.2 (by decide)]; change l4.get 3 = _; rw [hU4.2 (by decide)]; exact h3,
            by change l13.get 5 = _; rw [hU13.2 (by decide)]; change l4.get 5 = _; rw [hU4.2 (by decide)]; exact h5,
            hU13.1, 0, Nat.zero_le k,
            by change l13.get 4 = _; rw [hU13.2 (by decide)]; exact hU4.1, rfl⟩
        refine Wasm.wp_loop_cons Inv μ hInv0 ?_
        rintro cur s ⟨hVals, hPs, hLs, hS0, hS1, hS2, hS3, hS5, hS13v, i, hiLe, hS4v, rfl⟩
        have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
        rw [hSVal]
        simp only [Wasm.wp_localGet_cons,
          show ({ s with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hS4v,
          show ({ s with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 5 =
            some (.i32 (UInt32.ofNat k)) from hS5, Wasm.wp_eq_cons]
        by_cases hDone : i = k
        · subst hDone
          rw [ite_eq_left rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons,
            show ({ s with values := [] } : Wasm.Locals).get 13 = some (.i32 (UInt32.ofNat addr.value)) from hS13v]
          have hTakeAll : (naturalLimbs (x ||| y)).take k = naturalLimbs (x ||| y) := List.take_length
          have hMemEq : writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take k) =
              writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x ||| y) := by
            rw [hTakeAll]
            have hEq := writeLimbs32_writeHeader32_eq_writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x ||| y)
              (by rw [hBytesEq]; exact hAddrFit32)
            simpa only [hdrMem, k, hBytesEq] using hEq
          rw [hMemEq]
          have hP1 : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x ||| y) } : Store Unit).mem.pages := by
            simp only [writeNaturalBytes_pages]; omega
          refine wp_retypeRawObject 13 14 15 hP1 (by omega) (by omega) (by omega) (by decide) (by decide) ?_
          simp [FunctionBodyPost, hNP, hNR]
        · have hiLt : i < k := Nat.lt_of_le_of_ne hiLe hDone
          have hNeK : UInt32.ofNat i ≠ UInt32.ofNat k := by
            intro hEq
            have h1 := congrArg UInt32.toNat hEq
            rw [UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1
            exact hDone h1
          rw [ite_eq_right hNeK]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          -- Frame both `x` and `y` in `cur` using `liveNaturalBlock_frame_after_alloc`!
          have hCurPages : (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i)).pages =
              b1.mem.pages := by
            rw [writeLimbs32_pages]; rfl
          have hCurOut : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * k) ≤ z →
              (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i)).bytes z =
                b1.mem.bytes z := by
            intro z hz
            have hTakeLen : ((naturalLimbs (x ||| y)).take i).length = i := by simp; omega
            have hAddrFitNat : addr.value + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
              rw [← UInt32.toNat_ofNat_of_lt' addr.isLt]; exact hAddrFit32
            rw [writeLimbs32_outside _ _ 0 _ z
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, Nat.zero_add, hTakeLen]
                  have hU : UInt32.size = 4294967296 := rfl
                  unfold headerBytes naturalLimbBytes at hAddrFitNat ⊢; rw [hU] at hAddrFitNat ⊢; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, Nat.zero_add, hTakeLen]
                  unfold headerBytes naturalLimbBytes at hz ⊢; omega)]
            exact writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ z
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  have hU : UInt32.size = 4294967296 := rfl
                  unfold headerBytes naturalLimbBytes at hAddrFitNat; unfold headerBytes
                  rw [hU] at hAddrFitNat ⊢; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  unfold headerBytes naturalLimbBytes at hz; unfold headerBytes; omega)
          have hAddrLoc' : a.host.runtime.heap.heapCursor ≤ addr.value ∨
              ∃ r ∈ a.host.runtime.heap.released,
                r.address.value = addr.value ∧ r.bytes = headerBytes + naturalLimbBytes * k :=
            hAddrLoc.elim .inl fun ⟨r, hr, hA, hB⟩ => .inr ⟨r, hr, congrArg Word32.value hA, hB.trans hBytesEq⟩
          have hLiveFrameL := liveNaturalBlock_frame_after_alloc
            (cur := { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i) })
            (bytes := headerBytes + naturalLimbBytes * k)
            hMem hRepL hBlkL hPagesLe (by simp [hCurPages]) (by simp [hCurPages]; exact hCapB1)
            (fun z hLo hHi hNR => (hLiveUnch z).elim (fun hIn => absurd hIn (by
              rw [hBytesEq]
              rcases hAddrLoc' with hBump | ⟨r, hr, hEqA, hEqB⟩
              · omega
              · rcases hNR r hr with h1 | h2 <;> omega)) (fun hAll => hAll z hLo hHi hNR))
            hAddrLoc' hCurOut
          have hLiveFrameR := liveNaturalBlock_frame_after_alloc
            (cur := { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i) })
            (bytes := headerBytes + naturalLimbBytes * k)
            hMem hRepR hBlkR hPagesLe (by simp [hCurPages]) (by simp [hCurPages]; exact hCapB1)
            (fun z hLo hHi hNR => (hLiveUnch z).elim (fun hIn => absurd hIn (by
              rw [hBytesEq]
              rcases hAddrLoc' with hBump | ⟨r, hr, hEqA, hEqB⟩
              · omega
              · rcases hNR r hr with h1 | h2 <;> omega)) (fun hAll => hAll z hLo hHi hNR))
            hAddrLoc' hCurOut
          rw [List.append_assoc, List.append_assoc, List.append_assoc]
          refine wp_lorParts inst.base.core hLiveFrameL.1 hLiveFrameL.2 hLiveFrameR.2
            (by change i < 4294967296; omega) hPs hLs hS0 hS1 hS2 hS3 hS4v
            fun lp hPp hLp hOp hG10 hG11 => ?_
          have hP4 : lp.get 4 = some (.i32 (UInt32.ofNat i)) := by rw [hOp 4 (by decide)]; exact hS4v
          have hP13 : lp.get 13 = some (.i32 (UInt32.ofNat addr.value)) := by rw [hOp 13 (by decide)]; exact hS13v
          -- First `scale8` + `store32 0` + second `scale8` + `store32 4` + `i := i + 1` + `br 0`
          obtain ⟨ls1, hSs1⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lp with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] })
            (value := .i32 (UInt32.ofNat i + UInt32.ofNat i)) (index := 12) (by dsimp only; omega)
          have hLs1 := FirTalos.Correctness.locals_lengths_of_set? hSs1; dsimp only at hLs1
          have hUs1 := FirTalos.Correctness.localUpdate_of_set? hSs1
          obtain ⟨ls2, hSs2⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls1 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] })
            (value := .i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i)))
            (index := 12) (by dsimp only; omega)
          have hLs2 := FirTalos.Correctness.locals_lengths_of_set? hSs2; dsimp only at hLs2
          have hUs2 := FirTalos.Correctness.localUpdate_of_set? hSs2
          obtain ⟨ls3, hSs3⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls2 with values := [.i32 (UInt32.ofNat (naturalLimbBytes * i))] })
            (value := .i32 (UInt32.ofNat (naturalLimbBytes * i))) (index := 12) (by dsimp only; omega)
          have hLs3 := FirTalos.Correctness.locals_lengths_of_set? hSs3; dsimp only at hLs3
          have hUs3 := FirTalos.Correctness.localUpdate_of_set? hSs3
          have hLs3_keep : ∀ m, m ≠ 12 → ls3.get m = lp.get m := fun m hm => by
            rw [hUs3.2 hm]; change ls2.get m = _; rw [hUs2.2 hm]; change ls1.get m = _; rw [hUs1.2 hm]; rfl
          have hFit1 : addr.value + 32 + 8 * k < 4294967296 := by
            have hU : UInt32.size = 4294967296 := rfl
            unfold headerBytes naturalLimbBytes at hAddrFit; rw [hU] at hAddrFit; omega
          have hIn1 : addr.value + 32 + 8 * k ≤ b1.mem.pages * 65536 := by
            unfold wasmPageBytes headerBytes naturalLimbBytes at hAddrIn; omega
          have hBaseNat : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i)).toNat =
              addr.value + headerBytes + naturalLimbBytes * i := by
            have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
            have hU : UInt32.size = 4294967296 := rfl
            rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' addr.isLt,
              UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
              UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega), hB, hL]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hStore0In : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * i)).toNat + (0 : UInt32).toNat + 4 >
              (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i)).pages * 65536) := by
            rw [hCurPages, hBaseNat]; change ¬ (addr.value + 32 + 8 * i + 0 + 4 > _); omega
          have hStore4In : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * i)).toNat + (4 : UInt32).toNat + 4 >
              ((writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 0)
                (naturalLimbAt (x ||| y) i).toUInt32).pages * 65536) := by
            have hW32P : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
            rw [hW32P, hCurPages, hBaseNat]
            have hLe : addr.value + headerBytes + naturalLimbBytes * i + (4 : UInt32).toNat + 4 ≤
                addr.value + 32 + 8 * k := by
              unfold headerBytes naturalLimbBytes; change addr.value + 32 + 8 * i + 4 + 4 ≤ _; clear * - hiLt; omega
            exact Nat.not_lt.mpr (Nat.le_trans hLe hIn1)
          unfold scale8Prog
          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
            show ({ lp with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hP4,
            show ({ lp with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hP4,
            Wasm.wp_add_cons, Wasm.wp_localSet_cons, hSs1,
            show ({ ls1 with values := [] } : Wasm.Locals).get 12 = some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUs1.1,
            show ({ ls1 with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] } : Wasm.Locals).get 12 =
              some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUs1.1,
            hSs2,
            show ({ ls2 with values := [] } : Wasm.Locals).get 12 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUs2.1,
            show ({ ls2 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] } :
              Wasm.Locals).get 12 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUs2.1,
            scale8_u32 i (by omega), hSs3,
            show ({ ls3 with values := [] } : Wasm.Locals).get 13 = some (.i32 (UInt32.ofNat addr.value)) from by
              change ls3.get 13 = _; rw [hLs3_keep 13 (by decide)]; exact hP13,
            Wasm.wp_const_cons,
            show ({ ls3 with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } :
              Wasm.Locals).get 12 = some (.i32 (UInt32.ofNat (naturalLimbBytes * i))) from hUs3.1,
            limbAddr_comm_add,
            show ({ ls3 with values := [.i32 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i))] } :
              Wasm.Locals).get 10 = some (.i32 (naturalLimbAt (x ||| y) i).toUInt32) from by
                change ls3.get 10 = _; rw [hLs3_keep 10 (by decide)]; exact hG10,
            Wasm.wp_store32_cons, ite_eq_right hStore0In]
          -- Second `scale8` + `store32 4`
          obtain ⟨lt1, hSt1⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls3 with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] })
            (value := .i32 (UInt32.ofNat i + UInt32.ofNat i)) (index := 12) (by dsimp only; omega)
          have hLt1 := FirTalos.Correctness.locals_lengths_of_set? hSt1; dsimp only at hLt1
          have hUt1 := FirTalos.Correctness.localUpdate_of_set? hSt1
          obtain ⟨lt2, hSt2⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lt1 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] })
            (value := .i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i)))
            (index := 12) (by dsimp only; omega)
          have hLt2 := FirTalos.Correctness.locals_lengths_of_set? hSt2; dsimp only at hLt2
          have hUt2 := FirTalos.Correctness.localUpdate_of_set? hSt2
          obtain ⟨lt3, hSt3⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lt2 with values := [.i32 (UInt32.ofNat (naturalLimbBytes * i))] })
            (value := .i32 (UInt32.ofNat (naturalLimbBytes * i))) (index := 12) (by dsimp only; omega)
          have hLt3 := FirTalos.Correctness.locals_lengths_of_set? hSt3; dsimp only at hLt3
          have hUt3 := FirTalos.Correctness.localUpdate_of_set? hSt3
          have hLt3_keep : ∀ m, m ≠ 12 → lt3.get m = lp.get m := fun m hm => by
            rw [hUt3.2 hm]; change lt2.get m = _; rw [hUt2.2 hm]; change lt1.get m = _
            rw [hUt1.2 hm]; change ls3.get m = _; exact hLs3_keep m hm
          have hLs3_4 : ls3.get 4 = some (.i32 (UInt32.ofNat i)) := by rw [hLs3_keep 4 (by decide)]; exact hP4
          simp only [show ({ ls3 with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hLs3_4,
            show ({ ls3 with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hLs3_4,
            hSt1,
            show ({ lt1 with values := [] } : Wasm.Locals).get 12 = some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUt1.1,
            show ({ lt1 with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] } : Wasm.Locals).get 12 =
              some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUt1.1,
            hSt2,
            show ({ lt2 with values := [] } : Wasm.Locals).get 12 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUt2.1,
            show ({ lt2 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] } :
              Wasm.Locals).get 12 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUt2.1,
            scale8_u32 i (by omega), hSt3,
            show ({ lt3 with values := [] } : Wasm.Locals).get 13 = some (.i32 (UInt32.ofNat addr.value)) from by
              change lt3.get 13 = _; rw [hLt3_keep 13 (by decide)]; exact hP13,
            show ({ lt3 with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } :
              Wasm.Locals).get 12 = some (.i32 (UInt32.ofNat (naturalLimbBytes * i))) from hUt3.1,
            limbAddr_comm_add,
            show ({ lt3 with values := [.i32 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i))] } :
              Wasm.Locals).get 11 = some (.i32 ((naturalLimbAt (x ||| y) i) >>> (32 : UInt64)).toUInt32) from by
                change lt3.get 11 = _; rw [hLt3_keep 11 (by decide)]; exact hG11,
            ite_eq_right hStore4In]
          have hLt3_4 : lt3.get 4 = some (.i32 (UInt32.ofNat i)) := by rw [hLt3_keep 4 (by decide)]; exact hP4
          have hSuccU : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
            rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
          obtain ⟨lNext, hSNext⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lt3 with values := [.i32 (UInt32.ofNat (i + 1))] })
            (value := .i32 (UInt32.ofNat (i + 1))) (index := 4) (by dsimp only; omega)
          have hLNext := FirTalos.Correctness.locals_lengths_of_set? hSNext; dsimp only at hLNext
          have hUNext := FirTalos.Correctness.localUpdate_of_set? hSNext
          simp only [show ({ lt3 with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hLt3_4,
            hSuccU, hSNext, Wasm.wp_br_cons]
          have hTakeStep : (naturalLimbs (x ||| y)).take (i + 1) =
              (naturalLimbs (x ||| y)).take i ++ [naturalLimbAt (x ||| y) i] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hiLt]
            have hAtI : (naturalLimbs (x ||| y))[i]'hiLt = naturalLimbAt (x ||| y) i := by
              unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl
            simp [hAtI]
          have hStepMem :
              ((writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take i)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 0)
                (naturalLimbAt (x ||| y) i).toUInt32).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 4)
                ((naturalLimbAt (x ||| y) i) >>> (32 : UInt64)).toUInt32 =
              writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x ||| y)).take (i + 1)) := by
            rw [hTakeStep, writeLimbs32_append]
            have hTL : ((naturalLimbs (x ||| y)).take i).length = i := by simp; omega
            rw [Nat.zero_add, hTL]
            simp only [writeLimbs32, UInt32.add_zero]
          refine ⟨⟨rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, i + 1, by omega, hUNext.1, ?_⟩, ?_⟩
          · change lNext.get 0 = _; rw [hUNext.2 (by decide)]; change lt3.get 0 = _; rw [hLt3_keep 0 (by decide), hOp 0 (by decide)]; exact hS0
          · change lNext.get 1 = _; rw [hUNext.2 (by decide)]; change lt3.get 1 = _; rw [hLt3_keep 1 (by decide), hOp 1 (by decide)]; exact hS1
          · change lNext.get 2 = _; rw [hUNext.2 (by decide)]; change lt3.get 2 = _; rw [hLt3_keep 2 (by decide), hOp 2 (by decide)]; exact hS2
          · change lNext.get 3 = _; rw [hUNext.2 (by decide)]; change lt3.get 3 = _; rw [hLt3_keep 3 (by decide), hOp 3 (by decide)]; exact hS3
          · change lNext.get 5 = _; rw [hUNext.2 (by decide)]; change lt3.get 5 = _; rw [hLt3_keep 5 (by decide), hOp 5 (by decide)]; exact hS5
          · change lNext.get 13 = _; rw [hUNext.2 (by decide)]; change lt3.get 13 = _; rw [hLt3_keep 13 (by decide)]; exact hP13
          · rw [hStepMem]
          · simp only [μ, show ({ lNext with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat (i + 1))) from hUNext.1,
              show ({ s with values := [] } : Wasm.Locals).get 4 = some (.i32 (UInt32.ofNat i)) from hS4v,
              UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]
            omega
    · -- OOM branch (for both k = 1 via `makeNatural_oneLimb_oom_runs` and k ≥ 2 via `bigAllocate_oom_alloc_runs`)
      refine .oom hLarge (.inr ⟨hNone, hExceed⟩) hFull hViewOom ?_
      refine run_trap_of_wp_closed inst.base.closed hFound ?_
      refine hPrefix _ fun loc hPL hLL h0 h1 h2 h3 h5 => ?_
      by_cases hK1 : k = 1
      · have hLt64 : x ||| y < UInt64.size := (naturalLimbs_length_eq_one_iff (x ||| y)).mp hK1
        have hLimb0 : naturalLimbAt (x ||| y) 0 = UInt64.ofNat (x ||| y) := by
          apply UInt64.toNat_inj.mp
          rw [naturalLimbAt_toNat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hLt64,
            UInt64.toNat_ofNat_of_lt' hLt64]
        have hBytesEq : UInt32.ofNat (align8 (headerBytes + naturalLimbBytes * k)) =
            UInt32.ofNat (headerBytes + naturalLimbBytes) := by
          rw [hK1]; decide
        have hAllocOom' : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n inst.base.allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          rw [← hBytesEq]; exact hAllocOom
        have hMakeOom := makeNatural_oneLimb_oom_runs inst.base.closed inst.base.oneLimbCall inst.base.allocCall
          inst.base.makeNatAdapted inst.base.makeNatFound inst.base.oneLimbAdapted inst.base.oneLimbFound
          hLarge hLt64 hAllocOom' (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 5 = some (.i32 1) from by
            change loc.get 5 = _; rw [hK1] at h5; exact h5,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
        have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
        have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, List.append_assoc,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS4]
        refine wp_lorParts inst.base.core hMem hRepL hRepR (by decide) (by omega) (by omega)
          (by rw [hU4.2 (by decide)]; exact h0) (by rw [hU4.2 (by decide)]; exact h1)
          (by rw [hU4.2 (by decide)]; exact h2) (by rw [hU4.2 (by decide)]; exact h3) hU4.1
          fun lp _ _ _ hG10 hG11 => ?_
        rw [hLimb0] at hG10 hG11
        simp only [Wasm.wp_localGet_cons,
          show ({ lp with values := [] } : Wasm.Locals).get 10 =
            some (.i32 (UInt64.ofNat (x ||| y)).toUInt32) from hG10,
          show ({ lp with values := [.i32 (UInt64.ofNat (x ||| y)).toUInt32] } : Wasm.Locals).get 11 =
            some (.i32 ((UInt64.ofNat (x ||| y)) >>> (32 : UInt64)).toUInt32) from hG11]
        exact wp_call_trap hMakeOom rfl
      · have hNe1 : UInt32.ofNat k ≠ 1 := by
          intro hEq
          have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1
          exact hK1 h1
        have hBytesEq : UInt32.ofNat (align8 (headerBytes + naturalLimbBytes * k)) =
            UInt32.ofNat (headerBytes + naturalLimbBytes * k) := by
          congr 1; unfold align8 headerBytes naturalLimbBytes; omega
        have hAllocOom' : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n inst.base.allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * k))] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          rw [← hBytesEq]; exact hAllocOom
        have hBigOom := bigAllocate_oom_alloc_runs inst.base.closed inst.oomCall inst.base.allocCall
          inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocOom'
          (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat k)) from h5,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 4) (by dsimp only; omega)
        have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
        have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localSet_cons, hS4, Wasm.wp_localGet_cons,
          show ({ l4 with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat k)) from by
              change l4.get 5 = _; rw [hU4.2 (by decide)]; exact h5]
        exact wp_call_trap hBigOom rfl

/-! ### 3d. `Nat.land` allocating & OOM refinement -/

private def landLast (x y : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if (naturalLimbAt x i &&& naturalLimbAt y i) == 0 then landLast x y i else i + 1

private theorem landLast_le (x y : Nat) : ∀ i, landLast x y i ≤ i
  | 0 => Nat.le_refl 0
  | i + 1 => by
      unfold landLast
      split
      · exact Nat.le_trans (landLast_le x y i) (Nat.le_succ i)
      · exact Nat.le_refl _

private theorem landLast_zero_of_lt (x y : Nat) : ∀ i j,
    landLast x y i ≤ j → j < i → naturalLimbAt x j &&& naturalLimbAt y j = 0
  | 0, _, _, hLt => by omega
  | i + 1, j, hLe, hLt => by
      unfold landLast at hLe
      split at hLe
      · next hZ =>
        by_cases hj : j = i
        · subst hj; exact beq_iff_eq.mp hZ
        · exact landLast_zero_of_lt x y i j hLe (by omega)
      · omega

private theorem landLast_pos_limb_ne (x y : Nat) : ∀ i,
    0 < landLast x y i →
    naturalLimbAt x (landLast x y i - 1) &&& naturalLimbAt y (landLast x y i - 1) ≠ 0
  | 0, hPos => by unfold landLast at hPos; omega
  | i + 1, hPos => by
      unfold landLast at hPos ⊢
      split at hPos
      · next hZ =>
        simp only [hZ, ↓reduceIte]
        exact landLast_pos_limb_ne x y i hPos
      · next hNZ =>
        intro hEq
        rw [ite_eq_right hNZ, Nat.add_sub_cancel] at hEq
        exact hNZ (beq_iff_eq.mpr hEq)

private theorem nat_lt_pow64_of_limbs_zero (n k : Nat)
    (hZero : ∀ j ≥ k, naturalLimbAt n j = 0) : n < UInt64.size ^ k := by
  have hDivZero : n / 2 ^ (64 * k) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit]
    set idx := (64 * k + b) / 64
    set rem := (64 * k + b) % 64
    have hIdxGe : k ≤ idx := by omega
    have hRemLt : rem < 64 := Nat.mod_lt _ (by decide)
    have hSumEq : 64 * idx + rem = 64 * k + b := by omega
    have hLimbZ : (naturalLimbAt n idx).toNat = 0 := by rw [hZero idx hIdxGe]; rfl
    rw [naturalLimbAt_toNat] at hLimbZ
    have hBitZ := congrArg (fun v => v.testBit rem) hLimbZ
    have hU64 : UInt64.size = 2 ^ 64 := rfl
    rw [hU64, ← Nat.pow_mul, nat_div_pow2_mod_pow2_testBit, Nat.zero_testBit,
      decide_eq_true hRemLt, Bool.true_and, hSumEq, Nat.add_comm (64 * k) b] at hBitZ
    exact hBitZ
  have hU : UInt64.size ^ k = 2 ^ (64 * k) := by show (2 ^ 64) ^ k = _; rw [← Nat.pow_mul]
  rw [hU]
  exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).mp hDivZero

private theorem landLast_eq_length (x y : Nat) (hPos : 0 < x &&& y) :
    landLast x y (min (naturalLimbs x).length (naturalLimbs y).length) =
      (naturalLimbs (x &&& y)).length := by
  set c := min (naturalLimbs x).length (naturalLimbs y).length
  set k := landLast x y c
  have hZeroAbove : ∀ j ≥ k, naturalLimbAt (x &&& y) j = 0 := by
    intro j hj
    rw [naturalLimbAt_land]
    by_cases hjc : j < c
    · exact landLast_zero_of_lt x y c j hj hjc
    · have hOr : (naturalLimbs x).length ≤ j ∨ (naturalLimbs y).length ≤ j := by omega
      rcases hOr with hX | hY
      · have hZX : naturalLimbAt x j = 0 := by
          unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hX]; rfl
        rw [hZX]; exact UInt64.zero_and
      · have hZY : naturalLimbAt y j = 0 := by
          unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hY]; rfl
        rw [hZY]; exact UInt64.and_zero
  have hLt : x &&& y < UInt64.size ^ k := nat_lt_pow64_of_limbs_zero (x &&& y) k hZeroAbove
  have hK1 : 1 ≤ k := by
    by_contra h0
    have hK0 : k = 0 := by omega
    rw [hK0, Nat.pow_zero] at hLt; omega
  refine (naturalLimbs_length_eq_of_bounds hK1 hLt (fun hK2 => ?_)).symm
  have hNe := landLast_pos_limb_ne x y c (by omega)
  rw [← naturalLimbAt_land] at hNe
  by_contra hSmall
  have hDiv0 : (x &&& y) / UInt64.size ^ (k - 1) = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_not_le hSmall)
  have hZeroLimb : (naturalLimbAt (x &&& y) (k - 1)).toNat = 0 := by
    rw [naturalLimbAt_toNat, hDiv0, Nat.zero_mod]
  exact hNe (UInt64.toNat_inj.mp hZeroLimb)

private def landPartsProg (nlIdx nhIdx : Nat) : Wasm.Program := [
  .localGet 0, .localGet 5, .call nlIdx,
  .localGet 1, .localGet 5, .call nlIdx,
  .and, .localSet 7,
  .localGet 0, .localGet 5, .call nhIdx,
  .localGet 1, .localGet 5, .call nhIdx,
  .and, .localSet 8]

private def landFinishProg (nlIdx nhIdx mnIdx baIdx : Nat) : Wasm.Program := [
  .localGet 6, .const 0, .eq,
  .iff 0 0 [.const 1, .ret] [],
  .localGet 6, .const 1, .eq,
  .iff 0 0 ([.const 0, .localSet 5] ++ landPartsProg nlIdx nhIdx ++ [
    .localGet 7, .localGet 8, .call mnIdx] ++
    ResidentNat.retypeRawObjectResultProgram 10 11 12) [],
  .const 0, .localSet 5,
  .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 6,
  .call baIdx, .localSet 10,
  .loop 0 0 ([
    .localGet 5, .localGet 6, .eq,
    .iff 0 0 ([.localGet 10] ++ ResidentNat.retypeRawObjectResultProgram 10 11 12) []] ++
    landPartsProg nlIdx nhIdx ++
    scale8Prog 5 9 ++ [
    .localGet 10, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
    .localGet 7, .store32 0] ++
    scale8Prog 5 9 ++ [
    .localGet 10, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
    .localGet 8, .store32 4,
    .localGet 5, .const 1, .add, .localSet 5,
    .br 0])]

private def landFullProg (vnIdx ncIdx nlIdx nhIdx mnIdx baIdx : Nat) : Wasm.Program := [
  .localGet 0, .call vnIdx,
  .localGet 1, .call vnIdx,
  .localGet 0, .call ncIdx, .localSet 2,
  .localGet 1, .call ncIdx, .localSet 3,
  .localGet 2, .localGet 3, .ltU,
  .iff 0 0 [.localGet 2, .localSet 4] [.localGet 3, .localSet 4],
  .const 0, .localSet 5,
  .const 0, .localSet 6,
  .loop 0 0 ([
    .localGet 5, .localGet 4, .eq,
    .iff 0 0 (landFinishProg nlIdx nhIdx mnIdx baIdx) []] ++
    landPartsProg nlIdx nhIdx ++ [
    .localGet 7, .const 0, .eq,
    .localGet 8, .const 0, .eq,
    .and,
    .iff 0 0 [] [.localGet 5, .const 1, .add, .localSet 6],
    .localGet 5, .const 1, .add, .localSet 5,
    .br 0])]

set_option maxRecDepth 2048 in
private theorem landFunction_body_adapted {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : BitwiseCoreInstalled sm n g)
    {actual : FwFunction} {fn : Wasm.Function}
    (hSame : Same ResidentNatArithmetic.landFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok fn) :
    fn.numParams = 2 ∧ fn.results.length = 1 ∧ fn.locals = List.replicate 11 .i32 ∧
    fn.body = landFullProg inst.base.core.validateNaturalIdx inst.base.core.naturalCountIdx
      inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx
      inst.base.core.makeNaturalIdx inst.bigAllocIdx ++ FirTalos.functionTerminal sm actual := by
  have hDec := adapted_body_of_same_map_bw [
    (ResidentBigNumeric.validateNaturalName, inst.base.core.validateNaturalIdx),
    (ResidentBigNumeric.naturalCountName, inst.base.core.naturalCountIdx),
    (ResidentBigNumeric.naturalLowName, inst.base.core.naturalLowIdx),
    (ResidentBigNumeric.naturalHighName, inst.base.core.naturalHighIdx),
    (ResidentNumeric.makeNaturalName, inst.base.core.makeNaturalIdx),
    (ResidentBigNumeric.allocateName, inst.bigAllocIdx)] hSame hAdapt
    (by simp [inst.base.core.validateNaturalFound, inst.base.core.naturalCountFound,
      inst.base.core.naturalLowFound, inst.base.core.naturalHighFound,
      inst.base.core.makeNaturalFound, inst.bigAllocCall]) rfl
  refine ⟨by rw [Wasm.Function.numParams, hDec.1]; rfl,
    by rw [hDec.2.2.1]; rfl,
    by rw [hDec.2.1]; rfl,
    hDec.2.2.2⟩

private theorem wp_landParts {sm : FwModule} {n : Wasm.Module}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Store Unit} {wL wR : Word32} {x y i : Nat}
    {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hILtX : i < (naturalLimbs x).length) (hILtY : i < (naturalLimbs y).length)
    (hPL : loc.params.length = 2) (hLL : loc.locals.length = 11)
    (h0 : loc.get 0 = some (.i32 (UInt32.ofNat wL.value)))
    (h1 : loc.get 1 = some (.i32 (UInt32.ofNat wR.value)))
    (h5 : loc.get 5 = some (.i32 (UInt32.ofNat i)))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = 2 → loc'.locals.length = 11 →
      (∀ k, k ≠ 7 → k ≠ 8 → loc'.get k = loc.get k) →
      loc'.get 7 = some (.i32 (naturalLimbAt (x &&& y) i).toUInt32) →
      loc'.get 8 = some (.i32 ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (landPartsProg core.naturalLowIdx core.naturalHighIdx ++ rest) Q b
      { loc with values := [] } {} := by
  have hAtX : (naturalLimbs x)[i]? = some (naturalLimbAt x i) := by
    unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hILtX]; rfl
  have hAtY : (naturalLimbs y)[i]? = some (naturalLimbAt y i) := by
    unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hILtY]; rfl
  unfold landPartsProg
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    show ({ loc with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wL.value)) from h0,
    show ({ loc with values := [.i32 (UInt32.ofNat wL.value)] } : Wasm.Locals).get 5 =
      some (.i32 (UInt32.ofNat i)) from h5]
  apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRepL hAtX (tail := []))
  intro f1 _ ⟨hf1, hvs1⟩; rw [hf1, hvs1]
  simp only [Wasm.wp_localGet_cons,
    show ({ loc with values := [.i32 (naturalLimbAt x i).toUInt32] } : Wasm.Locals).get 1 =
      some (.i32 (UInt32.ofNat wR.value)) from h1,
    show ({ loc with values := [.i32 (UInt32.ofNat wR.value), .i32 (naturalLimbAt x i).toUInt32] } :
      Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from h5]
  apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRepR hAtY
    (tail := [.i32 (naturalLimbAt x i).toUInt32]))
  intro f2 _ ⟨hf2, hvs2⟩; rw [hf2, hvs2]
  simp only [Wasm.wp_and_cons]
  have hAndLo : (naturalLimbAt y i).toUInt32 &&& (naturalLimbAt x i).toUInt32 =
      (naturalLimbAt (x &&& y) i).toUInt32 := by
    rw [UInt32.and_comm, naturalLimbAt_land, (u64_and_halves _ _).1]
  rw [hAndLo]
  obtain ⟨l7, hS7⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := [.i32 (naturalLimbAt (x &&& y) i).toUInt32] })
    (value := .i32 (naturalLimbAt (x &&& y) i).toUInt32) (index := 7) (by dsimp only; omega)
  have hLen7 := FirTalos.Correctness.locals_lengths_of_set? hS7; dsimp only at hLen7
  have hUpd7 := FirTalos.Correctness.localUpdate_of_set? hS7
  have hL7_0 : ({ l7 with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wL.value)) := by
    change l7.get 0 = _; rw [hUpd7.2 (by decide)]; exact h0
  have hL7_5 : ({ l7 with values := [.i32 (UInt32.ofNat wL.value)] } : Wasm.Locals).get 5 =
      some (.i32 (UInt32.ofNat i)) := by
    change l7.get 5 = _; rw [hUpd7.2 (by decide)]; exact h5
  simp only [Wasm.wp_localSet_cons, hS7, Wasm.wp_localGet_cons, hL7_0, hL7_5]
  apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRepL hAtX (tail := []))
  intro f3 _ ⟨hf3, hvs3⟩; rw [hf3, hvs3]
  have hL7_1 : ({ l7 with values := [.i32 ((naturalLimbAt x i) >>> (32 : UInt64)).toUInt32] } :
      Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wR.value)) := by
    change l7.get 1 = _; rw [hUpd7.2 (by decide)]; exact h1
  have hL7_5' : ({ l7 with values := [.i32 (UInt32.ofNat wR.value),
      .i32 ((naturalLimbAt x i) >>> (32 : UInt64)).toUInt32] } : Wasm.Locals).get 5 =
      some (.i32 (UInt32.ofNat i)) := by
    change l7.get 5 = _; rw [hUpd7.2 (by decide)]; exact h5
  simp only [Wasm.wp_localGet_cons, hL7_1, hL7_5']
  apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRepR hAtY
    (tail := [.i32 ((naturalLimbAt x i) >>> (32 : UInt64)).toUInt32]))
  intro f4 _ ⟨hf4, hvs4⟩; rw [hf4, hvs4]
  simp only [Wasm.wp_and_cons]
  have hAndHi : ((naturalLimbAt y i) >>> (32 : UInt64)).toUInt32 &&&
      ((naturalLimbAt x i) >>> (32 : UInt64)).toUInt32 =
      ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32 := by
    rw [UInt32.and_comm, naturalLimbAt_land, (u64_and_halves _ _).2]
  rw [hAndHi]
  obtain ⟨l8, hS8⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l7 with values := [.i32 ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32] })
    (value := .i32 ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32) (index := 8) (by dsimp only; omega)
  have hLen8 := FirTalos.Correctness.locals_lengths_of_set? hS8; dsimp only at hLen8
  have hUpd8 := FirTalos.Correctness.localUpdate_of_set? hS8
  simp only [Wasm.wp_localSet_cons, hS8]
  refine hCont l8 (by omega) (by omega) ?_ ?_ hUpd8.1
  · intro k h7 h8
    rw [hUpd8.2 h8]; change l7.get k = _; rw [hUpd7.2 h7]; rfl
  · rw [hUpd8.2 (by decide)]; exact hUpd7.1

private theorem u64_eq_zero_iff_halves (u : UInt64) :
    u = 0 ↔ u.toUInt32 = 0 ∧ (u >>> (32 : UInt64)).toUInt32 = 0 := by
  constructor
  · rintro rfl; decide
  · rintro ⟨hLo, hHi⟩
    apply UInt64.toNat_inj.mp
    have hLoN := congrArg UInt32.toNat hLo
    have hHiN := congrArg UInt32.toNat hHi
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt32.reduceToNat,
      UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow] at hLoN hHiN
    have hLt := u.toNat_lt
    have hD : u.toNat / 2 ^ 32 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hD] at hHiN
    change u.toNat = 0; omega

/-- Complete allocating & OOM Wasm refinement for `ResidentNatArithmetic.landFunction` on
ALL canonical `NaturalRep` inputs! -/
theorem land_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g landIdx : Nat}
    {landActual : FwFunction} {landFn : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (inst : BitwiseCoreInstalled sm n g)
    (hSame : Same ResidentNatArithmetic.landFunction landActual)
    (hAdapt : FirTalos.function sm landActual = .ok landFn)
    (hFound : n.funcs[landIdx]? = some landFn)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {wL wR : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hBlkR : LiveNaturalBlock a.host.runtime.heap wR y) :
    NatOpOutcome n R view full g a b (x &&& y)
      (fun b' res =>
        Wasm.TerminatesWith {} n landIdx b ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat res.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n landIdx b ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") := by
  have hPagesPos : 0 < b.mem.pages := by
    have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
      Nat.le_trans alloc.startBase (alloc.startLe rel)
    obtain ⟨t', hRel', hMir'⟩ := (alloc.store rel).memory
    have hCur : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRel'.size_eq, ← hMir'.cursor]; exact hMir'.frontier.cursorInBounds
    unfold heapBase at hBase; unfold wasmPageBytes at hCur; omega
  by_cases hFits : x &&& y ≤ maxImmediatePayload
  · refine .immediate hFits ?_
    exact terminatesWith_land_immediate inst.base.core hSame hAdapt (by simp [inst.base.closed])
      (by simpa [inst.base.closed] using hFound) hMem hPagesPos hRepL hRepR hFits
  · have hLarge : maxImmediatePayload < x &&& y := Nat.lt_of_not_le hFits
    have hAndPos : 0 < x &&& y := by unfold maxImmediatePayload at hLarge; omega
    set cx := (naturalLimbs x).length
    set cy := (naturalLimbs y).length
    set c := min cx cy
    set k := (naturalLimbs (x &&& y)).length
    have hLastEq : landLast x y c = k := landLast_eq_length x y hAndPos
    have hKLeC : k ≤ c := by rw [← hLastEq]; exact landLast_le x y c
    have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
    have hCyLt : cy < 536870908 := naturalRep_limbCount_lt_max hMem hRepR
    have hCLt : c < 536870908 := by simp only [c]; omega
    have hKLt : k < 536870908 := by omega
    have hKPos : 0 < k := naturalLimbs_length_pos (x &&& y)
    have hKNe0 : UInt32.ofNat k ≠ 0 := by
      intro hEq
      have h1 := congrArg UInt32.toNat hEq
      rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega), UInt32.toNat_zero] at h1; omega
    obtain ⟨hNP, hNR, hLocTy, hBody⟩ := landFunction_body_adapted inst hSame hAdapt
    have hPrefix : ∀ (Q : Wasm.Assertion Unit),
        (∀ loc : Wasm.Locals,
          loc.params.length = 2 → loc.locals.length = 11 →
          loc.get 0 = some (.i32 (UInt32.ofNat wL.value)) →
          loc.get 1 = some (.i32 (UInt32.ofNat wR.value)) →
          loc.get 6 = some (.i32 (UInt32.ofNat k)) →
          Wasm.wp n ([
            .localGet 6, .const 1, .eq,
            .iff 0 0 ([.const 0, .localSet 5] ++
              landPartsProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++ [
              .localGet 7, .localGet 8, .call inst.base.core.makeNaturalIdx] ++
              ResidentNat.retypeRawObjectResultProgram 10 11 12) [],
            .const 0, .localSet 5,
            .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 6,
            .call inst.bigAllocIdx, .localSet 10,
            .loop 0 0 ([
              .localGet 5, .localGet 6, .eq,
              .iff 0 0 ([.localGet 10] ++ ResidentNat.retypeRawObjectResultProgram 10 11 12) []] ++
              landPartsProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++
              scale8Prog 5 9 ++ [
              .localGet 10, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
              .localGet 7, .store32 0] ++
              scale8Prog 5 9 ++ [
              .localGet 10, .const (UInt32.ofNat headerBytes), .add, .localGet 9, .add,
              .localGet 8, .store32 4,
              .localGet 5, .const 1, .add, .localSet 5,
              .br 0])]) (fun res => match res with
                | .Return st vs => Q (.Return st vs)
                | .Trap st msg => Q (.Trap st msg)
                | _ => False) b { loc with values := [] } {}) →
        Wasm.wp n landFn.body Q b
          (landFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
            Wasm.Value.i32 (UInt32.ofNat wL.value)] ++ tail).take landFn.numParams).reverse) {} := by
      intro Q hCont
      rw [hBody]
      set entry := landFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
        Wasm.Value.i32 (UInt32.ofNat wL.value)] ++ tail).take landFn.numParams).reverse
      have hEP : entry.params.length = 2 := by simp [entry, Wasm.Function.toLocals, hNP]
      have hEL : entry.locals.length = 11 := by simp [entry, Wasm.Function.toLocals, hLocTy]
      have hEV : entry = { entry with values := [] } := by simp [entry, Wasm.Function.toLocals]
      have hE0 : entry.get 0 = some (.i32 (UInt32.ofNat wL.value)) := by
        simp [entry, Wasm.Function.toLocals, hNP]
      have hE1 : entry.get 1 = some (.i32 (UInt32.ofNat wR.value)) := by
        simp [entry, Wasm.Function.toLocals, hNP]
      rw [hEV]
      unfold landFullProg
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 =
          some (.i32 (UInt32.ofNat wL.value)) from hE0]
      apply Wasm.wp_call_tw (inst.base.core.validateNatural hMem hRepL (tail := []))
      intro f1 _ ⟨hf1, hvs1⟩; rw [hf1, hvs1]
      simp only [Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wR.value)) from hE1]
      apply Wasm.wp_call_tw (inst.base.core.validateNatural hMem hRepR (tail := []))
      intro f2 _ ⟨hf2, hvs2⟩; rw [hf2, hvs2]
      simp only [Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wL.value)) from hE0]
      apply Wasm.wp_call_tw (inst.base.core.naturalCount hMem hRepL (tail := []))
      intro f3 _ ⟨hf3, hvs3⟩; rw [hf3, hvs3]
      change Wasm.wp n (.localSet 2 :: _) _ b { entry with values := [.i32 (UInt32.ofNat cx)] } {}
      obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { entry with values := [.i32 (UInt32.ofNat cx)] })
        (value := .i32 (UInt32.ofNat cx)) (index := 2) (by dsimp only; omega)
      have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
      have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
      simp only [Wasm.wp_localSet_cons, hS2, Wasm.wp_localGet_cons,
        show ({ l2 with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wR.value)) from by
          change l2.get 1 = _; rw [hU2.2 (by decide)]; exact hE1]
      apply Wasm.wp_call_tw (inst.base.core.naturalCount hMem hRepR (tail := []))
      intro f4 _ ⟨hf4, hvs4⟩; rw [hf4, hvs4]
      change Wasm.wp n (.localSet 3 :: _) _ b { l2 with values := [.i32 (UInt32.ofNat cy)] } {}
      obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l2 with values := [.i32 (UInt32.ofNat cy)] })
        (value := .i32 (UInt32.ofNat cy)) (index := 3) (by dsimp only; omega)
      have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
      have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
      have hL3_2 : ({ l3 with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt32.ofNat cx)) := by
        change l3.get 2 = _; rw [hU3.2 (by decide)]; exact hU2.1
      simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_localGet_cons, hL3_2,
        show ({ l3 with values := [.i32 (UInt32.ofNat cx)] } : Wasm.Locals).get 3 =
          some (.i32 (UInt32.ofNat cy)) from hU3.1, Wasm.wp_ltU_cons]
      have hAfterMin : ∀ l4 : Wasm.Locals,
          l4.params.length = 2 → l4.locals.length = 11 →
          l4.get 0 = some (.i32 (UInt32.ofNat wL.value)) →
          l4.get 1 = some (.i32 (UInt32.ofNat wR.value)) →
          l4.get 4 = some (.i32 (UInt32.ofNat c)) →
          Wasm.wp n (.const 0 :: .localSet 5 :: .const 0 :: .localSet 6 ::
            .loop 0 0 ([.localGet 5, .localGet 4, .eq,
              .iff 0 0 (landFinishProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx
                inst.base.core.makeNaturalIdx inst.bigAllocIdx) []] ++
              landPartsProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++ [
              .localGet 7, .const 0, .eq, .localGet 8, .const 0, .eq, .and,
              .iff 0 0 [] [.localGet 5, .const 1, .add, .localSet 6],
              .localGet 5, .const 1, .add, .localSet 5, .br 0]) ::
            FirTalos.functionTerminal sm landActual) Q b { l4 with values := [] } {} := by
        intro l4 hP4 hL4 h40 h41 h44
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l4 with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        obtain ⟨l6, hS6⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l5 with values := [.i32 0] }) (value := .i32 0) (index := 6) (by dsimp only; omega)
        have hL6 := FirTalos.Correctness.locals_lengths_of_set? hS6; dsimp only at hL6
        have hU6 := FirTalos.Correctness.localUpdate_of_set? hS6
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS5, hS6]
        let SInv : Wasm.AssertionF Unit := fun st s =>
          st = b ∧ s.values = [] ∧ s.params.length = 2 ∧ s.locals.length = 11 ∧
          s.get 0 = some (.i32 (UInt32.ofNat wL.value)) ∧
          s.get 1 = some (.i32 (UInt32.ofNat wR.value)) ∧
          s.get 4 = some (.i32 (UInt32.ofNat c)) ∧
          ∃ i : Nat, i ≤ c ∧ s.get 5 = some (.i32 (UInt32.ofNat i)) ∧
            s.get 6 = some (.i32 (UInt32.ofNat (landLast x y i)))
        let sμ : Store Unit → Wasm.Locals → Nat := fun _ s =>
          match s.get 5 with | some (.i32 idx) => c - idx.toNat | _ => 0
        have hSInv0 : SInv b { l6 with values := [] } := by
          refine ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega,
            by change l6.get 0 = _; rw [hU6.2 (by decide)]; change l5.get 0 = _; rw [hU5.2 (by decide)]; exact h40,
            by change l6.get 1 = _; rw [hU6.2 (by decide)]; change l5.get 1 = _; rw [hU5.2 (by decide)]; exact h41,
            by change l6.get 4 = _; rw [hU6.2 (by decide)]; change l5.get 4 = _; rw [hU5.2 (by decide)]; exact h44,
            0, Nat.zero_le c,
            by change l6.get 5 = _; rw [hU6.2 (by decide)]; exact hU5.1, hU6.1⟩
        refine Wasm.wp_loop_cons SInv sμ hSInv0 ?_
        rintro st s ⟨hSt, hVals, hPs, hLs, hS0, hS1, hS4, i, hiLe, hS5v, hS6v⟩
        rw [hSt]
        have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
        rw [hSVal]
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ s with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hS5v,
          show ({ s with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 4 =
            some (.i32 (UInt32.ofNat c)) from hS4, Wasm.wp_eq_cons]
        by_cases hDone : i = c
        · subst hDone
          rw [ite_eq_left rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          rw [hLastEq] at hS6v
          unfold landFinishProg
          simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
            Wasm.wp_localGet_cons,
            show ({ s with values := [] } : Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat k)) from hS6v,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hKNe0]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          refine wp_weaken (hCont s hPs hLs hS0 hS1 hS6v) ?_
          intro res hRes
          cases res with
          | Return _ _ => exact hRes
          | Trap _ _ => exact hRes
          | _ => exact False.elim hRes
        · have hiLt : i < c := Nat.lt_of_le_of_ne hiLe hDone
          have hNeC : UInt32.ofNat i ≠ UInt32.ofNat c := by
            intro hEq
            have h1 := congrArg UInt32.toNat hEq
            rw [UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change c < 4294967296; omega)] at h1
            exact hDone h1
          rw [ite_eq_right hNeC]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          refine wp_landParts inst.base.core hMem hRepL hRepR (by omega) (by omega) hPs hLs hS0 hS1 hS5v
            fun lp hPp hLp hOp hG7 hG8 => ?_
          have hP5 : lp.get 5 = some (.i32 (UInt32.ofNat i)) := by rw [hOp 5 (by decide) (by decide)]; exact hS5v
          have hP6 : lp.get 6 = some (.i32 (UInt32.ofNat (landLast x y i))) := by
            rw [hOp 6 (by decide) (by decide)]; exact hS6v
          have hStepNext : ∀ (Q' : Wasm.Assertion Unit) (lNext6 : Wasm.Locals),
              (∀ lI : Wasm.Locals, SInv b { lI with values := [] } → sμ b { lI with values := [] } < sμ b s →
                Q' (.Break 0 b { lI with values := [] })) →
              lNext6.params.length = 2 → lNext6.locals.length = 11 →
              lNext6.get 0 = some (.i32 (UInt32.ofNat wL.value)) →
              lNext6.get 1 = some (.i32 (UInt32.ofNat wR.value)) →
              lNext6.get 4 = some (.i32 (UInt32.ofNat c)) →
              lNext6.get 5 = some (.i32 (UInt32.ofNat i)) →
              lNext6.get 6 = some (.i32 (UInt32.ofNat (landLast x y (i + 1)))) →
              Wasm.wp n [.localGet 5, .const 1, .add, .localSet 5, .br 0] Q' b
                { lNext6 with values := [] } {} := by
            intro Q' lN hQ' hPN hLN hN0 hN1 hN4 hN5 hN6
            have hSuccU : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by rw [UInt32.ofNat_add]; rfl
            obtain ⟨lI, hSI⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { lN with values := [.i32 (UInt32.ofNat (i + 1))] })
              (value := .i32 (UInt32.ofNat (i + 1))) (index := 5) (by dsimp only; omega)
            have hLI := FirTalos.Correctness.locals_lengths_of_set? hSI; dsimp only at hLI
            have hUI := FirTalos.Correctness.localUpdate_of_set? hSI
            simp only [Wasm.wp_localGet_cons,
              show ({ lN with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hN5,
              Wasm.wp_const_cons, Wasm.wp_add_cons, UInt32.add_comm (1 : UInt32), hSuccU,
              Wasm.wp_localSet_cons, hSI, Wasm.wp_br_cons]
            refine hQ' lI ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega,
              by change lI.get 0 = _; rw [hUI.2 (by decide)]; exact hN0,
              by change lI.get 1 = _; rw [hUI.2 (by decide)]; exact hN1,
              by change lI.get 4 = _; rw [hUI.2 (by decide)]; exact hN4,
              i + 1, by omega, hUI.1,
              by change lI.get 6 = _; rw [hUI.2 (by decide)]; exact hN6⟩ ?_
            simp only [sμ,
              show ({ lI with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat (i + 1))) from hUI.1,
              hS5v,
              UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]
            omega
          simp only [Wasm.wp_localGet_cons,
            show ({ lp with values := [] } : Wasm.Locals).get 7 =
              some (.i32 (naturalLimbAt (x &&& y) i).toUInt32) from hG7,
            Wasm.wp_const_cons, Wasm.wp_eq_cons]
          by_cases hLimbZ : naturalLimbAt x i &&& naturalLimbAt y i = 0
          · have hAndZ : naturalLimbAt (x &&& y) i = 0 := by rw [naturalLimbAt_land]; exact hLimbZ
            have ⟨hLoZ, hHiZ⟩ := (u64_eq_zero_iff_halves _).mp hAndZ
            rw [ite_eq_left hLoZ]
            simp only [show ({ lp with values := [.i32 1] } : Wasm.Locals).get 8 =
                some (.i32 ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32) from hG8,
              ite_eq_left hHiZ, Wasm.wp_and_cons]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_left (by decide : ((1 : UInt32) &&& 1) ≠ 0), Wasm.wp_nil]
            simp only [List.take_zero, List.drop_zero, List.nil_append]
            refine hStepNext _ lp (fun _ h1 h2 => ⟨h1, h2⟩) hPp hLp
              (by rw [hOp 0 (by decide) (by decide)]; exact hS0)
              (by rw [hOp 1 (by decide) (by decide)]; exact hS1)
              (by rw [hOp 4 (by decide) (by decide)]; exact hS4) hP5 ?_
            unfold landLast; simp only [beq_iff_eq.mpr hLimbZ, ↓reduceIte]; exact hP6
          · have hAndNZ : naturalLimbAt (x &&& y) i ≠ 0 := by rw [naturalLimbAt_land]; exact hLimbZ
            have hNotBoth : ¬ ((naturalLimbAt (x &&& y) i).toUInt32 = 0 ∧
                ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32 = 0) :=
              fun h => hAndNZ ((u64_eq_zero_iff_halves _).mpr h)
            have hCondZ : ((if ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32 = 0 then (1 : UInt32) else 0) &&&
                (if (naturalLimbAt (x &&& y) i).toUInt32 = 0 then (1 : UInt32) else 0)) = 0 := by
              by_cases h1 : (naturalLimbAt (x &&& y) i).toUInt32 = 0
              · have h2 : ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32 ≠ 0 :=
                  fun h => hNotBoth ⟨h1, h⟩
                rw [ite_eq_left h1, ite_eq_right h2]; decide
              · rw [ite_eq_right h1]; split <;> decide
            simp only [show ({ lp with values := [.i32 (if (naturalLimbAt (x &&& y) i).toUInt32 = 0 then 1 else 0)] } :
                Wasm.Locals).get 8 =
                some (.i32 ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32) from hG8,
              Wasm.wp_and_cons, hCondZ]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
            have hSuccU : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by rw [UInt32.ofNat_add]; rfl
            obtain ⟨l6', hS6'⟩ := FirTalos.Correctness.locals_set?_exists
              (locals := { lp with values := [.i32 (UInt32.ofNat (i + 1))] })
              (value := .i32 (UInt32.ofNat (i + 1))) (index := 6) (by dsimp only; omega)
            have hL6' := FirTalos.Correctness.locals_lengths_of_set? hS6'; dsimp only at hL6'
            have hU6' := FirTalos.Correctness.localUpdate_of_set? hS6'
            simp only [List.take_zero, List.drop_zero, List.nil_append]
            rw [Wasm.wp_localGet_cons, show ({ lp with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hP5]
            dsimp only
            rw [Wasm.wp_const_cons]; dsimp only
            rw [Wasm.wp_add_cons]; dsimp only
            rw [UInt32.add_comm (1 : UInt32), hSuccU, Wasm.wp_localSet_cons]; dsimp only
            rw [hS6']; dsimp only
            rw [Wasm.wp_nil]; dsimp only
            refine hStepNext _ l6' (fun _ h1 h2 => ⟨h1, h2⟩) (by omega) (by omega)
              (by rw [hU6'.2 (by decide)]; change lp.get 0 = _; rw [hOp 0 (by decide) (by decide)]; exact hS0)
              (by rw [hU6'.2 (by decide)]; change lp.get 1 = _; rw [hOp 1 (by decide) (by decide)]; exact hS1)
              (by rw [hU6'.2 (by decide)]; change lp.get 4 = _; rw [hOp 4 (by decide) (by decide)]; exact hS4)
              (by rw [hU6'.2 (by decide)]; exact hP5) ?_
            unfold landLast
            simp only [show ((naturalLimbAt x i &&& naturalLimbAt y i) == 0) = false from
              beq_false_of_ne hLimbZ, Bool.false_eq_true, ↓reduceIte]
            exact hU6'.1
      have hU32 : UInt32.size = 4294967296 := rfl
      by_cases hLtC : cx < cy
      · have hLtU : UInt32.ofNat cx < UInt32.ofNat cy := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]; exact hLtC
        have hCIsX : c = cx := by omega
        rw [ite_eq_left hLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l3 with values := [.i32 (UInt32.ofNat cx)] })
          (value := .i32 (UInt32.ofNat cx)) (index := 4) (by dsimp only; omega)
        have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
        have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hL3_2,
          Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
        refine hAfterMin l4 (by omega) (by omega)
          (by rw [hU4.2 (by decide)]; change l3.get 0 = _; rw [hU3.2 (by decide)]; change l2.get 0 = _; rw [hU2.2 (by decide)]; exact hE0)
          (by rw [hU4.2 (by decide)]; change l3.get 1 = _; rw [hU3.2 (by decide)]; change l2.get 1 = _; rw [hU2.2 (by decide)]; exact hE1)
          (by rw [hCIsX]; exact hU4.1)
      · have hNotLtU : ¬ (UInt32.ofNat cx < UInt32.ofNat cy) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]; exact hLtC
        have hCIsY : c = cy := by omega
        rw [ite_eq_right hNotLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l3 with values := [.i32 (UInt32.ofNat cy)] })
          (value := .i32 (UInt32.ofNat cy)) (index := 4) (by dsimp only; omega)
        have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
        have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          show ({ l3 with values := [] } : Wasm.Locals).get 3 = some (.i32 (UInt32.ofNat cy)) from hU3.1,
          Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
        refine hAfterMin l4 (by omega) (by omega)
          (by rw [hU4.2 (by decide)]; change l3.get 0 = _; rw [hU3.2 (by decide)]; change l2.get 0 = _; rw [hU2.2 (by decide)]; exact hE0)
          (by rw [hU4.2 (by decide)]; change l3.get 1 = _; rw [hU3.2 (by decide)]; change l2.get 1 = _; rw [hU2.2 (by decide)]; exact hE1)
          (by rw [hCIsY]; exact hU4.1)
    -- Now dispatch allocation vs OOM identically to `lor_allocating_refines`!
    rcases natural_allocBlock_dispatch alloc rel inst.base.allocAdapted
        (by simp [inst.base.closed]) (by simpa [inst.base.closed] using inst.base.allocFound)
        inst.base.memory32 hLarge hKLt with
      ⟨s', rest', addr, b1, hAllocIn, hAddrFit, hAddrIn, hPagesLe, hCapB1, hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
      ⟨hNone, hExceed, hAllocOom, hFull, hViewOom⟩
    · refine .allocated hLarge s' rest' addr
        { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x &&& y) }
        hAllocIn hRel' ?_
      refine terminatesWith_of_wp_closed inst.base.closed hFound ?_
      refine hPrefix _ fun loc hPL hLL h0 h1 h6 => ?_
      by_cases hK1 : k = 1
      · have hLt64 : x &&& y < UInt64.size := (naturalLimbs_length_eq_one_iff (x &&& y)).mp hK1
        have hLimb0 : naturalLimbAt (x &&& y) 0 = UInt64.ofNat (x &&& y) := by
          apply UInt64.toNat_inj.mp
          rw [naturalLimbAt_toNat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hLt64,
            UInt64.toNat_ofNat_of_lt' hLt64]
        have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes := by
          rw [hK1]; decide
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hMakeRun := makeNatural_oneLimb_runs inst.base.closed inst.base.oneLimbCall inst.base.allocCall
          inst.base.makeNatAdapted inst.base.makeNatFound inst.base.oneLimbAdapted inst.base.oneLimbFound
          hLarge hLt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        simp only [Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 6 = some (.i32 1) from by
            change loc.get 6 = _; rw [hK1] at h6; exact h6,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, List.append_assoc,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS5]
        refine wp_landParts inst.base.core hMem hRepL hRepR
          (naturalLimbs_length_pos x) (naturalLimbs_length_pos y)
          (by omega) (by omega) (by rw [hU5.2 (by decide)]; exact h0)
          (by rw [hU5.2 (by decide)]; exact h1) hU5.1
          fun lp hPp hLp _ hG7 hG8 => ?_
        rw [hLimb0] at hG7 hG8
        simp only [Wasm.wp_localGet_cons,
          show ({ lp with values := [] } : Wasm.Locals).get 7 =
            some (.i32 (UInt64.ofNat (x &&& y)).toUInt32) from hG7,
          show ({ lp with values := [.i32 (UInt64.ofNat (x &&& y)).toUInt32] } : Wasm.Locals).get 8 =
            some (.i32 ((UInt64.ofNat (x &&& y)) >>> (32 : UInt64)).toUInt32) from hG8]
        apply Wasm.wp_call_tw hMakeRun
        rintro bF _ ⟨rfl, rfl⟩
        have hP1 : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x &&& y) } : Store Unit).mem.pages := by
          simp only [writeNaturalBytes_pages]; omega
        refine wp_retypeRawObject 10 11 12 hP1 (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by decide) (by decide) ?_
        simp [FunctionBodyPost, hNP, hNR]
      · have hNe1 : UInt32.ofNat k ≠ 1 := by
          intro hEq
          have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1
          exact hK1 h1
        have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes * k := by
          unfold align8 headerBytes naturalLimbBytes; omega
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hAddrFit32 : (UInt32.ofNat addr.value).toNat + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hAddrIn32 : (UInt32.ofNat addr.value).toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hBigRun := bigAllocate_nat_runs inst.base.closed inst.oomCall inst.base.allocCall
          inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocRun hAddrIn32 (tail := [])
        simp only [Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat k)) from h6,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localSet_cons, hS5, Wasm.wp_localGet_cons,
          show ({ l5 with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat k)) from by
              change l5.get 6 = _; rw [hU5.2 (by decide)]; exact h6]
        apply Wasm.wp_call_tw hBigRun
        rintro bHdr _ ⟨rfl, rfl⟩
        set hdrMem := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
          bigNaturalMarker (UInt32.ofNat k) (UInt32.ofNat (headerBytes + naturalLimbBytes * k))
        obtain ⟨l10, hS10⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l5 with values := [.i32 (UInt32.ofNat addr.value)] })
          (value := .i32 (UInt32.ofNat addr.value)) (index := 10) (by dsimp only; omega)
        have hL10 := FirTalos.Correctness.locals_lengths_of_set? hS10; dsimp only at hL10
        have hU10 := FirTalos.Correctness.localUpdate_of_set? hS10
        simp only [Wasm.wp_localSet_cons, hS10]
        let Inv : Wasm.AssertionF Unit := fun st s =>
          s.values = [] ∧ s.params.length = 2 ∧ s.locals.length = 11 ∧
          s.get 0 = some (.i32 (UInt32.ofNat wL.value)) ∧
          s.get 1 = some (.i32 (UInt32.ofNat wR.value)) ∧
          s.get 6 = some (.i32 (UInt32.ofNat k)) ∧
          s.get 10 = some (.i32 (UInt32.ofNat addr.value)) ∧
          ∃ i : Nat, i ≤ k ∧ s.get 5 = some (.i32 (UInt32.ofNat i)) ∧
            st = { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i) }
        let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
          match s.get 5 with | some (.i32 idx) => k - idx.toNat | _ => 0
        have hInv0 : Inv { b1 with mem := hdrMem } { l10 with values := [] } := by
          refine ⟨rfl, by dsimp only; omega, by dsimp only; omega,
            by change l10.get 0 = _; rw [hU10.2 (by decide)]; change l5.get 0 = _; rw [hU5.2 (by decide)]; exact h0,
            by change l10.get 1 = _; rw [hU10.2 (by decide)]; change l5.get 1 = _; rw [hU5.2 (by decide)]; exact h1,
            by change l10.get 6 = _; rw [hU10.2 (by decide)]; change l5.get 6 = _; rw [hU5.2 (by decide)]; exact h6,
            hU10.1, 0, Nat.zero_le k,
            by change l10.get 5 = _; rw [hU10.2 (by decide)]; exact hU5.1, rfl⟩
        refine Wasm.wp_loop_cons Inv μ hInv0 ?_
        rintro cur s ⟨hVals, hPs, hLs, hS0, hS1, hS6, hS10v, i, hiLe, hS5v, rfl⟩
        have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
        rw [hSVal]
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ s with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hS5v,
          show ({ s with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 6 =
            some (.i32 (UInt32.ofNat k)) from hS6, Wasm.wp_eq_cons]
        by_cases hDone : i = k
        · subst hDone
          rw [ite_eq_left rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons,
            show ({ s with values := [] } : Wasm.Locals).get 10 = some (.i32 (UInt32.ofNat addr.value)) from hS10v]
          have hTakeAll : (naturalLimbs (x &&& y)).take k = naturalLimbs (x &&& y) := List.take_length
          have hMemEq : writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take k) =
              writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x &&& y) := by
            rw [hTakeAll]
            have hEq := writeLimbs32_writeHeader32_eq_writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x &&& y)
              (by rw [hBytesEq]; exact hAddrFit32)
            simpa only [hdrMem, k, hBytesEq] using hEq
          rw [hMemEq]
          have hP1 : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x &&& y) } : Store Unit).mem.pages := by
            simp only [writeNaturalBytes_pages]; omega
          refine wp_retypeRawObject 10 11 12 hP1 (by omega) (by omega) (by omega) (by decide) (by decide) ?_
          simp [FunctionBodyPost, hNP, hNR]
        · have hiLt : i < k := Nat.lt_of_le_of_ne hiLe hDone
          have hNeK : UInt32.ofNat i ≠ UInt32.ofNat k := by
            intro hEq
            have h1 := congrArg UInt32.toNat hEq
            rw [UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1
            exact hDone h1
          rw [ite_eq_right hNeK]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          have hCurPages : (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i)).pages =
              b1.mem.pages := by
            rw [writeLimbs32_pages]; rfl
          have hCurOut : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * k) ≤ z →
              (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i)).bytes z =
                b1.mem.bytes z := by
            intro z hz
            have hTakeLen : ((naturalLimbs (x &&& y)).take i).length = i := by simp; omega
            have hAddrFitNat : addr.value + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
              rw [← UInt32.toNat_ofNat_of_lt' addr.isLt]; exact hAddrFit32
            rw [writeLimbs32_outside _ _ 0 _ z
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, Nat.zero_add, hTakeLen]
                  have hU : UInt32.size = 4294967296 := rfl
                  unfold headerBytes naturalLimbBytes at hAddrFitNat ⊢; rw [hU] at hAddrFitNat ⊢; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, Nat.zero_add, hTakeLen]
                  unfold headerBytes naturalLimbBytes at hz ⊢; omega)]
            exact writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ z
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  have hU : UInt32.size = 4294967296 := rfl
                  unfold headerBytes naturalLimbBytes at hAddrFitNat; unfold headerBytes
                  rw [hU] at hAddrFitNat ⊢; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  unfold headerBytes naturalLimbBytes at hz; unfold headerBytes; omega)
          have hAddrLoc' : a.host.runtime.heap.heapCursor ≤ addr.value ∨
              ∃ r ∈ a.host.runtime.heap.released,
                r.address.value = addr.value ∧ r.bytes = headerBytes + naturalLimbBytes * k :=
            hAddrLoc.elim .inl fun ⟨r, hr, hA, hB⟩ => .inr ⟨r, hr, congrArg Word32.value hA, hB.trans hBytesEq⟩
          have hLiveFrameL := liveNaturalBlock_frame_after_alloc
            (cur := { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i) })
            (bytes := headerBytes + naturalLimbBytes * k)
            hMem hRepL hBlkL hPagesLe (by simp [hCurPages]) (by simp [hCurPages]; exact hCapB1)
            (fun z hLo hHi hNR => (hLiveUnch z).elim (fun hIn => absurd hIn (by
              rw [hBytesEq]
              rcases hAddrLoc' with hBump | ⟨r, hr, hEqA, hEqB⟩
              · omega
              · rcases hNR r hr with h1 | h2 <;> omega)) (fun hAll => hAll z hLo hHi hNR))
            hAddrLoc' hCurOut
          have hLiveFrameR := liveNaturalBlock_frame_after_alloc
            (cur := { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i) })
            (bytes := headerBytes + naturalLimbBytes * k)
            hMem hRepR hBlkR hPagesLe (by simp [hCurPages]) (by simp [hCurPages]; exact hCapB1)
            (fun z hLo hHi hNR => (hLiveUnch z).elim (fun hIn => absurd hIn (by
              rw [hBytesEq]
              rcases hAddrLoc' with hBump | ⟨r, hr, hEqA, hEqB⟩
              · omega
              · rcases hNR r hr with h1 | h2 <;> omega)) (fun hAll => hAll z hLo hHi hNR))
            hAddrLoc' hCurOut
          rw [List.append_assoc, List.append_assoc, List.append_assoc]
          refine wp_landParts inst.base.core hLiveFrameL.1 hLiveFrameL.2 hLiveFrameR.2
            (by change i < cx; have : c ≤ cx := Nat.min_le_left _ _; omega)
            (by change i < cy; have : c ≤ cy := Nat.min_le_right _ _; omega) hPs hLs hS0 hS1 hS5v
            fun lp hPp hLp hOp hG7 hG8 => ?_
          have hP5 : lp.get 5 = some (.i32 (UInt32.ofNat i)) := by rw [hOp 5 (by decide) (by decide)]; exact hS5v
          have hP10 : lp.get 10 = some (.i32 (UInt32.ofNat addr.value)) := by
            rw [hOp 10 (by decide) (by decide)]; exact hS10v
          obtain ⟨ls1, hSs1⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lp with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] })
            (value := .i32 (UInt32.ofNat i + UInt32.ofNat i)) (index := 9) (by dsimp only; omega)
          have hLs1 := FirTalos.Correctness.locals_lengths_of_set? hSs1; dsimp only at hLs1
          have hUs1 := FirTalos.Correctness.localUpdate_of_set? hSs1
          obtain ⟨ls2, hSs2⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls1 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] })
            (value := .i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i)))
            (index := 9) (by dsimp only; omega)
          have hLs2 := FirTalos.Correctness.locals_lengths_of_set? hSs2; dsimp only at hLs2
          have hUs2 := FirTalos.Correctness.localUpdate_of_set? hSs2
          obtain ⟨ls3, hSs3⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls2 with values := [.i32 (UInt32.ofNat (naturalLimbBytes * i))] })
            (value := .i32 (UInt32.ofNat (naturalLimbBytes * i))) (index := 9) (by dsimp only; omega)
          have hLs3 := FirTalos.Correctness.locals_lengths_of_set? hSs3; dsimp only at hLs3
          have hUs3 := FirTalos.Correctness.localUpdate_of_set? hSs3
          have hFit1 : addr.value + 32 + 8 * k < 4294967296 := by
            have hU : UInt32.size = 4294967296 := rfl
            unfold headerBytes naturalLimbBytes at hAddrFit; rw [hU] at hAddrFit; omega
          have hIn1 : addr.value + 32 + 8 * k ≤ b1.mem.pages * 65536 := by
            unfold wasmPageBytes headerBytes naturalLimbBytes at hAddrIn; omega
          have hBaseNat : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i)).toNat =
              addr.value + headerBytes + naturalLimbBytes * i := by
            have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
            have hU : UInt32.size = 4294967296 := rfl
            rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' addr.isLt,
              UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
              UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega), hB, hL]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hStore0In : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * i)).toNat + (0 : UInt32).toNat + 4 >
              (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i)).pages * 65536) := by
            rw [hCurPages, hBaseNat]; change ¬ (addr.value + 32 + 8 * i + 0 + 4 > _); omega
          have hStore4In : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * i)).toNat + (4 : UInt32).toNat + 4 >
              ((writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 0)
                (naturalLimbAt (x &&& y) i).toUInt32).pages * 65536) := by
            have hW32P : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
            rw [hW32P, hCurPages, hBaseNat]
            have hLe : addr.value + headerBytes + naturalLimbBytes * i + (4 : UInt32).toNat + 4 ≤
                addr.value + 32 + 8 * k := by
              unfold headerBytes naturalLimbBytes; change addr.value + 32 + 8 * i + 4 + 4 ≤ _; clear * - hiLt; omega
            exact Nat.not_lt.mpr (Nat.le_trans hLe hIn1)
          have hLs3_keep : ∀ m, m ≠ 9 → ls3.get m = lp.get m := fun m hm => by
            rw [hUs3.2 hm]; change ls2.get m = _; rw [hUs2.2 hm]; change ls1.get m = _; rw [hUs1.2 hm]; rfl
          unfold scale8Prog
          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
            show ({ lp with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hP5,
            show ({ lp with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hP5,
            Wasm.wp_add_cons, Wasm.wp_localSet_cons, hSs1,
            show ({ ls1 with values := [] } : Wasm.Locals).get 9 = some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUs1.1,
            show ({ ls1 with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] } : Wasm.Locals).get 9 =
              some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUs1.1,
            hSs2,
            show ({ ls2 with values := [] } : Wasm.Locals).get 9 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUs2.1,
            show ({ ls2 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] } :
              Wasm.Locals).get 9 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUs2.1,
            scale8_u32 i (by omega), hSs3,
            show ({ ls3 with values := [] } : Wasm.Locals).get 10 = some (.i32 (UInt32.ofNat addr.value)) from by
              change ls3.get 10 = _; rw [hLs3_keep 10 (by decide)]; exact hP10,
            Wasm.wp_const_cons,
            show ({ ls3 with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } :
              Wasm.Locals).get 9 = some (.i32 (UInt32.ofNat (naturalLimbBytes * i))) from hUs3.1,
            limbAddr_comm_add,
            show ({ ls3 with values := [.i32 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i))] } :
              Wasm.Locals).get 7 = some (.i32 (naturalLimbAt (x &&& y) i).toUInt32) from by
                change ls3.get 7 = _; rw [hLs3_keep 7 (by decide)]; exact hG7,
            Wasm.wp_store32_cons, ite_eq_right hStore0In]
          obtain ⟨lt1, hSt1⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls3 with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] })
            (value := .i32 (UInt32.ofNat i + UInt32.ofNat i)) (index := 9) (by dsimp only; omega)
          have hLt1 := FirTalos.Correctness.locals_lengths_of_set? hSt1; dsimp only at hLt1
          have hUt1 := FirTalos.Correctness.localUpdate_of_set? hSt1
          obtain ⟨lt2, hSt2⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lt1 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] })
            (value := .i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i)))
            (index := 9) (by dsimp only; omega)
          have hLt2 := FirTalos.Correctness.locals_lengths_of_set? hSt2; dsimp only at hLt2
          have hUt2 := FirTalos.Correctness.localUpdate_of_set? hSt2
          obtain ⟨lt3, hSt3⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lt2 with values := [.i32 (UInt32.ofNat (naturalLimbBytes * i))] })
            (value := .i32 (UInt32.ofNat (naturalLimbBytes * i))) (index := 9) (by dsimp only; omega)
          have hLt3 := FirTalos.Correctness.locals_lengths_of_set? hSt3; dsimp only at hLt3
          have hUt3 := FirTalos.Correctness.localUpdate_of_set? hSt3
          have hLt3_keep : ∀ m, m ≠ 9 → lt3.get m = lp.get m := fun m hm => by
            rw [hUt3.2 hm]; change lt2.get m = _; rw [hUt2.2 hm]; change lt1.get m = _
            rw [hUt1.2 hm]; change ls3.get m = _; exact hLs3_keep m hm
          have hLs3_5 : ls3.get 5 = some (.i32 (UInt32.ofNat i)) := by rw [hLs3_keep 5 (by decide)]; exact hP5
          simp only [show ({ ls3 with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hLs3_5,
            show ({ ls3 with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hLs3_5,
            hSt1,
            show ({ lt1 with values := [] } : Wasm.Locals).get 9 = some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUt1.1,
            show ({ lt1 with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] } : Wasm.Locals).get 9 =
              some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUt1.1,
            hSt2,
            show ({ lt2 with values := [] } : Wasm.Locals).get 9 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUt2.1,
            show ({ lt2 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] } :
              Wasm.Locals).get 9 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUt2.1,
            scale8_u32 i (by omega), hSt3,
            show ({ lt3 with values := [] } : Wasm.Locals).get 10 = some (.i32 (UInt32.ofNat addr.value)) from by
              change lt3.get 10 = _; rw [hLt3_keep 10 (by decide)]; exact hP10,
            show ({ lt3 with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } :
              Wasm.Locals).get 9 = some (.i32 (UInt32.ofNat (naturalLimbBytes * i))) from hUt3.1,
            limbAddr_comm_add,
            show ({ lt3 with values := [.i32 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i))] } :
              Wasm.Locals).get 8 = some (.i32 ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32) from by
                change lt3.get 8 = _; rw [hLt3_keep 8 (by decide)]; exact hG8,
            ite_eq_right hStore4In]
          have hLt3_5 : lt3.get 5 = some (.i32 (UInt32.ofNat i)) := by rw [hLt3_keep 5 (by decide)]; exact hP5
          have hSuccU : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
            rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
          obtain ⟨lNext, hSNext⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lt3 with values := [.i32 (UInt32.ofNat (i + 1))] })
            (value := .i32 (UInt32.ofNat (i + 1))) (index := 5) (by dsimp only; omega)
          have hLNext := FirTalos.Correctness.locals_lengths_of_set? hSNext; dsimp only at hLNext
          have hUNext := FirTalos.Correctness.localUpdate_of_set? hSNext
          simp only [show ({ lt3 with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hLt3_5,
            hSuccU, hSNext, Wasm.wp_br_cons]
          have hTakeStep : (naturalLimbs (x &&& y)).take (i + 1) =
              (naturalLimbs (x &&& y)).take i ++ [naturalLimbAt (x &&& y) i] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hiLt]
            have hAtI : (naturalLimbs (x &&& y))[i]'hiLt = naturalLimbAt (x &&& y) i := by
              unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl
            simp [hAtI]
          have hStepMem :
              ((writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take i)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 0)
                (naturalLimbAt (x &&& y) i).toUInt32).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 4)
                ((naturalLimbAt (x &&& y) i) >>> (32 : UInt64)).toUInt32 =
              writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x &&& y)).take (i + 1)) := by
            rw [hTakeStep, writeLimbs32_append]
            have hTL : ((naturalLimbs (x &&& y)).take i).length = i := by simp; omega
            rw [Nat.zero_add, hTL]; simp only [writeLimbs32, UInt32.add_zero]
          refine ⟨⟨rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, i + 1, by omega, hUNext.1, ?_⟩, ?_⟩
          · change lNext.get 0 = _; rw [hUNext.2 (by decide)]; change lt3.get 0 = _; rw [hLt3_keep 0 (by decide), hOp 0 (by decide) (by decide)]; exact hS0
          · change lNext.get 1 = _; rw [hUNext.2 (by decide)]; change lt3.get 1 = _; rw [hLt3_keep 1 (by decide), hOp 1 (by decide) (by decide)]; exact hS1
          · change lNext.get 6 = _; rw [hUNext.2 (by decide)]; change lt3.get 6 = _; rw [hLt3_keep 6 (by decide), hOp 6 (by decide) (by decide)]; exact hS6
          · change lNext.get 10 = _; rw [hUNext.2 (by decide)]; change lt3.get 10 = _; rw [hLt3_keep 10 (by decide)]; exact hP10
          · rw [hStepMem]
          · simp only [μ, show ({ lNext with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat (i + 1))) from hUNext.1,
              show ({ s with values := [] } : Wasm.Locals).get 5 = some (.i32 (UInt32.ofNat i)) from hS5v,
              UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]
            omega
    · refine .oom hLarge (.inr ⟨hNone, hExceed⟩) hFull hViewOom ?_
      refine run_trap_of_wp_closed inst.base.closed hFound ?_
      refine hPrefix _ fun loc hPL hLL h0 h1 h6 => ?_
      by_cases hK1 : k = 1
      · have hLt64 : x &&& y < UInt64.size := (naturalLimbs_length_eq_one_iff (x &&& y)).mp hK1
        have hLimb0 : naturalLimbAt (x &&& y) 0 = UInt64.ofNat (x &&& y) := by
          apply UInt64.toNat_inj.mp
          rw [naturalLimbAt_toNat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hLt64,
            UInt64.toNat_ofNat_of_lt' hLt64]
        have hBytesEq : UInt32.ofNat (align8 (headerBytes + naturalLimbBytes * k)) =
            UInt32.ofNat (headerBytes + naturalLimbBytes) := by
          rw [hK1]; decide
        have hAllocOom' : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n inst.base.allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          rw [← hBytesEq]; exact hAllocOom
        have hMakeOom := makeNatural_oneLimb_oom_runs inst.base.closed inst.base.oneLimbCall inst.base.allocCall
          inst.base.makeNatAdapted inst.base.makeNatFound inst.base.oneLimbAdapted inst.base.oneLimbFound
          hLarge hLt64 hAllocOom' (tail := [])
        simp only [Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 6 = some (.i32 1) from by
            change loc.get 6 = _; rw [hK1] at h6; exact h6,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, List.append_assoc,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS5]
        refine wp_landParts inst.base.core hMem hRepL hRepR
          (naturalLimbs_length_pos x) (naturalLimbs_length_pos y)
          (by omega) (by omega) (by rw [hU5.2 (by decide)]; exact h0)
          (by rw [hU5.2 (by decide)]; exact h1) hU5.1
          fun lp _ _ _ hG7 hG8 => ?_
        rw [hLimb0] at hG7 hG8
        simp only [Wasm.wp_localGet_cons,
          show ({ lp with values := [] } : Wasm.Locals).get 7 =
            some (.i32 (UInt64.ofNat (x &&& y)).toUInt32) from hG7,
          show ({ lp with values := [.i32 (UInt64.ofNat (x &&& y)).toUInt32] } : Wasm.Locals).get 8 =
            some (.i32 ((UInt64.ofNat (x &&& y)) >>> (32 : UInt64)).toUInt32) from hG8]
        exact wp_call_trap hMakeOom rfl
      · have hNe1 : UInt32.ofNat k ≠ 1 := by
          intro hEq
          have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1
          exact hK1 h1
        have hBytesEq : UInt32.ofNat (align8 (headerBytes + naturalLimbBytes * k)) =
            UInt32.ofNat (headerBytes + naturalLimbBytes * k) := by
          congr 1; unfold align8 headerBytes naturalLimbBytes; omega
        have hAllocOom' : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n inst.base.allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * k))] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          rw [← hBytesEq]; exact hAllocOom
        have hBigOom := bigAllocate_oom_alloc_runs inst.base.closed inst.oomCall inst.base.allocCall
          inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocOom'
          (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
        simp only [Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat k)) from h6,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        obtain ⟨l5, hS5⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 5) (by dsimp only; omega)
        have hL5 := FirTalos.Correctness.locals_lengths_of_set? hS5; dsimp only at hL5
        have hU5 := FirTalos.Correctness.localUpdate_of_set? hS5
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localSet_cons, hS5, Wasm.wp_localGet_cons,
          show ({ l5 with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 6 = some (.i32 (UInt32.ofNat k)) from by
              change l5.get 6 = _; rw [hU5.2 (by decide)]; exact h6]
        exact wp_call_trap hBigOom rfl

/-! ### 3e. `Nat.shiftRight` allocating & OOM refinement -/

private theorem u64_of_halves (u : UInt64) :
    (UInt64.ofNat ((u >>> (32 : UInt64)).toUInt32).toNat <<< (32 % 64 : UInt64)) |||
      UInt64.ofNat u.toUInt32.toNat = u := by
  apply UInt64.toNat_inj.mp
  have h32 : (32 % 64 : UInt64).toNat % 64 = 32 := rfl
  have hLoLt : u.toUInt32.toNat < UInt64.size := Nat.lt_trans u.toUInt32.toNat_lt (by decide)
  have hHiLt : ((u >>> (32 : UInt64)).toUInt32).toNat < UInt64.size :=
    Nat.lt_trans ((u >>> (32 : UInt64)).toUInt32).toNat_lt (by decide)
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, h32, UInt64.toNat_ofNat_of_lt' hHiLt,
    UInt64.toNat_ofNat_of_lt' hLoLt]
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod,
    Nat.shiftRight_eq_div_pow]
  have hLt := u.toNat_lt
  have hHiD : u.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hHiD]
  have hShl : ((u.toNat / 2 ^ 32) <<< 32) % 2 ^ 64 = u.toNat / 2 ^ 32 * 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [hShl]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 32
  · simp [hi, show ¬ (32 ≤ i) by omega]
  · have hGe : 32 ≤ i := Nat.le_of_not_lt hi
    simp [hi, hGe]

private def shiftedLimb (x whole bit j : Nat) : UInt64 :=
  if bit = 0 then naturalLimbAt x (j + whole)
  else (naturalLimbAt x (j + whole) >>> UInt64.ofNat bit) |||
       (naturalLimbAt x (j + whole + 1) <<< UInt64.ofNat (64 - bit))

private theorem naturalLimbAt_shiftRight (x y j : Nat) :
    naturalLimbAt (x >>> y) j = shiftedLimb x (y / 64) (y % 64) j := by
  have hBitLt : y % 64 < 64 := Nat.mod_lt y (by decide)
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  apply UInt64.toNat_inj.mp
  unfold shiftedLimb
  by_cases hB0 : y % 64 = 0
  · rw [ite_eq_left hB0, naturalLimbAt_toNat, naturalLimbAt_toNat]
    apply Nat.eq_of_testBit_eq; intro i
    rw [hU64, ← Nat.pow_mul, ← Nat.pow_mul, nat_div_pow2_mod_pow2_testBit,
      nat_div_pow2_mod_pow2_testBit, Nat.testBit_shiftRight]
    have hEq : y + (64 * j + i) = 64 * (j + y / 64) + i := by omega
    rw [hEq]
  · rw [ite_eq_right hB0, UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      naturalLimbAt_toNat, naturalLimbAt_toNat, naturalLimbAt_toNat]
    have hBMod : (UInt64.ofNat (y % 64)).toNat % 64 = y % 64 := by
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hBitLt (by decide)), Nat.mod_eq_of_lt hBitLt]
    have hSubLt : 64 - y % 64 < 64 := by omega
    have hSMod : (UInt64.ofNat (64 - y % 64)).toNat % 64 = 64 - y % 64 := by
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hSubLt (by decide)), Nat.mod_eq_of_lt hSubLt]
    rw [hBMod, hSMod]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      hU64, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      nat_div_pow2_mod_pow2_testBit, nat_div_pow2_mod_pow2_testBit, nat_div_pow2_mod_pow2_testBit,
      Nat.testBit_shiftRight]
    by_cases hi : i < 64
    · simp only [decide_eq_true hi, Bool.true_and]
      by_cases hLo : i + y % 64 < 64
      · have hNotGe : ¬ (64 - y % 64 ≤ i) := by omega
        have hSum : y + (64 * j + i) = 64 * (j + y / 64) + (y % 64 + i) := by omega
        simp [hNotGe, show y % 64 + i < 64 by omega, hSum]
      · have hGe : 64 - y % 64 ≤ i := by omega
        have hNotLt : ¬ (y % 64 + i < 64) := by omega
        have hSubI : i - (64 - y % 64) < 64 := by omega
        have hSum : y + (64 * j + i) = 64 * (j + y / 64 + 1) + (i - (64 - y % 64)) := by omega
        simp [hGe, hNotLt, hSubI, hSum]
    · simp [show ¬ (i < 64) by omega, show ¬ (y % 64 + i < 64) by omega]

private theorem shiftRight_count_and_length (x y : Nat) (hPos : 0 < x >>> y) :
    y < 64 * (naturalLimbs x).length ∧
    (naturalLimbs (x >>> y)).length =
      if naturalLimbAt (x >>> y) ((naturalLimbs x).length - y / 64 - 1) = 0 then
        (naturalLimbs x).length - y / 64 - 1
      else (naturalLimbs x).length - y / 64 := by
  set cx := (naturalLimbs x).length
  have hLtX : x < 2 ^ (64 * cx) := by
    have h1 : x < UInt64.size ^ cx := naturalLimbs_lt_pow x
    have hU : UInt64.size ^ cx = 2 ^ (64 * cx) := by show (2 ^ 64) ^ cx = _; rw [← Nat.pow_mul]
    rw [← hU]; exact h1
  have hYGeX : 2 ^ y ≤ x := by
    by_contra hLt
    have h0 : x >>> y = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_not_le hLt)
    omega
  have hYLt : y < 64 * cx := by
    by_contra hGe
    have hPow : 2 ^ (64 * cx) ≤ 2 ^ y := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hGe)
    omega
  refine ⟨hYLt, ?_⟩
  set w := y / 64
  have hWLt : w < cx := by omega
  have hZeroAbove : ∀ j ≥ cx - w, naturalLimbAt (x >>> y) j = 0 := by
    intro j hj
    rw [naturalLimbAt_shiftRight]
    unfold shiftedLimb
    have hZ1 : naturalLimbAt x (j + w) = 0 := by
      unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hZ2 : naturalLimbAt x (j + w + 1) = 0 := by
      unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    by_cases hB : y % 64 = 0
    · rw [ite_eq_left hB]; exact hZ1
    · rw [ite_eq_right hB, hZ1, hZ2]; apply UInt64.toNat_inj.mp; simp
  by_cases hTop0 : naturalLimbAt (x >>> y) (cx - w - 1) = 0
  · rw [ite_eq_left hTop0]
    have hZeroAbove' : ∀ j ≥ cx - w - 1, naturalLimbAt (x >>> y) j = 0 := by
      intro j hj
      by_cases hEq : j = cx - w - 1
      · rw [hEq]; exact hTop0
      · exact hZeroAbove j (by omega)
    have hLt := nat_lt_pow64_of_limbs_zero (x >>> y) (cx - w - 1) hZeroAbove'
    have hGe1 : 1 ≤ cx - w - 1 := by
      by_contra h0
      have hEq0 : cx - w - 1 = 0 := by omega
      rw [hEq0, Nat.pow_zero] at hLt; omega
    refine naturalLimbs_length_eq_of_bounds hGe1 hLt (fun hGe2 => ?_)
    have hCx2 : 2 ≤ cx := by omega
    have hXGe := naturalLimbs_ge_pow_pred x hCx2
    have hU1 : UInt64.size ^ (cx - 1) = 2 ^ (64 * (cx - 1)) := by
      show (2 ^ 64) ^ _ = _; rw [← Nat.pow_mul]
    have hU2 : UInt64.size ^ (cx - w - 1 - 1) = 2 ^ (64 * (cx - w - 2)) := by
      show (2 ^ 64) ^ _ = _; rw [← Nat.pow_mul]; congr 1
    rw [hU1] at hXGe; rw [hU2, Nat.shiftRight_eq_div_pow]
    have hPowMul : 2 ^ (64 * (cx - w - 2)) * 2 ^ y ≤ 2 ^ (64 * (cx - 1)) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (Nat.le_trans hPowMul hXGe)
  · rw [ite_eq_right hTop0]
    have hLt := nat_lt_pow64_of_limbs_zero (x >>> y) (cx - w) hZeroAbove
    refine naturalLimbs_length_eq_of_bounds (by omega) hLt (fun _ => ?_)
    by_contra hSmall
    have hDiv0 : (x >>> y) / UInt64.size ^ (cx - w - 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_not_le hSmall)
    have hZ : (naturalLimbAt (x >>> y) (cx - w - 1)).toNat = 0 := by
      rw [naturalLimbAt_toNat, hDiv0, Nat.zero_mod]
    exact hTop0 (UInt64.toNat_inj.mp hZ)

private def loadLimb64Prog (nlIdx nhIdx idx dst : Nat) : Wasm.Program := [
  .localGet 0, .localGet idx, .call nhIdx, .extendUI32, .constI64 32, .shlI64,
  .localGet 0, .localGet idx, .call nlIdx, .extendUI32, .orI64, .localSet dst]

private def computeShiftedLimbProg (nlIdx nhIdx : Nat) : Wasm.Program := [
  .localGet 16, .localGet 12, .add, .localSet 17] ++
  loadLimb64Prog nlIdx nhIdx 17 19 ++ [
  .localGet 2, .const 63, .and, .localSet 14,
  .localGet 14, .eqz,
  .iff 0 0 [.localGet 19, .localSet 4]
    ([.constI64 0, .localSet 20,
      .localGet 17, .const 1, .add, .localSet 17,
      .localGet 17, .localGet 10, .ltU,
      .iff 0 0 (loadLimb64Prog nlIdx nhIdx 17 20) [],
      .localGet 19, .localGet 14, .extendUI32, .shrUI64,
      .localGet 20, .const 64, .localGet 14, .sub, .extendUI32, .shlI64,
      .orI64, .localSet 4])]

private def storeShiftedLimbProg : Wasm.Program :=
  scale8Prog 16 18 ++ [
  .localGet 7, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add,
  .localGet 4, .wrapI64, .store32 0,
  .localGet 7, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add,
  .localGet 4, .constI64 32, .shrUI64, .wrapI64, .store32 4]

private def shiftRightFullProg (vnIdx ncIdx nlIdx nhIdx mnIdx baIdx : Nat) : Wasm.Program := [
  .localGet 0, .call vnIdx,
  .localGet 1, .call vnIdx,
  .localGet 0, .call ncIdx, .localSet 10,
  .localGet 1, .call ncIdx, .localSet 11,
  .localGet 11, .const 1, .gtU,
  .iff 0 0 [.const 1, .ret] [],
  .localGet 1, .const 0, .call nlIdx, .localSet 2,
  .localGet 1, .const 0, .call nhIdx, .localSet 3,
  .localGet 3, .const 6, .shrU, .localSet 13,
  .localGet 2, .const 6, .shrU,
  .localGet 3, .const 26, .shl, .or, .localSet 12,
  .localGet 13, .eqz, .iff 0 0 [] [.const 1, .ret],
  .localGet 12, .localGet 10, .geU, .iff 0 0 [.const 1, .ret] [],
  .localGet 10, .localGet 12, .sub, .localSet 15,
  .localGet 15, .const 1, .sub, .localSet 16] ++
  computeShiftedLimbProg nlIdx nhIdx ++ [
  .localGet 4, .eqzI64,
  .iff 0 0 [.localGet 15, .const 1, .sub, .localSet 15] [],
  .localGet 15, .eqz, .iff 0 0 [.const 1, .ret] [],
  .localGet 15, .const 1, .eq,
  .iff 0 0 ([.const 0, .localSet 16] ++ computeShiftedLimbProg nlIdx nhIdx ++ [
    .localGet 4, .wrapI64, .localGet 4, .constI64 32, .shrUI64, .wrapI64,
    .call mnIdx] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) [],
  .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 15,
  .call baIdx, .localSet 7,
  .const 0, .localSet 16,
  .loop 0 0 ([
    .localGet 16, .localGet 15, .eq,
    .iff 0 0 ([.localGet 7] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) []] ++
    computeShiftedLimbProg nlIdx nhIdx ++ storeShiftedLimbProg ++ [
    .localGet 16, .const 1, .add, .localSet 16, .br 0])]

set_option maxRecDepth 2048 in
private theorem shiftRightFunction_body_adapted {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : BitwiseCoreInstalled sm n g)
    {actual : FwFunction} {fn : Wasm.Function}
    (hSame : Same ResidentNatShift.function actual)
    (hAdapt : FirTalos.function sm actual = .ok fn) :
    fn.numParams = 2 ∧ fn.results.length = 1 ∧ fn.locals.length = 19 ∧
    fn.body = shiftRightFullProg inst.base.core.validateNaturalIdx inst.base.core.naturalCountIdx
      inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx
      inst.base.core.makeNaturalIdx inst.bigAllocIdx ++ FirTalos.functionTerminal sm actual := by
  have hDec := adapted_body_of_same_map_bw [
    (ResidentBigNumeric.validateNaturalName, inst.base.core.validateNaturalIdx),
    (ResidentBigNumeric.naturalCountName, inst.base.core.naturalCountIdx),
    (ResidentBigNumeric.naturalLowName, inst.base.core.naturalLowIdx),
    (ResidentBigNumeric.naturalHighName, inst.base.core.naturalHighIdx),
    (ResidentNumeric.makeNaturalName, inst.base.core.makeNaturalIdx),
    (ResidentBigNumeric.allocateName, inst.bigAllocIdx)] hSame hAdapt
    (by simp [inst.base.core.validateNaturalFound, inst.base.core.naturalCountFound,
      inst.base.core.naturalLowFound, inst.base.core.naturalHighFound,
      inst.base.core.makeNaturalFound, inst.bigAllocCall]) rfl
  refine ⟨by rw [Wasm.Function.numParams, hDec.1]; rfl,
    by rw [hDec.2.2.1]; rfl,
    by rw [hDec.2.1]; rfl,
    hDec.2.2.2⟩

private theorem wp_loadLimb64 {sm : FwModule} {n : Wasm.Module}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Store Unit} {wX : Word32} {x idx : Nat}
    {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (srcIdx dst : Nat)
    (hMem : ResidentMemoryRel t b.mem) (hRepX : NaturalRep t wX x)
    (hIdxLt : idx < (naturalLimbs x).length)
    (hPL : loc.params.length = 2) (hLL : loc.locals.length = 19) (hDstLt : dst < 21)
    (h0 : loc.get 0 = some (.i32 (UInt32.ofNat wX.value)))
    (hSrc : loc.get srcIdx = some (.i32 (UInt32.ofNat idx)))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = 2 → loc'.locals.length = 19 →
      (∀ k, k ≠ dst → loc'.get k = loc.get k) →
      loc'.get dst = some (.i64 (naturalLimbAt x idx)) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (loadLimb64Prog core.naturalLowIdx core.naturalHighIdx srcIdx dst ++ rest) Q b
      { loc with values := [] } {} := by
  have hAt : (naturalLimbs x)[idx]? = some (naturalLimbAt x idx) := by
    unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt]; rfl
  unfold loadLimb64Prog
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    show ({ loc with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wX.value)) from h0,
    show ({ loc with values := [.i32 (UInt32.ofNat wX.value)] } : Wasm.Locals).get srcIdx =
      some (.i32 (UInt32.ofNat idx)) from hSrc]
  apply Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRepX hAt (tail := []))
  intro f1 _ ⟨hf1, hvs1⟩; rw [hf1, hvs1]
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons, Wasm.wp_localGet_cons,
    show ({ loc with values := [.i64 (UInt64.ofNat (((naturalLimbAt x idx) >>> (32 : UInt64)).toUInt32).toNat <<< (32 % 64 : UInt64))] } :
      Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wX.value)) from h0,
    show ({ loc with values := [.i32 (UInt32.ofNat wX.value),
      .i64 (UInt64.ofNat (((naturalLimbAt x idx) >>> (32 : UInt64)).toUInt32).toNat <<< (32 % 64 : UInt64))] } :
      Wasm.Locals).get srcIdx = some (.i32 (UInt32.ofNat idx)) from hSrc]
  apply Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRepX hAt
    (tail := [.i64 (UInt64.ofNat (((naturalLimbAt x idx) >>> (32 : UInt64)).toUInt32).toNat <<< (32 % 64 : UInt64))]))
  intro f2 _ ⟨hf2, hvs2⟩; rw [hf2, hvs2]
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_orI64_cons, u64_of_halves]
  obtain ⟨lD, hSD⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := [.i64 (naturalLimbAt x idx)] })
    (value := .i64 (naturalLimbAt x idx)) (index := dst) (by dsimp only; omega)
  have hLD := FirTalos.Correctness.locals_lengths_of_set? hSD; dsimp only at hLD
  have hUD := FirTalos.Correctness.localUpdate_of_set? hSD
  simp only [Wasm.wp_localSet_cons, hSD]
  exact hCont lD (by omega) (by omega) (fun k hk => hUD.2 hk) hUD.1

private theorem wp_computeShiftedLimb {sm : FwModule} {n : Wasm.Module}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Store Unit} {wX : Word32} {x y j : Nat}
    {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (hMem : ResidentMemoryRel t b.mem) (hRepX : NaturalRep t wX x)
    (hYLt64 : y < UInt64.size)
    (hJWhole : j + y / 64 < (naturalLimbs x).length)
    (hPL : loc.params.length = 2) (hLL : loc.locals.length = 19)
    (h0 : loc.get 0 = some (.i32 (UInt32.ofNat wX.value)))
    (h2 : loc.get 2 = some (.i32 (UInt64.ofNat y).toUInt32))
    (h10 : loc.get 10 = some (.i32 (UInt32.ofNat (naturalLimbs x).length)))
    (h12 : loc.get 12 = some (.i32 (UInt32.ofNat (y / 64))))
    (h16 : loc.get 16 = some (.i32 (UInt32.ofNat j)))
    (hCont : ∀ loc' : Wasm.Locals,
      loc'.params.length = 2 → loc'.locals.length = 19 →
      (∀ k, k ∉ [4, 14, 17, 19, 20] → loc'.get k = loc.get k) →
      loc'.get 4 = some (.i64 (naturalLimbAt (x >>> y) j)) →
      Wasm.wp n rest Q b { loc' with values := [] } {}) :
    Wasm.wp n (computeShiftedLimbProg core.naturalLowIdx core.naturalHighIdx ++ rest) Q b
      { loc with values := [] } {} := by
  have hCxLt : (naturalLimbs x).length < 536870908 := naturalRep_limbCount_lt_max hMem hRepX
  have hU32 : UInt32.size = 4294967296 := rfl
  have hAddU : UInt32.ofNat (y / 64) + UInt32.ofNat j = UInt32.ofNat (j + y / 64) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]
  have hBitU : (63 : UInt32) &&& (UInt64.ofNat y).toUInt32 = UInt32.ofNat (y % 64) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hYLt64,
      UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt y (by decide)) (by decide))]
    have h63 : (63 : UInt32).toNat = 63 := rfl
    rw [h63, Nat.and_comm]
    have hMod2 : y % 2 ^ 32 % 64 = y % 64 := by omega
    rw [show 63 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hMod2]
  unfold computeShiftedLimbProg
  simp only [List.cons_append, List.nil_append, List.append_assoc, Wasm.wp_localGet_cons,
    show ({ loc with values := [] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat j)) from h16,
    show ({ loc with values := [.i32 (UInt32.ofNat j)] } : Wasm.Locals).get 12 =
      some (.i32 (UInt32.ofNat (y / 64))) from h12,
    Wasm.wp_add_cons, hAddU]
  obtain ⟨l17, hS17⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { loc with values := [.i32 (UInt32.ofNat (j + y / 64))] })
    (value := .i32 (UInt32.ofNat (j + y / 64))) (index := 17) (by dsimp only; omega)
  have hL17 := FirTalos.Correctness.locals_lengths_of_set? hS17; dsimp only at hL17
  have hU17 := FirTalos.Correctness.localUpdate_of_set? hS17
  simp only [Wasm.wp_localSet_cons, hS17]
  refine wp_loadLimb64 core 17 19 hMem hRepX hJWhole (by omega) (by omega) (by decide)
    (by rw [hU17.2 (by decide)]; exact h0) hU17.1 fun l19 hP19 hL19 hO19 hG19 => ?_
  have h19_2 : ({ l19 with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt64.ofNat y).toUInt32) := by
    change l19.get 2 = _; rw [hO19 2 (by decide), hU17.2 (by decide)]; exact h2
  simp only [Wasm.wp_localGet_cons, h19_2, Wasm.wp_const_cons, Wasm.wp_and_cons, hBitU]
  obtain ⟨l14, hS14⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { l19 with values := [.i32 (UInt32.ofNat (y % 64))] })
    (value := .i32 (UInt32.ofNat (y % 64))) (index := 14) (by dsimp only; omega)
  have hL14 := FirTalos.Correctness.locals_lengths_of_set? hS14; dsimp only at hL14
  have hU14 := FirTalos.Correctness.localUpdate_of_set? hS14
  simp only [Wasm.wp_localSet_cons, hS14, Wasm.wp_localGet_cons,
    show ({ l14 with values := [] } : Wasm.Locals).get 14 = some (.i32 (UInt32.ofNat (y % 64))) from hU14.1,
    Wasm.wp_eqz_cons]
  have hBitLt64 : y % 64 < 64 := Nat.mod_lt y (by decide)
  by_cases hB0 : y % 64 = 0
  · have hEq0 : UInt32.ofNat (y % 64) = 0 := by rw [hB0]; rfl
    rw [ite_eq_left hEq0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have h14_19 : ({ l14 with values := [] } : Wasm.Locals).get 19 = some (.i64 (naturalLimbAt x (j + y / 64))) := by
      change l14.get 19 = _; rw [hU14.2 (by decide)]; exact hG19
    obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l14 with values := [.i64 (naturalLimbAt x (j + y / 64))] })
      (value := .i64 (naturalLimbAt x (j + y / 64))) (index := 4) (by dsimp only; omega)
    have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
    have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, h14_19,
      Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
    refine hCont l4 (by omega) (by omega) ?_ ?_
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      obtain ⟨h4, h14k, h17k, h19k, _⟩ := hk
      rw [hU4.2 h4]; change l14.get k = _; rw [hU14.2 h14k]; change l19.get k = _
      rw [hO19 k h19k, hU17.2 h17k]; rfl
    · rw [naturalLimbAt_shiftRight, shiftedLimb, ite_eq_left hB0]; exact hU4.1
  · have hNe0 : UInt32.ofNat (y % 64) ≠ 0 := by
      intro hEq; have h1 := congrArg UInt32.toNat hEq
      rw [UInt32.toNat_ofNat_of_lt' (by omega)] at h1; exact hB0 h1
    rw [ite_eq_right hNe0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    obtain ⟨l20, hS20⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l14 with values := [.i64 0] }) (value := .i64 0) (index := 20) (by dsimp only; omega)
    have hL20 := FirTalos.Correctness.locals_lengths_of_set? hS20; dsimp only at hL20
    have hU20 := FirTalos.Correctness.localUpdate_of_set? hS20
    have h20_17 : ({ l20 with values := [] } : Wasm.Locals).get 17 =
        some (.i32 (UInt32.ofNat (j + y / 64))) := by
      change l20.get 17 = _; rw [hU20.2 (by decide)]; change l14.get 17 = _
      rw [hU14.2 (by decide)]; change l19.get 17 = _; rw [hO19 17 (by decide)]; exact hU17.1
    have hSuccS : (1 : UInt32) + UInt32.ofNat (j + y / 64) = UInt32.ofNat (j + y / 64 + 1) := by
      rw [UInt32.add_comm, show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
    obtain ⟨l17', hS17'⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := { l20 with values := [.i32 (UInt32.ofNat (j + y / 64 + 1))] })
      (value := .i32 (UInt32.ofNat (j + y / 64 + 1))) (index := 17) (by dsimp only; omega)
    have hL17' := FirTalos.Correctness.locals_lengths_of_set? hS17'; dsimp only at hL17'
    have hU17' := FirTalos.Correctness.localUpdate_of_set? hS17'
    have h17'_10 : ({ l17' with values := [.i32 (UInt32.ofNat (j + y / 64 + 1))] } : Wasm.Locals).get 10 =
        some (.i32 (UInt32.ofNat (naturalLimbs x).length)) := by
      change l17'.get 10 = _; rw [hU17'.2 (by decide)]; change l20.get 10 = _
      rw [hU20.2 (by decide)]; change l14.get 10 = _; rw [hU14.2 (by decide)]
      change l19.get 10 = _; rw [hO19 10 (by decide), hU17.2 (by decide)]; exact h10
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_constI64_cons,
      Wasm.wp_localSet_cons, hS20, Wasm.wp_localGet_cons, h20_17, Wasm.wp_const_cons,
      Wasm.wp_add_cons, hSuccS, hS17',
      show ({ l17' with values := [] } : Wasm.Locals).get 17 =
        some (.i32 (UInt32.ofNat (j + y / 64 + 1))) from hU17'.1,
      h17'_10, Wasm.wp_ltU_cons]
    have hAfterNext : ∀ (Q' : Wasm.Assertion Unit) (lN : Wasm.Locals),
        (∀ l, l.values = [] → Wasm.wp n rest Q b l {} → Q' (.Fallthrough b l)) →
        lN.params.length = 2 → lN.locals.length = 19 →
        (∀ k, k ∉ [4, 14, 17, 19, 20] → lN.get k = loc.get k) →
        lN.get 14 = some (.i32 (UInt32.ofNat (y % 64))) →
        lN.get 19 = some (.i64 (naturalLimbAt x (j + y / 64))) →
        lN.get 20 = some (.i64 (naturalLimbAt x (j + y / 64 + 1))) →
        Wasm.wp n [.localGet 19, .localGet 14, .extendUI32, .shrUI64,
          .localGet 20, .const 64, .localGet 14, .sub, .extendUI32, .shlI64,
          .orI64, .localSet 4] Q' b { lN with values := [] } {} := by
      intro Q' lN hQ' hPN hLN hON hN14 hN19 hN20
      have hSub64 : (64 : UInt32) - UInt32.ofNat (y % 64) = UInt32.ofNat (64 - y % 64) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le 64 (UInt32.ofNat (y % 64)) (by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega)]; change y % 64 ≤ 64; omega),
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
        rfl
      have hExtB : (UInt64.ofNat (UInt32.ofNat (y % 64)).toNat) % 64 = UInt64.ofNat (y % 64) := by
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt64.toNat_mod,
          UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hBitLt64 (by decide))]
        change y % 64 % 64 = y % 64; exact Nat.mod_eq_of_lt hBitLt64
      have hExtS : (UInt64.ofNat (UInt32.ofNat (64 - y % 64)).toNat) % 64 = UInt64.ofNat (64 - y % 64) := by
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt64.toNat_mod,
          UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega : 64 - y % 64 < 64) (by decide))]
        change (64 - y % 64) % 64 = 64 - y % 64; exact Nat.mod_eq_of_lt (by omega)
      have hComb : (naturalLimbAt x (j + y / 64) >>> UInt64.ofNat (y % 64)) |||
          (naturalLimbAt x (j + y / 64 + 1) <<< UInt64.ofNat (64 - y % 64)) =
          naturalLimbAt (x >>> y) j := by
        rw [naturalLimbAt_shiftRight, shiftedLimb, ite_eq_right hB0]
      simp only [Wasm.wp_localGet_cons,
        show ({ lN with values := [] } : Wasm.Locals).get 19 =
          some (.i64 (naturalLimbAt x (j + y / 64))) from hN19,
        show ({ lN with values := [.i64 (naturalLimbAt x (j + y / 64))] } : Wasm.Locals).get 14 =
          some (.i32 (UInt32.ofNat (y % 64))) from hN14,
        Wasm.wp_extendUI32_cons, Wasm.wp_shrUI64_cons, hExtB,
        show ({ lN with values := [.i64 (naturalLimbAt x (j + y / 64) >>> UInt64.ofNat (y % 64))] } :
          Wasm.Locals).get 20 = some (.i64 (naturalLimbAt x (j + y / 64 + 1))) from hN20,
        Wasm.wp_const_cons,
        show ({ lN with values := [.i32 64, .i64 (naturalLimbAt x (j + y / 64 + 1)),
          .i64 (naturalLimbAt x (j + y / 64) >>> UInt64.ofNat (y % 64))] } : Wasm.Locals).get 14 =
          some (.i32 (UInt32.ofNat (y % 64))) from hN14,
        Wasm.wp_sub_cons, hSub64, Wasm.wp_shlI64_cons, hExtS, Wasm.wp_orI64_cons, hComb]
      obtain ⟨l4, hS4⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { lN with values := [.i64 (naturalLimbAt (x >>> y) j)] })
        (value := .i64 (naturalLimbAt (x >>> y) j)) (index := 4) (by dsimp only; omega)
      have hL4 := FirTalos.Correctness.locals_lengths_of_set? hS4; dsimp only at hL4
      have hU4 := FirTalos.Correctness.localUpdate_of_set? hS4
      simp only [Wasm.wp_localSet_cons, hS4, Wasm.wp_nil]
      refine hQ' { l4 with values := [] } rfl ?_
      refine hCont l4 (by omega) (by omega) ?_ hU4.1
      intro k hk
      have hK4 : k ≠ 4 := fun h => hk (by simp [h])
      rw [hU4.2 hK4]; exact hON k hk
    have h17'_keep : ∀ k, k ∉ [4, 14, 17, 19, 20] → l17'.get k = loc.get k := fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      obtain ⟨_, h14k, h17k, h19k, h20k⟩ := hk
      rw [hU17'.2 h17k]; change l20.get k = _; rw [hU20.2 h20k]; change l14.get k = _
      rw [hU14.2 h14k]; change l19.get k = _; rw [hO19 k h19k, hU17.2 h17k]; rfl
    have h17'_14 : l17'.get 14 = some (.i32 (UInt32.ofNat (y % 64))) := by
      rw [hU17'.2 (by decide)]; change l20.get 14 = _; rw [hU20.2 (by decide)]; exact hU14.1
    have h17'_19 : l17'.get 19 = some (.i64 (naturalLimbAt x (j + y / 64))) := by
      rw [hU17'.2 (by decide)]; change l20.get 19 = _; rw [hU20.2 (by decide)]
      change l14.get 19 = _; rw [hU14.2 (by decide)]; exact hG19
    by_cases hNextLt : j + y / 64 + 1 < (naturalLimbs x).length
    · have hLtU : UInt32.ofNat (j + y / 64 + 1) < UInt32.ofNat (naturalLimbs x).length := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]; exact hNextLt
      rw [ite_eq_left hLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [← List.append_nil (loadLimb64Prog core.naturalLowIdx core.naturalHighIdx 17 20)]
      refine wp_loadLimb64 core 17 20 hMem hRepX hNextLt (by omega) (by omega) (by decide)
        (by rw [h17'_keep 0 (by decide)]; exact h0) hU17'.1 fun l20' hP20' hL20' hO20' hG20' => ?_
      rw [Wasm.wp_nil]
      dsimp only
      refine hAfterNext _ l20' (fun l hl h => by cases l; simp at hl; subst hl; exact h) hP20' hL20'
        (fun k hk => by
          have h20k : k ≠ 20 := fun h => hk (by simp [h])
          rw [hO20' k h20k]; exact h17'_keep k hk)
        (by rw [hO20' 14 (by decide)]; exact h17'_14)
        (by rw [hO20' 19 (by decide)]; exact h17'_19) hG20'
    · have hNotLtU : ¬ (UInt32.ofNat (j + y / 64 + 1) < UInt32.ofNat (naturalLimbs x).length) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]; exact hNextLt
      rw [ite_eq_right hNotLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hNextZ : naturalLimbAt x (j + y / 64 + 1) = 0 := by
        unfold naturalLimbAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hNextLt)]; rfl
      refine hAfterNext _ l17' (fun l hl h => by cases l; simp at hl; subst hl; exact h)
        (by omega) (by omega) h17'_keep h17'_14 h17'_19 ?_
      rw [hNextZ, hU17'.2 (by decide)]; exact hU20.1

/-- Complete allocating & OOM Wasm refinement for `ResidentNatShift.function` (`Nat.shiftRight`)
on ALL canonical `NaturalRep` inputs! -/
theorem shiftRight_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g srIdx : Nat}
    {srActual : FwFunction} {srFn : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (inst : BitwiseCoreInstalled sm n g)
    (hSame : Same ResidentNatShift.function srActual)
    (hAdapt : FirTalos.function sm srActual = .ok srFn)
    (hFound : n.funcs[srIdx]? = some srFn)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {wX wY : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem)
    (hRepX : NaturalRep t wX x) (hRepY : NaturalRep t wY y)
    (hBlkX : LiveNaturalBlock a.host.runtime.heap wX x) :
    NatOpOutcome n R view full g a b (x >>> y)
      (fun b' res =>
        Wasm.TerminatesWith {} n srIdx b ([.i32 (UInt32.ofNat wY.value), .i32 (UInt32.ofNat wX.value)] ++ tail)
          (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat res.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n srIdx b ([.i32 (UInt32.ofNat wY.value), .i32 (UInt32.ofNat wX.value)] ++ tail) {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") := by
  have hPagesPos : 0 < b.mem.pages := by
    have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
      Nat.le_trans alloc.startBase (alloc.startLe rel)
    obtain ⟨t', hRel', hMir'⟩ := (alloc.store rel).memory
    have hCur : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRel'.size_eq, ← hMir'.cursor]; exact hMir'.frontier.cursorInBounds
    unfold heapBase at hBase; unfold wasmPageBytes at hCur; omega
  by_cases hFits : x >>> y ≤ maxImmediatePayload
  · refine .immediate hFits ?_
    exact terminatesWith_shiftRight_immediate inst.base.core hSame hAdapt (by simp [inst.base.closed])
      (by simpa [inst.base.closed] using hFound) hMem hPagesPos hRepX hRepY hFits
  · have hLarge : maxImmediatePayload < x >>> y := Nat.lt_of_not_le hFits
    have hSrPos : 0 < x >>> y := by unfold maxImmediatePayload at hLarge; omega
    set cx := (naturalLimbs x).length
    set k := (naturalLimbs (x >>> y)).length
    have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepX
    obtain ⟨hYLt, hKForm⟩ := shiftRight_count_and_length x y hSrPos
    have hYLt64 : y < UInt64.size := Nat.lt_trans hYLt (by have : UInt64.size = 18446744073709551616 := rfl; omega)
    have hCy1 : (naturalLimbs y).length = 1 := (naturalLimbs_length_eq_one_iff y).mpr hYLt64
    have hYAt0 : (naturalLimbs y)[0]? = some (UInt64.ofNat y) := by
      have hEq : naturalLimbs y = [UInt64.ofNat y] := by
        conv_lhs => unfold naturalLimbs
        simp [hYLt64]
      rw [hEq]; rfl
    have hWLtCx : y / 64 < cx := by omega
    have hKLeDiff : k ≤ cx - y / 64 := by
      change (naturalLimbs (x >>> y)).length ≤ cx - y / 64; rw [hKForm]; split <;> omega
    have hKLt : k < 536870908 := by omega
    have hKPos : 0 < k := naturalLimbs_length_pos (x >>> y)
    have hKNe0 : UInt32.ofNat k ≠ 0 := by
      intro hEq; have h1 := congrArg UInt32.toNat hEq
      rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega), UInt32.toNat_zero] at h1; omega
    have hU32 : UInt32.size = 4294967296 := rfl
    have hWholeHi0 : ((UInt64.ofNat y >>> (32 : UInt64)).toUInt32) >>> (6 % 32 : UInt32) = 0 := by
      apply UInt32.toNat_inj.mp
      simp only [UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
        UInt64.toNat_ofNat_of_lt' hYLt64, UInt32.reduceToNat, UInt64.reduceToNat,
        Nat.reduceMod, Nat.shiftRight_eq_div_pow]
      have : y / 2 ^ 32 < 8 := by omega
      rw [Nat.mod_eq_of_lt (by omega : y / 2 ^ 32 < 4294967296)]
      change y / 2 ^ 32 / 2 ^ 6 = 0; omega
    have hWholeLo : ((UInt64.ofNat y).toUInt32 >>> (6 % 32 : UInt32)) |||
        (((UInt64.ofNat y >>> (32 : UInt64)).toUInt32) <<< (26 % 32 : UInt32)) =
        UInt32.ofNat (y / 64) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
        UInt32.toNat_ofNat_of_lt' (by omega)]
      simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hYLt64,
        UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        show (6 % 32 : UInt32).toNat % 32 = 6 from rfl,
        show (26 % 32 : UInt32).toNat % 32 = 26 from rfl]
      have hHiLt8 : y / 2 ^ 32 < 8 := by omega
      rw [Nat.mod_eq_of_lt (by omega : y / 2 ^ 32 < 4294967296),
        Nat.mod_eq_of_lt (by omega : y / 2 ^ 32 * 2 ^ 26 < 2 ^ 32)]
      apply Nat.eq_of_testBit_eq; intro i
      rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_or, Nat.testBit_div_two_pow,
        Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_div_two_pow]
      by_cases hi26 : i < 26
      · simp [show ¬ (26 ≤ i) by omega, show 6 + i < 32 by omega, Nat.add_comm i 6]
      · have hGe26 : 26 ≤ i := Nat.le_of_not_lt hi26
        have hSum : i - 26 + 32 = 6 + i := by omega
        simp [hGe26, hSum, Nat.add_comm i 6]
    obtain ⟨hNP, hNR, hLLen, hBody⟩ := shiftRightFunction_body_adapted inst hSame hAdapt
    have hPrefix : ∀ (Q : Wasm.Assertion Unit),
        (∀ loc : Wasm.Locals,
          loc.params.length = 2 → loc.locals.length = 19 →
          loc.get 0 = some (.i32 (UInt32.ofNat wX.value)) →
          loc.get 2 = some (.i32 (UInt64.ofNat y).toUInt32) →
          loc.get 10 = some (.i32 (UInt32.ofNat cx)) →
          loc.get 12 = some (.i32 (UInt32.ofNat (y / 64))) →
          loc.get 15 = some (.i32 (UInt32.ofNat k)) →
          Wasm.wp n ([
            .localGet 15, .const 1, .eq,
            .iff 0 0 ([.const 0, .localSet 16] ++
              computeShiftedLimbProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++ [
              .localGet 4, .wrapI64, .localGet 4, .constI64 32, .shrUI64, .wrapI64,
              .call inst.base.core.makeNaturalIdx] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) [],
            .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 15,
            .call inst.bigAllocIdx, .localSet 7,
            .const 0, .localSet 16,
            .loop 0 0 ([
              .localGet 16, .localGet 15, .eq,
              .iff 0 0 ([.localGet 7] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) []] ++
              computeShiftedLimbProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++
              storeShiftedLimbProg ++ [
              .localGet 16, .const 1, .add, .localSet 16, .br 0])] ++
            FirTalos.functionTerminal sm srActual) Q b { loc with values := [] } {}) →
        Wasm.wp n srFn.body Q b
          (srFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wY.value),
            Wasm.Value.i32 (UInt32.ofNat wX.value)] ++ tail).take srFn.numParams).reverse) {} := by
      intro Q hCont
      rw [hBody]
      set entry := srFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wY.value),
        Wasm.Value.i32 (UInt32.ofNat wX.value)] ++ tail).take srFn.numParams).reverse
      have hEP : entry.params.length = 2 := by simp [entry, Wasm.Function.toLocals, hNP]
      have hEL : entry.locals.length = 19 := by simp [entry, Wasm.Function.toLocals, hLLen]
      have hEV : entry = { entry with values := [] } := by simp [entry, Wasm.Function.toLocals]
      have hE0 : entry.get 0 = some (.i32 (UInt32.ofNat wX.value)) := by
        simp [entry, Wasm.Function.toLocals, hNP]
      have hE1 : entry.get 1 = some (.i32 (UInt32.ofNat wY.value)) := by
        simp [entry, Wasm.Function.toLocals, hNP]
      rw [hEV]
      unfold shiftRightFullProg
      simp only [List.cons_append, List.nil_append, List.append_assoc, Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 =
          some (.i32 (UInt32.ofNat wX.value)) from hE0]
      apply Wasm.wp_call_tw (inst.base.core.validateNatural hMem hRepX (tail := []))
      intro f1 _ ⟨hf1, hvs1⟩; rw [hf1, hvs1]
      simp only [Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wY.value)) from hE1]
      apply Wasm.wp_call_tw (inst.base.core.validateNatural hMem hRepY (tail := []))
      intro f2 _ ⟨hf2, hvs2⟩; rw [hf2, hvs2]
      simp only [Wasm.wp_localGet_cons,
        show ({ entry with values := [] } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat wX.value)) from hE0]
      apply Wasm.wp_call_tw (inst.base.core.naturalCount hMem hRepX (tail := []))
      intro f3 _ ⟨hf3, hvs3⟩; rw [hf3, hvs3]
      change Wasm.wp n (.localSet 10 :: _) _ b { entry with values := [.i32 (UInt32.ofNat cx)] } {}
      obtain ⟨l10, hS10⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { entry with values := [.i32 (UInt32.ofNat cx)] })
        (value := .i32 (UInt32.ofNat cx)) (index := 10) (by dsimp only; omega)
      have hL10 := FirTalos.Correctness.locals_lengths_of_set? hS10; dsimp only at hL10
      have hU10 := FirTalos.Correctness.localUpdate_of_set? hS10
      have h10_1 : ({ l10 with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wY.value)) := by
        change l10.get 1 = _; rw [hU10.2 (by decide)]; exact hE1
      simp only [Wasm.wp_localSet_cons, hS10, Wasm.wp_localGet_cons, h10_1]
      apply Wasm.wp_call_tw (inst.base.core.naturalCount hMem hRepY (tail := []))
      intro f4 _ ⟨hf4, hvs4⟩; rw [hf4, hvs4, hCy1]
      change Wasm.wp n (.localSet 11 :: _) _ b { l10 with values := [.i32 1] } {}
      obtain ⟨l11, hS11⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l10 with values := [.i32 1] }) (value := .i32 1) (index := 11) (by dsimp only; omega)
      have hL11 := FirTalos.Correctness.locals_lengths_of_set? hS11; dsimp only at hL11
      have hU11 := FirTalos.Correctness.localUpdate_of_set? hS11
      simp only [Wasm.wp_localSet_cons, hS11, Wasm.wp_localGet_cons,
        show ({ l11 with values := [] } : Wasm.Locals).get 11 = some (.i32 1) from hU11.1,
        Wasm.wp_const_cons, Wasm.wp_gtU_cons, ite_eq_right (by decide : ¬ (1 : UInt32) > 1)]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      have h11_1 : ({ l11 with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wY.value)) := by
        change l11.get 1 = _; rw [hU11.2 (by decide)]; exact h10_1
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, h11_1,
        Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (inst.base.core.naturalLimb (part := .low) hMem hRepY hYAt0 (tail := []))
      intro f5 _ ⟨hf5, hvs5⟩; rw [hf5, hvs5]
      obtain ⟨l2, hS2⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l11 with values := [.i32 (UInt64.ofNat y).toUInt32] })
        (value := .i32 (UInt64.ofNat y).toUInt32) (index := 2) (by dsimp only; omega)
      have hL2 := FirTalos.Correctness.locals_lengths_of_set? hS2; dsimp only at hL2
      have hU2 := FirTalos.Correctness.localUpdate_of_set? hS2
      have h2_1 : ({ l2 with values := [] } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat wY.value)) := by
        change l2.get 1 = _; rw [hU2.2 (by decide)]; exact h11_1
      simp only [Wasm.wp_localSet_cons, hS2, Wasm.wp_localGet_cons, h2_1, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (inst.base.core.naturalLimb (part := .high) hMem hRepY hYAt0 (tail := []))
      intro f6 _ ⟨hf6, hvs6⟩; rw [hf6, hvs6]
      obtain ⟨l3, hS3⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l2 with values := [.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32] })
        (value := .i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32) (index := 3) (by dsimp only; omega)
      have hL3 := FirTalos.Correctness.locals_lengths_of_set? hS3; dsimp only at hL3
      have hU3 := FirTalos.Correctness.localUpdate_of_set? hS3
      simp only [Wasm.wp_localSet_cons, hS3, Wasm.wp_localGet_cons,
        show ({ l3 with values := [] } : Wasm.Locals).get 3 =
          some (.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32) from hU3.1,
        Wasm.wp_const_cons, Wasm.wp_shrU_cons, hWholeHi0]
      obtain ⟨l13, hS13⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l3 with values := [.i32 0] }) (value := .i32 0) (index := 13) (by dsimp only; omega)
      have hL13 := FirTalos.Correctness.locals_lengths_of_set? hS13; dsimp only at hL13
      have hU13 := FirTalos.Correctness.localUpdate_of_set? hS13
      have h13_2 : ({ l13 with values := [] } : Wasm.Locals).get 2 = some (.i32 (UInt64.ofNat y).toUInt32) := by
        change l13.get 2 = _; rw [hU13.2 (by decide)]; change l3.get 2 = _; rw [hU3.2 (by decide)]; exact hU2.1
      have h13_3 : ({ l13 with values := [.i32 ((UInt64.ofNat y).toUInt32 >>> (6 % 32 : UInt32))] } :
          Wasm.Locals).get 3 = some (.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32) := by
        change l13.get 3 = _; rw [hU13.2 (by decide)]; exact hU3.1
      simp only [Wasm.wp_localSet_cons, hS13, Wasm.wp_localGet_cons, h13_2,
        h13_3, Wasm.wp_shl_cons, Wasm.wp_or_cons, hWholeLo]
      obtain ⟨l12, hS12⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l13 with values := [.i32 (UInt32.ofNat (y / 64))] })
        (value := .i32 (UInt32.ofNat (y / 64))) (index := 12) (by dsimp only; omega)
      have hL12 := FirTalos.Correctness.locals_lengths_of_set? hS12; dsimp only at hL12
      have hU12 := FirTalos.Correctness.localUpdate_of_set? hS12
      have h12_13 : ({ l12 with values := [] } : Wasm.Locals).get 13 = some (.i32 0) := by
        change l12.get 13 = _; rw [hU12.2 (by decide)]; exact hU13.1
      simp only [hS12, h12_13, Wasm.wp_eqz_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil]
      have h12_10 : l12.get 10 = some (.i32 (UInt32.ofNat cx)) := by
        rw [hU12.2 (by decide)]; change l13.get 10 = _; rw [hU13.2 (by decide)]
        change l3.get 10 = _; rw [hU3.2 (by decide)]; change l2.get 10 = _; rw [hU2.2 (by decide)]
        change l11.get 10 = _; rw [hU11.2 (by decide)]; exact hU10.1
      have hNotGe : ¬ (UInt32.ofNat (y / 64) ≥ UInt32.ofNat cx) := by
        rw [ge_iff_le, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        show ({ l12 with values := [] } : Wasm.Locals).get 12 = some (.i32 (UInt32.ofNat (y / 64))) from hU12.1,
        show ({ l12 with values := [.i32 (UInt32.ofNat (y / 64))] } : Wasm.Locals).get 10 =
          some (.i32 (UInt32.ofNat cx)) from h12_10, Wasm.wp_geU_cons, ite_eq_right hNotGe]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      have hSubCx : UInt32.ofNat cx - UInt32.ofNat (y / 64) = UInt32.ofNat (cx - y / 64) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le (UInt32.ofNat cx) (UInt32.ofNat (y / 64)) (by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]
      obtain ⟨l15, hS15⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l12 with values := [.i32 (UInt32.ofNat (cx - y / 64))] })
        (value := .i32 (UInt32.ofNat (cx - y / 64))) (index := 15) (by dsimp only; omega)
      have hL15 := FirTalos.Correctness.locals_lengths_of_set? hS15; dsimp only at hL15
      have hU15 := FirTalos.Correctness.localUpdate_of_set? hS15
      have hSub1 : UInt32.ofNat (cx - y / 64) - 1 = UInt32.ofNat (cx - y / 64 - 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le (UInt32.ofNat (cx - y / 64)) 1 (by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega)]; change 1 ≤ cx - y / 64; omega),
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
        rfl
      obtain ⟨l16, hS16⟩ := FirTalos.Correctness.locals_set?_exists
        (locals := { l15 with values := [.i32 (UInt32.ofNat (cx - y / 64 - 1))] })
        (value := .i32 (UInt32.ofNat (cx - y / 64 - 1))) (index := 16) (by dsimp only; omega)
      have hL16 := FirTalos.Correctness.locals_lengths_of_set? hS16; dsimp only at hL16
      have hU16 := FirTalos.Correctness.localUpdate_of_set? hS16
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        show ({ l12 with values := [] } : Wasm.Locals).get 10 = some (.i32 (UInt32.ofNat cx)) from h12_10,
        show ({ l12 with values := [.i32 (UInt32.ofNat cx)] } : Wasm.Locals).get 12 =
          some (.i32 (UInt32.ofNat (y / 64))) from hU12.1,
        Wasm.wp_sub_cons, hSubCx, Wasm.wp_localSet_cons, hS15,
        show ({ l15 with values := [] } : Wasm.Locals).get 15 =
          some (.i32 (UInt32.ofNat (cx - y / 64))) from hU15.1,
        Wasm.wp_const_cons, hSub1, hS16]
      have h12_0 : l12.get 0 = some (.i32 (UInt32.ofNat wX.value)) := by
        rw [hU12.2 (by decide)]; change l13.get 0 = _; rw [hU13.2 (by decide)]
        change l3.get 0 = _; rw [hU3.2 (by decide)]; change l2.get 0 = _; rw [hU2.2 (by decide)]
        change l11.get 0 = _; rw [hU11.2 (by decide)]; change l10.get 0 = _; rw [hU10.2 (by decide)]; exact hE0
      have h12_2 : l12.get 2 = some (.i32 (UInt64.ofNat y).toUInt32) := by
        rw [hU12.2 (by decide)]; exact h13_2
      refine wp_computeShiftedLimb inst.base.core hMem hRepX hYLt64 (by omega)
        (by omega) (by omega)
        (by rw [hU16.2 (by decide)]; change l15.get 0 = _; rw [hU15.2 (by decide)]; exact h12_0)
        (by rw [hU16.2 (by decide)]; change l15.get 2 = _; rw [hU15.2 (by decide)]; exact h12_2)
        (by rw [hU16.2 (by decide)]; change l15.get 10 = _; rw [hU15.2 (by decide)]; exact h12_10)
        (by rw [hU16.2 (by decide)]; change l15.get 12 = _; rw [hU15.2 (by decide)]; exact hU12.1)
        hU16.1 fun lC hPC hLC hOC hC4 => ?_
      have hC0 : lC.get 0 = some (.i32 (UInt32.ofNat wX.value)) := by
        rw [hOC 0 (by decide), hU16.2 (by decide)]; change l15.get 0 = _; rw [hU15.2 (by decide)]; exact h12_0
      have hC2 : lC.get 2 = some (.i32 (UInt64.ofNat y).toUInt32) := by
        rw [hOC 2 (by decide), hU16.2 (by decide)]; change l15.get 2 = _; rw [hU15.2 (by decide)]; exact h12_2
      have hC10 : lC.get 10 = some (.i32 (UInt32.ofNat cx)) := by
        rw [hOC 10 (by decide), hU16.2 (by decide)]; change l15.get 10 = _; rw [hU15.2 (by decide)]; exact h12_10
      have hC12 : lC.get 12 = some (.i32 (UInt32.ofNat (y / 64))) := by
        rw [hOC 12 (by decide), hU16.2 (by decide)]; change l15.get 12 = _; rw [hU15.2 (by decide)]; exact hU12.1
      have hC15 : lC.get 15 = some (.i32 (UInt32.ofNat (cx - y / 64))) := by
        rw [hOC 15 (by decide), hU16.2 (by decide)]; exact hU15.1
      have hAfterTrim : ∀ lT : Wasm.Locals,
          lT.params.length = 2 → lT.locals.length = 19 →
          lT.get 0 = some (.i32 (UInt32.ofNat wX.value)) →
          lT.get 2 = some (.i32 (UInt64.ofNat y).toUInt32) →
          lT.get 10 = some (.i32 (UInt32.ofNat cx)) →
          lT.get 12 = some (.i32 (UInt32.ofNat (y / 64))) →
          lT.get 15 = some (.i32 (UInt32.ofNat k)) →
          Wasm.wp n (.localGet 15 :: .eqz :: .iff 0 0 [.const 1, .ret] [] ::
            .localGet 15 :: .const 1 :: .eq ::
            .iff 0 0 ([.const 0, .localSet 16] ++
              computeShiftedLimbProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++ [
              .localGet 4, .wrapI64, .localGet 4, .constI64 32, .shrUI64, .wrapI64,
              .call inst.base.core.makeNaturalIdx] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) [] ::
            .const ObjectKind.natural.code :: .const bigNaturalMarker :: .const 0 :: .localGet 15 ::
            .call inst.bigAllocIdx :: .localSet 7 ::
            .const 0 :: .localSet 16 ::
            .loop 0 0 ([
              .localGet 16, .localGet 15, .eq,
              .iff 0 0 ([.localGet 7] ++ ResidentNat.retypeRawObjectResultProgram 7 8 9) []] ++
              computeShiftedLimbProg inst.base.core.naturalLowIdx inst.base.core.naturalHighIdx ++
              storeShiftedLimbProg ++ [
              .localGet 16, .const 1, .add, .localSet 16, .br 0]) ::
            FirTalos.functionTerminal sm srActual) Q b { lT with values := [] } {} := by
        intro lT hPT hLT hT0 hT2 hT10 hT12 hT15
        simp only [Wasm.wp_localGet_cons,
          show ({ lT with values := [] } : Wasm.Locals).get 15 = some (.i32 (UInt32.ofNat k)) from hT15,
          Wasm.wp_eqz_cons, ite_eq_right hKNe0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        simpa only [List.cons_append, List.nil_append] using hCont lT hPT hLT hT0 hT2 hT10 hT12 hT15
      simp only [Wasm.wp_localGet_cons,
        show ({ lC with values := [] } : Wasm.Locals).get 4 =
          some (.i64 (naturalLimbAt (x >>> y) (cx - y / 64 - 1))) from hC4,
        Wasm.wp_eqzI64_cons]
      by_cases hTop0 : naturalLimbAt (x >>> y) (cx - y / 64 - 1) = 0
      · have hKEq : k = cx - y / 64 - 1 := by
          change (naturalLimbs (x >>> y)).length = _; rw [hKForm, ite_eq_left hTop0]
        rw [ite_eq_left hTop0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l15', hS15'⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { lC with values := [.i32 (UInt32.ofNat (cx - y / 64 - 1))] })
          (value := .i32 (UInt32.ofNat (cx - y / 64 - 1))) (index := 15) (by dsimp only; omega)
        have hL15' := FirTalos.Correctness.locals_lengths_of_set? hS15'; dsimp only at hL15'
        have hU15' := FirTalos.Correctness.localUpdate_of_set? hS15'
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [Wasm.wp_localGet_cons,
          show ({ lC with values := [] } : Wasm.Locals).get 15 =
            some (.i32 (UInt32.ofNat (cx - y / 64))) from hC15]
        dsimp only
        rw [Wasm.wp_const_cons]; dsimp only
        rw [Wasm.wp_sub_cons]; dsimp only
        rw [hSub1, Wasm.wp_localSet_cons]; dsimp only
        rw [hS15']; dsimp only
        rw [Wasm.wp_nil]; dsimp only
        refine hAfterTrim l15' (by omega) (by omega)
          (by rw [hU15'.2 (by decide)]; exact hC0) (by rw [hU15'.2 (by decide)]; exact hC2)
          (by rw [hU15'.2 (by decide)]; exact hC10) (by rw [hU15'.2 (by decide)]; exact hC12)
          (by rw [hKEq]; exact hU15'.1)
      · have hKEq : k = cx - y / 64 := by
          change (naturalLimbs (x >>> y)).length = _; rw [hKForm, ite_eq_right hTop0]
        rw [ite_eq_right hTop0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        exact hAfterTrim lC hPC hLC hC0 hC2 hC10 hC12 (by rw [hKEq]; exact hC15)
    -- Dispatch allocation vs OOM!
    rcases natural_allocBlock_dispatch alloc rel inst.base.allocAdapted
        (by simp [inst.base.closed]) (by simpa [inst.base.closed] using inst.base.allocFound)
        inst.base.memory32 hLarge hKLt with
      ⟨s', rest', addr, b1, hAllocIn, hAddrFit, hAddrIn, hPagesLe, hCapB1, hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
      ⟨hNone, hExceed, hAllocOom, hFull, hViewOom⟩
    · refine .allocated hLarge s' rest' addr
        { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x >>> y) }
        hAllocIn hRel' ?_
      refine terminatesWith_of_wp_closed inst.base.closed hFound ?_
      refine hPrefix _ fun loc hPL hLL h0 h2 h10 h12 h15 => ?_
      by_cases hK1 : k = 1
      · have hLt64 : x >>> y < UInt64.size := (naturalLimbs_length_eq_one_iff (x >>> y)).mp hK1
        have hLimb0 : naturalLimbAt (x >>> y) 0 = UInt64.ofNat (x >>> y) := by
          apply UInt64.toNat_inj.mp
          rw [naturalLimbAt_toNat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hLt64,
            UInt64.toNat_ofNat_of_lt' hLt64]
        have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes := by
          rw [hK1]; decide
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hMakeRun := makeNatural_oneLimb_runs inst.base.closed inst.base.oneLimbCall inst.base.allocCall
          inst.base.makeNatAdapted inst.base.makeNatFound inst.base.oneLimbAdapted inst.base.oneLimbFound
          hLarge hLt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 15 = some (.i32 1) from by
            change loc.get 15 = _; rw [hK1] at h15; exact h15,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l16, hS16⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 16) (by dsimp only; omega)
        have hL16 := FirTalos.Correctness.locals_lengths_of_set? hS16; dsimp only at hL16
        have hU16 := FirTalos.Correctness.localUpdate_of_set? hS16
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, List.append_assoc,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS16]
        refine wp_computeShiftedLimb inst.base.core hMem hRepX hYLt64 (by change 0 + y / 64 < cx; omega)
          (by omega) (by omega)
          (by rw [hU16.2 (by decide)]; exact h0) (by rw [hU16.2 (by decide)]; exact h2)
          (by rw [hU16.2 (by decide)]; exact h10) (by rw [hU16.2 (by decide)]; exact h12) hU16.1
          fun lp hPp hLp _ hG4 => ?_
        rw [hLimb0] at hG4
        have hWrapLo : UInt32.ofNat ((UInt64.ofNat (x >>> y)).toNat % 2 ^ 32) =
            (UInt64.ofNat (x >>> y)).toUInt32 := by apply UInt32.toNat_inj.mp; simp
        have hWrapHi : UInt32.ofNat (((UInt64.ofNat (x >>> y)) >>> (32 : UInt64)).toNat % 2 ^ 32) =
            ((UInt64.ofNat (x >>> y)) >>> (32 : UInt64)).toUInt32 := by apply UInt32.toNat_inj.mp; simp
        simp only [Wasm.wp_localGet_cons,
          show ({ lp with values := [] } : Wasm.Locals).get 4 = some (.i64 (UInt64.ofNat (x >>> y))) from hG4,
          Wasm.wp_wrapI64_cons, hWrapLo,
          show ({ lp with values := [.i32 (UInt64.ofNat (x >>> y)).toUInt32] } : Wasm.Locals).get 4 =
            some (.i64 (UInt64.ofNat (x >>> y))) from hG4,
          Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 from rfl, hWrapHi]
        apply Wasm.wp_call_tw hMakeRun
        rintro bF _ ⟨rfl, rfl⟩
        have hP1 : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x >>> y) } : Store Unit).mem.pages := by
          simp only [writeNaturalBytes_pages]; omega
        refine wp_retypeRawObject 7 8 9 hP1 (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by decide) (by decide) ?_
        simp [FunctionBodyPost, hNP, hNR]
      · have hNe1 : UInt32.ofNat k ≠ 1 := by
          intro hEq; have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1; exact hK1 h1
        have hBytesEq : align8 (headerBytes + naturalLimbBytes * k) = headerBytes + naturalLimbBytes * k := by
          unfold align8 headerBytes naturalLimbBytes; omega
        rw [hBytesEq] at hAddrFit hAddrIn hAllocRun
        have hAddrFit32 : (UInt32.ofNat addr.value).toNat + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hAddrIn32 : (UInt32.ofNat addr.value).toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes := by
          rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega
        have hBigRun := bigAllocate_nat_runs inst.base.closed inst.oomCall inst.base.allocCall
          inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocRun hAddrIn32 (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 15 = some (.i32 (UInt32.ofNat k)) from h15,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
          show ({ loc with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 15 = some (.i32 (UInt32.ofNat k)) from h15]
        apply Wasm.wp_call_tw hBigRun
        rintro bHdr _ ⟨rfl, rfl⟩
        set hdrMem := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
          bigNaturalMarker (UInt32.ofNat k) (UInt32.ofNat (headerBytes + naturalLimbBytes * k))
        obtain ⟨l7, hS7⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 (UInt32.ofNat addr.value)] })
          (value := .i32 (UInt32.ofNat addr.value)) (index := 7) (by dsimp only; omega)
        have hL7 := FirTalos.Correctness.locals_lengths_of_set? hS7; dsimp only at hL7
        have hU7 := FirTalos.Correctness.localUpdate_of_set? hS7
        obtain ⟨l16, hS16⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { l7 with values := [.i32 0] }) (value := .i32 0) (index := 16) (by dsimp only; omega)
        have hL16 := FirTalos.Correctness.locals_lengths_of_set? hS16; dsimp only at hL16
        have hU16 := FirTalos.Correctness.localUpdate_of_set? hS16
        simp only [Wasm.wp_localSet_cons, hS7, Wasm.wp_const_cons, hS16]
        let Inv : Wasm.AssertionF Unit := fun st s =>
          s.values = [] ∧ s.params.length = 2 ∧ s.locals.length = 19 ∧
          s.get 0 = some (.i32 (UInt32.ofNat wX.value)) ∧
          s.get 2 = some (.i32 (UInt64.ofNat y).toUInt32) ∧
          s.get 7 = some (.i32 (UInt32.ofNat addr.value)) ∧
          s.get 10 = some (.i32 (UInt32.ofNat cx)) ∧
          s.get 12 = some (.i32 (UInt32.ofNat (y / 64))) ∧
          s.get 15 = some (.i32 (UInt32.ofNat k)) ∧
          ∃ i : Nat, i ≤ k ∧ s.get 16 = some (.i32 (UInt32.ofNat i)) ∧
            st = { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take i) }
        let μ : Store Unit → Wasm.Locals → Nat := fun _ s =>
          match s.get 16 with | some (.i32 idx) => k - idx.toNat | _ => 0
        have hInv0 : Inv { b1 with mem := hdrMem } { l16 with values := [] } := by
          refine ⟨rfl, by dsimp only; omega, by dsimp only; omega,
            by change l16.get 0 = _; rw [hU16.2 (by decide)]; change l7.get 0 = _; rw [hU7.2 (by decide)]; exact h0,
            by change l16.get 2 = _; rw [hU16.2 (by decide)]; change l7.get 2 = _; rw [hU7.2 (by decide)]; exact h2,
            by change l16.get 7 = _; rw [hU16.2 (by decide)]; exact hU7.1,
            by change l16.get 10 = _; rw [hU16.2 (by decide)]; change l7.get 10 = _; rw [hU7.2 (by decide)]; exact h10,
            by change l16.get 12 = _; rw [hU16.2 (by decide)]; change l7.get 12 = _; rw [hU7.2 (by decide)]; exact h12,
            by change l16.get 15 = _; rw [hU16.2 (by decide)]; change l7.get 15 = _; rw [hU7.2 (by decide)]; exact h15,
            0, Nat.zero_le k, hU16.1, rfl⟩
        refine Wasm.wp_loop_cons Inv μ hInv0 ?_
        rintro cur s ⟨hVals, hPs, hLs, hS0, hS2, hS7v, hS10, hS12, hS15, i, hiLe, hS16v, rfl⟩
        have hSVal : s = { s with values := [] } := by cases s; simp at hVals; subst hVals; rfl
        rw [hSVal]
        simp only [Wasm.wp_localGet_cons,
          show ({ s with values := [] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat i)) from hS16v,
          show ({ s with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 15 =
            some (.i32 (UInt32.ofNat k)) from hS15, Wasm.wp_eq_cons]
        by_cases hDone : i = k
        · subst hDone
          rw [ite_eq_left rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons,
            show ({ s with values := [] } : Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat addr.value)) from hS7v]
          have hTakeAll : (naturalLimbs (x >>> y)).take k = naturalLimbs (x >>> y) := List.take_length
          have hMemEq : writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take k) =
              writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x >>> y) := by
            rw [hTakeAll]
            have hEq := writeLimbs32_writeHeader32_eq_writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x >>> y)
              (by rw [hBytesEq]; exact hAddrFit32)
            simpa only [hdrMem, k, hBytesEq] using hEq
          rw [hMemEq]
          have hP1 : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x >>> y) } : Store Unit).mem.pages := by
            simp only [writeNaturalBytes_pages]; omega
          refine wp_retypeRawObject 7 8 9 hP1 (by omega) (by omega) (by omega) (by decide) (by decide) ?_
          simp [FunctionBodyPost, hNP, hNR]
        · have hiLt : i < k := Nat.lt_of_le_of_ne hiLe hDone
          have hNeK : UInt32.ofNat i ≠ UInt32.ofNat k := by
            intro hEq; have h1 := congrArg UInt32.toNat hEq
            rw [UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1; exact hDone h1
          rw [ite_eq_right hNeK]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          have hCurPages : (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take i)).pages =
              b1.mem.pages := by rw [writeLimbs32_pages]; rfl
          have hCurOut : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * k) ≤ z →
              (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take i)).bytes z =
                b1.mem.bytes z := by
            intro z hz
            have hTakeLen : ((naturalLimbs (x >>> y)).take i).length = i := by simp; omega
            have hAddrFitNat : addr.value + (headerBytes + naturalLimbBytes * k) ≤ UInt32.size := by
              rw [← UInt32.toNat_ofNat_of_lt' addr.isLt]; exact hAddrFit32
            rw [writeLimbs32_outside _ _ 0 _ z
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, Nat.zero_add, hTakeLen]
                  have hU : UInt32.size = 4294967296 := rfl
                  unfold headerBytes naturalLimbBytes at hAddrFitNat ⊢; rw [hU] at hAddrFitNat ⊢; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, Nat.zero_add, hTakeLen]
                  unfold headerBytes naturalLimbBytes at hz ⊢; omega)]
            exact writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ z
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  have hU : UInt32.size = 4294967296 := rfl
                  unfold headerBytes naturalLimbBytes at hAddrFitNat; unfold headerBytes
                  rw [hU] at hAddrFitNat ⊢; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  unfold headerBytes naturalLimbBytes at hz; unfold headerBytes; omega)
          have hAddrLoc' : a.host.runtime.heap.heapCursor ≤ addr.value ∨
              ∃ r ∈ a.host.runtime.heap.released,
                r.address.value = addr.value ∧ r.bytes = headerBytes + naturalLimbBytes * k :=
            hAddrLoc.elim .inl fun ⟨r, hr, hA, hB⟩ => .inr ⟨r, hr, congrArg Word32.value hA, hB.trans hBytesEq⟩
          have hLiveFrameX := liveNaturalBlock_frame_after_alloc
            (cur := { b1 with mem := writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take i) })
            (bytes := headerBytes + naturalLimbBytes * k)
            hMem hRepX hBlkX hPagesLe (by simp [hCurPages]) (by simp [hCurPages]; exact hCapB1)
            (fun z hLo hHi hNR => (hLiveUnch z).elim (fun hIn => absurd hIn (by
              rw [hBytesEq]
              rcases hAddrLoc' with hBump | ⟨r, hr, hEqA, hEqB⟩
              · omega
              · rcases hNR r hr with h1 | h2 <;> omega)) (fun hAll => hAll z hLo hHi hNR))
            hAddrLoc' hCurOut
          rw [List.append_assoc]
          refine wp_computeShiftedLimb inst.base.core hLiveFrameX.1 hLiveFrameX.2 hYLt64
            (Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_le hiLt hKLeDiff)) hPs hLs hS0 hS2 hS10 hS12 hS16v fun lp hPp hLp hOp hG4 => ?_
          have hP16 : lp.get 16 = some (.i32 (UInt32.ofNat i)) := by rw [hOp 16 (by decide)]; exact hS16v
          have hP7 : lp.get 7 = some (.i32 (UInt32.ofNat addr.value)) := by rw [hOp 7 (by decide)]; exact hS7v
          obtain ⟨ls1, hSs1⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { lp with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] })
            (value := .i32 (UInt32.ofNat i + UInt32.ofNat i)) (index := 18) (by dsimp only; omega)
          have hLs1 := FirTalos.Correctness.locals_lengths_of_set? hSs1; dsimp only at hLs1
          have hUs1 := FirTalos.Correctness.localUpdate_of_set? hSs1
          obtain ⟨ls2, hSs2⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls1 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] })
            (value := .i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i)))
            (index := 18) (by dsimp only; omega)
          have hLs2 := FirTalos.Correctness.locals_lengths_of_set? hSs2; dsimp only at hLs2
          have hUs2 := FirTalos.Correctness.localUpdate_of_set? hSs2
          obtain ⟨ls3, hSs3⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls2 with values := [.i32 (UInt32.ofNat (naturalLimbBytes * i))] })
            (value := .i32 (UInt32.ofNat (naturalLimbBytes * i))) (index := 18) (by dsimp only; omega)
          have hLs3 := FirTalos.Correctness.locals_lengths_of_set? hSs3; dsimp only at hLs3
          have hUs3 := FirTalos.Correctness.localUpdate_of_set? hSs3
          have hLs3_keep : ∀ m, m ≠ 18 → ls3.get m = lp.get m := fun m hm => by
            rw [hUs3.2 hm]; change ls2.get m = _; rw [hUs2.2 hm]; change ls1.get m = _; rw [hUs1.2 hm]; rfl
          have hFit1 : addr.value + 32 + 8 * k < 4294967296 := by
            unfold headerBytes naturalLimbBytes at hAddrFit; rw [hU32] at hAddrFit; omega
          have hIn1 : addr.value + 32 + 8 * k ≤ b1.mem.pages * 65536 := by
            unfold wasmPageBytes headerBytes naturalLimbBytes at hAddrIn; omega
          have hBaseNat : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i)).toNat =
              addr.value + headerBytes + naturalLimbBytes * i := by
            have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
            rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' addr.isLt,
              UInt32.toNat_ofNat_of_lt' (by rw [hB, hU32]; omega),
              UInt32.toNat_ofNat_of_lt' (by rw [hL, hU32]; omega), hB, hL]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hStore0In : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * i)).toNat + (0 : UInt32).toNat + 4 >
              (writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take i)).pages * 65536) := by
            rw [hCurPages, hBaseNat]; change ¬ (addr.value + 32 + 8 * i + 0 + 4 > _); omega
          have hStore4In : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * i)).toNat + (4 : UInt32).toNat + 4 >
              ((writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take i)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 0)
                (naturalLimbAt (x >>> y) i).toUInt32).pages * 65536) := by
            have hW32P : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
            rw [hW32P, hCurPages, hBaseNat]
            have hLe : addr.value + headerBytes + naturalLimbBytes * i + (4 : UInt32).toNat + 4 ≤
                addr.value + 32 + 8 * k := by
              unfold headerBytes naturalLimbBytes; change addr.value + 32 + 8 * i + 4 + 4 ≤ _; clear * - hiLt; omega
            exact Nat.not_lt.mpr (Nat.le_trans hLe hIn1)
          have hWrapLo : UInt32.ofNat ((naturalLimbAt (x >>> y) i).toNat % 2 ^ 32) =
              (naturalLimbAt (x >>> y) i).toUInt32 := by apply UInt32.toNat_inj.mp; simp
          have hWrapHi : UInt32.ofNat (((naturalLimbAt (x >>> y) i) >>> (32 : UInt64)).toNat % 2 ^ 32) =
              ((naturalLimbAt (x >>> y) i) >>> (32 : UInt64)).toUInt32 := by apply UInt32.toNat_inj.mp; simp
          have hLs3_7 : ls3.get 7 = some (.i32 (UInt32.ofNat addr.value)) := by
            rw [hLs3_keep 7 (by decide)]; exact hP7
          have hLs3_4 : ls3.get 4 = some (.i64 (naturalLimbAt (x >>> y) i)) := by
            rw [hLs3_keep 4 (by decide)]; exact hG4
          have hLs3_16 : ls3.get 16 = some (.i32 (UInt32.ofNat i)) := by
            rw [hLs3_keep 16 (by decide)]; exact hP16
          unfold storeShiftedLimbProg scale8Prog
          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
            show ({ lp with values := [] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat i)) from hP16,
            show ({ lp with values := [.i32 (UInt32.ofNat i)] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat i)) from hP16,
            Wasm.wp_add_cons, Wasm.wp_localSet_cons, hSs1,
            show ({ ls1 with values := [] } : Wasm.Locals).get 18 = some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUs1.1,
            show ({ ls1 with values := [.i32 (UInt32.ofNat i + UInt32.ofNat i)] } : Wasm.Locals).get 18 =
              some (.i32 (UInt32.ofNat i + UInt32.ofNat i)) from hUs1.1,
            hSs2,
            show ({ ls2 with values := [] } : Wasm.Locals).get 18 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUs2.1,
            show ({ ls2 with values := [.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))] } :
              Wasm.Locals).get 18 =
              some (.i32 ((UInt32.ofNat i + UInt32.ofNat i) + (UInt32.ofNat i + UInt32.ofNat i))) from hUs2.1,
            scale8_u32 i (by omega), hSs3,
            show ({ ls3 with values := [] } : Wasm.Locals).get 7 = some (.i32 (UInt32.ofNat addr.value)) from hLs3_7,
            Wasm.wp_const_cons,
            show ({ ls3 with values := [.i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)] } :
              Wasm.Locals).get 18 = some (.i32 (UInt32.ofNat (naturalLimbBytes * i))) from hUs3.1,
            limbAddr_comm_add,
            show ({ ls3 with values := [.i32 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i))] } :
              Wasm.Locals).get 4 = some (.i64 (naturalLimbAt (x >>> y) i)) from hLs3_4,
            Wasm.wp_wrapI64_cons, hWrapLo, Wasm.wp_store32_cons, ite_eq_right hStore0In,
            Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 from rfl, hWrapHi,
            ite_eq_right hStore4In]
          have hSuccU : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
            rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
          obtain ⟨lNext, hSNext⟩ := FirTalos.Correctness.locals_set?_exists
            (locals := { ls3 with values := [.i32 (UInt32.ofNat (i + 1))] })
            (value := .i32 (UInt32.ofNat (i + 1))) (index := 16) (by dsimp only; omega)
          have hLNext := FirTalos.Correctness.locals_lengths_of_set? hSNext; dsimp only at hLNext
          have hUNext := FirTalos.Correctness.localUpdate_of_set? hSNext
          simp only [show ({ ls3 with values := [] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat i)) from hLs3_16,
            hSuccU, hSNext, Wasm.wp_br_cons]
          have hTakeStep : (naturalLimbs (x >>> y)).take (i + 1) =
              (naturalLimbs (x >>> y)).take i ++ [naturalLimbAt (x >>> y) i] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hiLt]
            have hAtI : (naturalLimbs (x >>> y))[i]'hiLt = naturalLimbAt (x >>> y) i := by
              unfold naturalLimbAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl
            simp [hAtI]
          have hStepMem :
              ((writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take i)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 0)
                (naturalLimbAt (x >>> y) i).toUInt32).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * i) + 4)
                ((naturalLimbAt (x >>> y) i) >>> (32 : UInt64)).toUInt32 =
              writeLimbs32 hdrMem (UInt32.ofNat addr.value) 0 ((naturalLimbs (x >>> y)).take (i + 1)) := by
            rw [hTakeStep, writeLimbs32_append]
            have hTL : ((naturalLimbs (x >>> y)).take i).length = i := by simp; omega
            rw [Nat.zero_add, hTL]; simp only [writeLimbs32, UInt32.add_zero]
          refine ⟨⟨rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, i + 1, by omega, hUNext.1, ?_⟩, ?_⟩
          · change lNext.get 0 = _; rw [hUNext.2 (by decide)]; change ls3.get 0 = _; rw [hLs3_keep 0 (by decide), hOp 0 (by decide)]; exact hS0
          · change lNext.get 2 = _; rw [hUNext.2 (by decide)]; change ls3.get 2 = _; rw [hLs3_keep 2 (by decide), hOp 2 (by decide)]; exact hS2
          · change lNext.get 7 = _; rw [hUNext.2 (by decide)]; exact hLs3_7
          · change lNext.get 10 = _; rw [hUNext.2 (by decide)]; change ls3.get 10 = _; rw [hLs3_keep 10 (by decide), hOp 10 (by decide)]; exact hS10
          · change lNext.get 12 = _; rw [hUNext.2 (by decide)]; change ls3.get 12 = _; rw [hLs3_keep 12 (by decide), hOp 12 (by decide)]; exact hS12
          · change lNext.get 15 = _; rw [hUNext.2 (by decide)]; change ls3.get 15 = _; rw [hLs3_keep 15 (by decide), hOp 15 (by decide)]; exact hS15
          · rw [hStepMem]
          · simp only [μ, show ({ lNext with values := [] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat (i + 1))) from hUNext.1,
              show ({ s with values := [] } : Wasm.Locals).get 16 = some (.i32 (UInt32.ofNat i)) from hS16v,
              UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
              UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]
            omega
    · refine .oom hLarge (.inr ⟨hNone, hExceed⟩) hFull hViewOom ?_
      refine run_trap_of_wp_closed inst.base.closed hFound ?_
      refine hPrefix _ fun loc hPL hLL h0 h2 h10 h12 h15 => ?_
      by_cases hK1 : k = 1
      · have hLt64 : x >>> y < UInt64.size := (naturalLimbs_length_eq_one_iff (x >>> y)).mp hK1
        have hLimb0 : naturalLimbAt (x >>> y) 0 = UInt64.ofNat (x >>> y) := by
          apply UInt64.toNat_inj.mp
          rw [naturalLimbAt_toNat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hLt64,
            UInt64.toNat_ofNat_of_lt' hLt64]
        have hBytesEq : UInt32.ofNat (align8 (headerBytes + naturalLimbBytes * k)) =
            UInt32.ofNat (headerBytes + naturalLimbBytes) := by rw [hK1]; decide
        have hAllocOom' : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n inst.base.allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          rw [← hBytesEq]; exact hAllocOom
        have hMakeOom := makeNatural_oneLimb_oom_runs inst.base.closed inst.base.oneLimbCall inst.base.allocCall
          inst.base.makeNatAdapted inst.base.makeNatFound inst.base.oneLimbAdapted inst.base.oneLimbFound
          hLarge hLt64 hAllocOom' (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 15 = some (.i32 1) from by
            change loc.get 15 = _; rw [hK1] at h15; exact h15,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        obtain ⟨l16, hS16⟩ := FirTalos.Correctness.locals_set?_exists
          (locals := { loc with values := [.i32 0] }) (value := .i32 0) (index := 16) (by dsimp only; omega)
        have hL16 := FirTalos.Correctness.locals_lengths_of_set? hS16; dsimp only at hL16
        have hU16 := FirTalos.Correctness.localUpdate_of_set? hS16
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, List.append_assoc,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, hS16]
        refine wp_computeShiftedLimb inst.base.core hMem hRepX hYLt64 (by change 0 + y / 64 < cx; omega)
          (by omega) (by omega)
          (by rw [hU16.2 (by decide)]; exact h0) (by rw [hU16.2 (by decide)]; exact h2)
          (by rw [hU16.2 (by decide)]; exact h10) (by rw [hU16.2 (by decide)]; exact h12) hU16.1
          fun lp _ _ _ hG4 => ?_
        rw [hLimb0] at hG4
        have hWrapLo : UInt32.ofNat ((UInt64.ofNat (x >>> y)).toNat % 2 ^ 32) =
            (UInt64.ofNat (x >>> y)).toUInt32 := by apply UInt32.toNat_inj.mp; simp
        have hWrapHi : UInt32.ofNat (((UInt64.ofNat (x >>> y)) >>> (32 : UInt64)).toNat % 2 ^ 32) =
            ((UInt64.ofNat (x >>> y)) >>> (32 : UInt64)).toUInt32 := by apply UInt32.toNat_inj.mp; simp
        simp only [Wasm.wp_localGet_cons,
          show ({ lp with values := [] } : Wasm.Locals).get 4 = some (.i64 (UInt64.ofNat (x >>> y))) from hG4,
          Wasm.wp_wrapI64_cons, hWrapLo,
          show ({ lp with values := [.i32 (UInt64.ofNat (x >>> y)).toUInt32] } : Wasm.Locals).get 4 =
            some (.i64 (UInt64.ofNat (x >>> y))) from hG4,
          Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 from rfl, hWrapHi]
        exact wp_call_trap hMakeOom rfl
      · have hNe1 : UInt32.ofNat k ≠ 1 := by
          intro hEq; have h1 := congrArg UInt32.toNat hEq
          rw [UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)] at h1; exact hK1 h1
        have hBytesEq : UInt32.ofNat (align8 (headerBytes + naturalLimbBytes * k)) =
            UInt32.ofNat (headerBytes + naturalLimbBytes * k) := by
          congr 1; unfold align8 headerBytes naturalLimbBytes; omega
        have hAllocOom' : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n inst.base.allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * k))] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          rw [← hBytesEq]; exact hAllocOom
        have hBigOom := bigAllocate_oom_alloc_runs inst.base.closed inst.oomCall inst.base.allocCall
          inst.bigAllocAdapted inst.bigAllocFound hKLt hAllocOom'
          (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
          show ({ loc with values := [] } : Wasm.Locals).get 15 = some (.i32 (UInt32.ofNat k)) from h15,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
          show ({ loc with values := [.i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] } :
            Wasm.Locals).get 15 = some (.i32 (UInt32.ofNat k)) from h15]
        exact wp_call_trap hBigOom rfl

end AllocatingRefinement

/-! ## Section 4: `Operation` Proofs & Complete `HelperEntry tablePrimitives tableHostIn` Definitions -/

section Entries

open FirTalos.Linking.Joint

private theorem findFVar_bounds {α : Type} :
    ∀ (ls : List (FVarId × α)) (v : FVarId) (idx : Nat),
      FirTalos.findFVar? ls v = some idx → idx < ls.length
  | [], _, _, h => by cases h
  | (c, _) :: rest, v, idx, h => by
      unfold FirTalos.findFVar? at h
      split at h
      · cases h; simp
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        have := findFVar_bounds rest v j hj; simp; omega

private theorem findFVar_inj_of_ne {α : Type} :
    ∀ (ls : List (FVarId × α)) {u v : FVarId} {i j : Nat},
      u ≠ v → FirTalos.findFVar? ls u = some i → FirTalos.findFVar? ls v = some j → i ≠ j
  | [], _, _, _, _, _, h, _ => by cases h
  | (c, _) :: rest, u, v, i, j, hNe, hU, hV => by
      unfold FirTalos.findFVar? at hU hV
      split at hU
      · next hCu =>
        have hEqU : c.name = u.name := eq_of_beq hCu
        have hNeV : (c.name == v.name) = false := beq_false_of_ne (fun h => hNe (by cases u; cases v; congr; exact hEqU.symm.trans h))
        simp only [hNeV, Bool.false_eq_true, ↓reduceIte] at hV
        cases hU
        obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hV
        omega
      · split at hV
        · cases hV
          obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hU
          omega
        · obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.mp hU
          obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hV
          have := findFVar_inj_of_ne rest hNe hi' hj'; omega

private theorem findFVar_mem_prefix_eq {α β γ : Type} :
    ∀ (l1 : List (FVarId × α)) (l2 : List (FVarId × γ)) (m1 : List (FVarId × β)) (v : FVarId) (idx : Nat),
      l1.map (·.1) = m1.map (·.1) ++ l2.map (·.1) →
      (∀ e ∈ m1, e.1 ≠ v) →
      FirTalos.findFVar? l1 v = some idx →
      m1.length ≤ idx
  | l1, l2, [], v, idx, _, _, _ => Nat.zero_le idx
  | [], _, _ :: _, _, _, hM, _, _ => by simp at hM
  | (c, _) :: ys, l2, x :: xs, v, idx, hM, hNo, hFind => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hM
      obtain ⟨hHead, hTail⟩ := hM
      unfold FirTalos.findFVar? at hFind
      have hNe : (c.name == v.name) = false := beq_false_of_ne (fun h =>
        hNo x (by simp) (by cases c; cases v; dsimp only at h; subst h; exact hHead.symm))
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hFind
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hFind
      have hSub := findFVar_mem_prefix_eq ys l2 xs v j hTail (fun e he => hNo e (by simp [he])) hj
      simp only [List.length_cons]; omega

private theorem same_import_target_local {m : FwModule} {l : Nat} {a b : CallTarget}
    (h1 : FirTalos.findImportTarget? m a = some l) (h2 : FirTalos.findImportTarget? m b = some l) : a = b := by
  have hAt : ∀ t, FirTalos.findImportTarget? m t = some l →
      ∃ lt : l < m.imports.size, match t with
        | .runtime op => m.imports[l].operation? == some op
        | .declaration nm => m.imports[l].declaration? == some nm := fun t ht => by
    cases t with
    | runtime op =>
      obtain ⟨lt, hm, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by simpa [FirTalos.findImportTarget?] using ht)
      exact ⟨lt, hm⟩
    | declaration nm =>
      obtain ⟨lt, hm, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by simpa [FirTalos.findImportTarget?] using ht)
      exact ⟨lt, hm⟩
  obtain ⟨lt, hm1⟩ := hAt a h1
  obtain ⟨_, hm2⟩ := hAt b h2
  cases a <;> cases b <;> cases hK : m.imports[l].key <;>
    simp [Fir.Wasm.Import.operation?, Fir.Wasm.Import.declaration?, hK] at hm1 hm2
  · rw [← hm1, ← hm2]
  · rw [← hm1, ← hm2]

private theorem target_of_external_slot {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {before : FwModule} {c : Linker.Code} {ρ : Nat → Nat}
    {srcImp : Fir.Wasm.Import} {nm : Name} {j l : Nat} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (base : before.imports = (prepare art.source).imports)
    (found : art.source.imports[l]? = some srcImp)
    (hKey : srcImp.key = .external nm)
    (hCode : (Linker.table before art.linked c ρ).code j l q) :
    ∃ (f gf : FwFunction) (L : FirTalos.LabelContext),
      before.functions[j - before.imports.size]? = some f ∧
      gf ∈ art.linked.functions ∧
      Linker.Placed c ρ f gf ∧
      (.declaration nm) ∈ Linker.targets f.body ∧
      FirTalos.instructions art.linked gf L (Linker.regl ρ (c (.declaration nm))) = .ok q := by
  obtain ⟨f, gf, t, L, atF, memG, placed, targetAt, inT, hIns⟩ := hCode
  have extAt : FirTalos.findImportTarget? before (.declaration nm) = some l := by
    have prepAt := compiled_prepared_external_import_index compiled found hKey
    unfold FirTalos.findImportTarget? at prepAt ⊢
    rw [base]; exact prepAt
  have hTeq : t = .declaration nm := by
    cases t with
    | runtime op =>
      have := same_import_target_local extAt (by simpa [FirTalos.callIndex?] using targetAt)
      cases this
    | declaration other =>
      simp only [FirTalos.callIndex?] at targetAt
      cases h : FirTalos.findImportTarget? before (.declaration other) with
      | some idx =>
        have hEq : idx = l := by simpa [h] using targetAt
        subst hEq; exact (same_import_target_local extAt h).symm
      | none =>
        have hFn : FirTalos.findFunctionTarget? before other = some l := by simpa [h] using targetAt
        rw [FirTalos.findFunctionTarget?] at hFn
        obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hFn
        obtain ⟨lt, _, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by simpa [FirTalos.findImportTarget?] using extAt)
        omega
  subst hTeq
  exact ⟨f, gf, L, atF, memG, placed, inT, hIns⟩

private theorem find?_func_of_mem_valid {m : FwModule} {g : FwFunction}
    (valid : Fir.Wasm.validateModule m = .ok ()) (mem : g ∈ m.functions) :
    m.functions.find? (·.name == g.name) = some g := by
  have hNodup : (m.functions.toList.map (·.name)).Nodup :=
    (List.nodup_append.mp (FirTalos.Renaming.valid_names valid).2.1).2.1
  obtain ⟨idx, hLt, hAt⟩ := Array.mem_iff_getElem.mp mem
  rw [Array.find?_eq_some_iff_getElem]
  refine ⟨by simp, idx, hLt, hAt, fun k hk => ?_⟩
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro hEqNm
  have hN1 : (m.functions.toList.map (·.name))[k]'(by simp; omega) = g.name := by
    simp [hEqNm]
  have hN2 : (m.functions.toList.map (·.name))[idx]'(by simp; omega) = g.name := by
    simp [hAt]
  have := (List.Nodup.getElem_inj_iff hNodup).mp (hN1.trans hN2.symm)
  omega

/-! ### 4a. Out-of-line unary `Operation` (`Nat.log2`) and binary `Operation` (`Nat.lor`) -/

private theorem operation_log2 {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l log2Idx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {log2Actual : FwFunction} {log2Fn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.log2)
    (hOne : OneObject mod ``Nat.log2)
    (inst : Log2CoreInstalled art.linked (translated art.linked rows) g)
    (hSame : Same ResidentNatShift.log2Function log2Actual)
    (hAdapt : FirTalos.function art.linked log2Actual = .ok log2Fn)
    (hFound : (translated art.linked rows).funcs[log2Idx]? = some log2Fn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l [.call log2Idx] := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natUnary_external_host site hOrig hAt hKey hOne
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · -- `returns`
    intro a a' b s s' t fuel rel more run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCapOrCut⟩ := hReturns rel inv
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨u0, x, e, hArgs, hRep0, _, hSilent, hOutcome⟩ :=
          unpack_natUnary_return site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn1 Nat.log2))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hOne) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 1
        have hVals : s.values = .i32 u0 :: tail := by
          have hTake : s.values.take 1 = [.i32 u0] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 1 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 u0 :: tail := by rw [more.values, hVals]
        have hRef := log2_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRep0 (tail := tail)
        cases hRef with
        | immediate hFits hRun =>
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq] at hRan
            let resW := Word32.encodeImmediate x.log2 hFits
            refine .inl ⟨b, { t with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate x.log2 hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.cons_append, List.nil_append] at hRan; rw [← hTvals] at hRan
              exact walk_call_alloc hClosed emitted hRan
          · omega
        | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
          rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
          · omega
          · cases hHostW.symm.trans hHost'
            obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq] at hRan
            refine .inl ⟨b', { t with values := .i32 (UInt32.ofNat addrW.value) :: tail },
              store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat addrW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.cons_append, List.nil_append] at hRan; rw [← hTvals] at hRan
              exact walk_call_alloc hClosed emitted hRan
        | oom hLarge hNoRoom _ hViewOom hTrap =>
          rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
          · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
          · obtain ⟨N, hTrap⟩ := hTrap
            have hT := hTrap N (Nat.le_refl _)
            simp only [List.cons_append, List.nil_append] at hT
            rw [hWordEq, ← hTvals] at hT
            exact .inr fun rest frames => exhausts_call_trap emitted hT hCut hViewOom
  · -- `traps`
    intro a a' b s t fuel msg rel more run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCut⟩ := hTraps rel inv ended
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨u0, x, hArgs, hRep0, _, hLarge, err, hAlErr⟩ :=
          unpack_natUnary_trap site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn1 Nat.log2))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hOne) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        let tail := s.values.drop 1
        have hVals : s.values = .i32 u0 :: tail := by
          have hTake : s.values.take 1 = [.i32 u0] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 1 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 u0 :: tail := by rw [more.values, hVals]
        have hRef := log2_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRep0 (tail := tail)
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          simp only [List.cons_append, List.nil_append] at hT
          rw [hWordEq, ← hTvals] at hT
          intro rest frames
          exact exhausts_call_trap emitted hT hCut hViewOom

private theorem operation_lor {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l lorIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {lorActual : FwFunction} {lorFn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.lor)
    (hTwo : TwoObjects mod ``Nat.lor)
    (inst : BitwiseCoreInstalled art.linked (translated art.linked rows) g)
    (hSame : Same ResidentNatArithmetic.lorFunction lorActual)
    (hAdapt : FirTalos.function art.linked lorActual = .ok lorFn)
    (hFound : (translated art.linked rows).funcs[lorIdx]? = some lorFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l [.call lorIdx] := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCapOrCut⟩ := hReturns rel inv
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, hSilent, hOutcome⟩ :=
          unpack_natPair_return site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· ||| ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := lor_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepL hRepR hBlkL hBlkR (tail := tail)
        cases hRef with
        | immediate hFits hRun =>
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq, hWordEq] at hRan
            let resW := Word32.encodeImmediate (x ||| y) hFits
            refine .inl ⟨b, { t with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x ||| y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.cons_append, List.nil_append] at hRan; rw [← hTvals] at hRan
              exact walk_call_alloc hClosed emitted hRan
          · omega
        | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
          rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
          · omega
          · cases hHostW.symm.trans hHost'
            obtain ⟨N, hRun⟩ := hRun
            obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
            rw [hBOut, hOut', hWordEq, hWordEq] at hRan
            refine .inl ⟨b', { t with values := .i32 (UInt32.ofNat addrW.value) :: tail },
              store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat addrW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail]
              rw [hTakeOut]; exact more.withValues _
            · simp only [List.cons_append, List.nil_append] at hRan; rw [← hTvals] at hRan
              exact walk_call_alloc hClosed emitted hRan
        | oom hLarge hNoRoom _ hViewOom hTrap =>
          rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
          · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
          · obtain ⟨N, hTrap⟩ := hTrap
            have hT := hTrap N (Nat.le_refl _)
            simp only [List.cons_append, List.nil_append] at hT
            rw [hWordEq, hWordEq, ← hTvals] at hT
            exact .inr fun rest frames => exhausts_call_trap emitted hT hCut hViewOom
  · intro a a' b s t fuel msg rel more run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCut⟩ := hTraps rel inv ended
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· ||| ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hRef := lor_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepL hRepR hBlkL hBlkR (tail := tail)
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          simp only [List.cons_append, List.nil_append] at hT
          rw [hWordEq, hWordEq, ← hTvals] at hT
          intro rest frames
          exact exhausts_call_trap emitted hT hCut hViewOom

/-! ### 4b. Inline-cold `Operation` for `Nat.land` -/

private def landCallSiteProgram (i leftIdx rightIdx resIdx : Nat) : Wasm.Program :=
  [ .localSet rightIdx,
    .localSet leftIdx,
    .localGet leftIdx, .const 1, .and,
    .localGet rightIdx, .const 1, .and,
    .and,
    .iff 0 0
      [ .localGet leftIdx, .localGet rightIdx, .and, .extendUI32, .wrapI64, .localSet resIdx ]
      [ .localGet leftIdx, .localGet rightIdx, .call i, .localSet resIdx ],
    .localGet resIdx ]

private theorem instructions_landCallSite_decode {out : FwModule}
    {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L landCallSiteRewrite.body = .ok q) :
    ∃ leftIdx rightIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) landInlineResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration ResidentNatArithmetic.landFunction.name) = some i ∧
      leftIdx ≠ rightIdx ∧
      q = landCallSiteProgram i leftIdx rightIdx resIdx := by
  unfold landCallSiteRewrite binaryPrefix binaryImmediateTest retypeTaggedWord binaryFallback at hCode
  simp only [List.cons_append, List.nil_append] at hCode
  obtain ⟨j1, q1, h1, hCode1, rfl⟩ := Linker.instructions_cons hCode
  obtain ⟨j2, q2, h2, hCode2, rfl⟩ := Linker.instructions_cons hCode1
  obtain ⟨j3, q3, h3, hCode3, rfl⟩ := Linker.instructions_cons hCode2
  obtain ⟨j4, q4, h4, hCode4, rfl⟩ := Linker.instructions_cons hCode3
  obtain ⟨j5, q5, h5, hCode5, rfl⟩ := Linker.instructions_cons hCode4
  obtain ⟨j6, q6, h6, hCode6, rfl⟩ := Linker.instructions_cons hCode5
  obtain ⟨j7, q7, h7, hCode7, rfl⟩ := Linker.instructions_cons hCode6
  obtain ⟨j8, q8, h8, hCode8, rfl⟩ := Linker.instructions_cons hCode7
  obtain ⟨j9, q9, h9, hCode9, rfl⟩ := Linker.instructions_cons hCode8
  obtain ⟨jIf, q10, hIf, hCode10, rfl⟩ := Linker.instructions_cons hCode9
  obtain ⟨jLast, q11, hLast, hNil, rfl⟩ := Linker.instructions_cons hCode10
  rw [FirTalos.instructions] at hNil; cases hNil
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightLocal with
  | none => rw [hR] at h1; cases h1
  | some rightIdx =>
  rw [hR] at h1; cases h1
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftLocal with
  | none => rw [hL] at h2; cases h2
  | some leftIdx =>
  rw [hL] at h2; cases h2
  rw [FirTalos.instruction] at h3; dsimp only at h3; rw [hL] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; dsimp only at h6; rw [hR] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  change FirTalos.instruction out g L (.localGet landInlineResultLocal) = .ok jLast at hLast
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) landInlineResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  obtain ⟨t1, tq1, ht1, hT1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, tq2, ht2, hT2, rfl⟩ := Linker.instructions_cons hT1
  obtain ⟨t3, tq3, ht3, hT3, rfl⟩ := Linker.instructions_cons hT2
  obtain ⟨t4, tq4, ht4, hT4, rfl⟩ := Linker.instructions_cons hT3
  obtain ⟨t5, tq5, ht5, hT5, rfl⟩ := Linker.instructions_cons hT4
  obtain ⟨t6, tq6, ht6, hTNil, rfl⟩ := Linker.instructions_cons hT5
  rw [FirTalos.instructions] at hTNil; cases hTNil
  rw [FirTalos.instruction] at ht1; dsimp only at ht1; rw [hL] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; dsimp only at ht2; rw [hR] at ht2; cases ht2
  rw [FirTalos.instruction] at ht3; cases ht3
  rw [FirTalos.instruction] at ht4; cases ht4
  rw [FirTalos.instruction] at ht5; cases ht5
  change FirTalos.instruction out g (none :: L) (.localSet landInlineResultLocal) = .ok t6 at ht6
  rw [FirTalos.instruction] at ht6; dsimp only at ht6; rw [hRes] at ht6; cases ht6
  obtain ⟨e1, eq1, he1, hE1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, eq2, he2, hE2, rfl⟩ := Linker.instructions_cons hE1
  obtain ⟨e3, eq3, he3, hE3, rfl⟩ := Linker.instructions_cons hE2
  obtain ⟨e4, eq4, he4, hENil, rfl⟩ := Linker.instructions_cons hE3
  rw [FirTalos.instructions] at hENil; cases hENil
  rw [FirTalos.instruction] at he1; dsimp only at he1; rw [hL] at he1; cases he1
  rw [FirTalos.instruction] at he2; dsimp only at he2; rw [hR] at he2; cases he2
  change FirTalos.instruction out g (none :: L) (.call (.declaration ResidentNatArithmetic.landFunction.name)) = .ok e3 at he3
  rw [FirTalos.instruction] at he3
  cases hCall : FirTalos.callIndex? out (.declaration ResidentNatArithmetic.landFunction.name) with
  | none => rw [hCall] at he3; cases he3
  | some i =>
  rw [hCall] at he3; cases he3
  change FirTalos.instruction out g (none :: L) (.localSet landInlineResultLocal) = .ok e4 at he4
  rw [FirTalos.instruction] at he4; dsimp only at he4; rw [hRes] at he4; cases he4
  exact ⟨leftIdx, rightIdx, resIdx, i, rfl, rfl, rfl, rfl,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hL hR, rfl⟩

private theorem immediate_and_encode {x y : Nat}
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (hxy : x &&& y ≤ maxImmediatePayload) :
    UInt32.ofNat (Word32.encodeImmediate y hy).value &&&
      UInt32.ofNat (Word32.encodeImmediate x hx).value =
    UInt32.ofNat (Word32.encodeImmediate (x &&& y) hxy).value := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and,
    UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate y hy).isLt,
    UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate x hx).isLt,
    UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate (x &&& y) hxy).isLt]
  simp only [Word32.encodeImmediate]
  rw [Nat.and_comm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have hBit : ∀ n : Nat, (n * 2 + 1).testBit (i + 1) = n.testBit i := fun n => by
      have hEq : n * 2 + 1 = 2 ^ 1 * n + 1 := by omega
      rw [hEq, Nat.testBit_two_pow_mul_add n (by decide : 1 < 2 ^ 1) (i + 1)]
      simp
    rw [hBit x, hBit y, hBit (x &&& y), Nat.testBit_and]

private theorem operation_land_inline {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l landIdx leftIdx rightIdx resIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {landActual : FwFunction} {landFn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.land)
    (hTwo : TwoObjects mod ``Nat.land)
    (inst : BitwiseCoreInstalled art.linked (translated art.linked rows) g)
    (hSame : Same ResidentNatArithmetic.landFunction landActual)
    (hAdapt : FirTalos.function art.linked landActual = .ok landFn)
    (hFound : (translated art.linked rows).funcs[landIdx]? = some landFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hNeLR : leftIdx ≠ rightIdx) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l
      (landCallSiteProgram landIdx leftIdx rightIdx resIdx) := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCapOrCut⟩ := hReturns rel inv
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, hSilent, hOutcome⟩ :=
          unpack_natPair_return site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· &&& ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) := (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
            {target : StructuredWasmState Unit},
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .localGet rightIdx, .and, .extendUI32, .wrapI64, .localSet resIdx ]
                  [ .localGet leftIdx, .localGet rightIdx, .call landIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ target →
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running t (landCallSiteProgram landIdx leftIdx rightIdx resIdx ++ rest), frames⟩ target := by
          intro b' rest frames target hRest
          unfold landCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hFitsAnd : x &&& y ≤ maxImmediatePayload := Nat.le_trans Nat.and_le_left hFitsL
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · let resW := Word32.encodeImmediate (x &&& y) hFitsAnd
            have hAndEq : uR &&& uL = UInt32.ofNat resW.value := by
              rw [← hWordEq uL, ← hWordEq uR, hWL, hWR]
              exact immediate_and_encode hFitsL hFitsR hFitsAnd
            have hWrapId : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat resW.value).toNat).toNat % 2 ^ 32) =
                UInt32.ofNat resW.value := by
              apply UInt32.toNat_inj.mp
              have hLt := (UInt32.ofNat resW.value).toNat_lt
              rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hLt (by decide)),
                Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' hLt]
            obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
              hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
            refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x &&& y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact hMoreRes.withValues _
            · refine hPrefixWalk ?_
              refine walk_before_step (.enterIffThen hBoth) rfl ?_
              simp only [List.drop_zero]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [hAndEq]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              dsimp only; rw [hWrapId]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
              refine walk_before_step .leaveLabel rfl ?_
              simp only [List.take_zero, List.nil_append]
              exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
          · omega
        · have hRef := land_allocating_refines store.allocating inst hSame hAdapt hFound
            rel hMemRel hRepL hRepR hBlkL hBlkR (tail := tail)
          have hWrapElse : ∀ {b' : Store Unit} {wOut : Word32} {tRes : Wasm.Locals},
              t2.set? resIdx (.i32 (UInt32.ofNat wOut.value)) = some tRes →
              tRes.get resIdx = some (.i32 (UInt32.ofNat wOut.value)) →
              ∀ rest frames,
                (∀ rest0 frames0,
                  Walk n (Quiet view (Binary.Endless.callDepth frames0) b')
                    (Quiet view (Binary.Endless.callDepth frames0) b)
                    ⟨b, .running { t2 with values := tail }
                      ([.localGet leftIdx, .localGet rightIdx, .call landIdx, .localSet resIdx] ++ rest0), frames0⟩
                    ⟨b', .running { tRes with values := tail } rest0, frames0⟩) →
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (landCallSiteProgram landIdx leftIdx rightIdx resIdx ++ rest), frames⟩
                  ⟨b', .running { tRes with values := .i32 (UInt32.ofNat wOut.value) :: tail } rest, frames⟩ := by
            intro b' wOut tRes _ hGetRes rest frames hCallW
            refine hPrefixWalk ?_
            have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.not_not.mp hBoth
            rw [hZero]
            refine walk_before_step .enterIffElse rfl ?_
            simp only [List.drop_zero]
            have hBodyW := hCallW [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
            simp only [List.append_nil] at hBodyW
            have hDepth : Binary.Endless.callDepth (.label 0 tail (.localGet resIdx :: rest) :: frames) =
                Binary.Endless.callDepth frames := rfl
            rw [hDepth] at hBodyW
            refine walk_trans_after hBodyW (.inr rfl) ?_
            refine walk_after_step .leaveLabel rfl ?_
            simp only [List.take_zero, List.nil_append]
            exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              let resW := Word32.encodeImmediate (x &&& y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x &&& y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
            · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
              · omega
              · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
            · obtain ⟨N, hTrap⟩ := hTrap
              have hT := hTrap N (Nat.le_refl _)
              rw [hWordEq, hWordEq] at hT
              refine .inr fun rest frames => ?_
              unfold landCallSiteProgram; simp only [List.cons_append, List.nil_append]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.not_not.mp hBoth
              rw [hZero]
              refine exhausts_step .enterIffElse ?_
              simp only [List.drop_zero]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
              exact exhausts_call_trap (s := { t2 with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom
  · -- `traps`
    intro a a' b s t fuel msg rel more run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCut⟩ := hTraps rel inv ended
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· &&& ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        have hNotBoth : ((1 &&& uR) &&& (1 &&& uL)) = 0 := by
          by_contra hBoth
          obtain ⟨hFitsL, _⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          have : x &&& y ≤ maxImmediatePayload := Nat.le_trans Nat.and_le_left hFitsL
          omega
        have hRef := land_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepL hRepR hBlkL hBlkR (tail := tail)
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          rw [hWordEq, hWordEq] at hT
          obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
          obtain ⟨t2, hSetL, hGetL, hOtherL, _⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
          have hGetR : t2.get rightIdx = some (.i32 uR) := (hOtherL rightIdx hNeLR.symm).trans hGetR1
          have hSetL' := setWith_values (.i32 uL :: tail) hSetL
          intro rest frames
          unfold landCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [hNotBoth]
          refine exhausts_step .enterIffElse ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          exact exhausts_call_trap (s := { t2 with values := .i32 uR :: .i32 uL :: tail }) emitted hT hCut hViewOom

/-! ### 4c. Inline-cold `Operation` for `Nat.shiftRight` -/

private def shiftRightCallSiteProgram (i valIdx cntParamIdx cntIdx resIdx : Nat) : Wasm.Program :=
  [ .localSet cntParamIdx,
    .localSet valIdx,
    .localGet valIdx, .const 1, .and,
    .localGet cntParamIdx, .const 1, .and,
    .and,
    .iff 0 0
      [ .localGet cntParamIdx, .const 1, .shrU, .localSet cntIdx,
        .localGet cntIdx, .const 32, .ltU,
        .iff 0 0
          [ .localGet valIdx, .const 1, .shrU, .localGet cntIdx, .shrU,
            .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64, .localSet resIdx ]
          [ .const 1, .localSet resIdx ] ]
      [ .localGet valIdx, .localGet cntParamIdx, .call i, .localSet resIdx ],
    .localGet resIdx ]

private theorem instructions_shiftRightCallSite_decode {out : FwModule}
    {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L shiftRightCallSiteRewrite.body = .ok q) :
    ∃ valIdx cntParamIdx cntIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineValueLocal = some valIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineCountParamLocal = some cntParamIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineCountLocal = some cntIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) shiftRightInlineResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration ResidentNatShift.function.name) = some i ∧
      valIdx ≠ cntParamIdx ∧ cntIdx ≠ valIdx ∧
      q = shiftRightCallSiteProgram i valIdx cntParamIdx cntIdx resIdx := by
  unfold shiftRightCallSiteRewrite boxImmediateRaw at hCode
  simp only [List.cons_append, List.nil_append] at hCode
  obtain ⟨j1, q1, h1, hCode1, rfl⟩ := Linker.instructions_cons hCode
  obtain ⟨j2, q2, h2, hCode2, rfl⟩ := Linker.instructions_cons hCode1
  obtain ⟨j3, q3, h3, hCode3, rfl⟩ := Linker.instructions_cons hCode2
  obtain ⟨j4, q4, h4, hCode4, rfl⟩ := Linker.instructions_cons hCode3
  obtain ⟨j5, q5, h5, hCode5, rfl⟩ := Linker.instructions_cons hCode4
  obtain ⟨j6, q6, h6, hCode6, rfl⟩ := Linker.instructions_cons hCode5
  obtain ⟨j7, q7, h7, hCode7, rfl⟩ := Linker.instructions_cons hCode6
  obtain ⟨j8, q8, h8, hCode8, rfl⟩ := Linker.instructions_cons hCode7
  obtain ⟨j9, q9, h9, hCode9, rfl⟩ := Linker.instructions_cons hCode8
  obtain ⟨jIf, q10, hIf, hCode10, rfl⟩ := Linker.instructions_cons hCode9
  obtain ⟨jLast, q11, hLast, hNil, rfl⟩ := Linker.instructions_cons hCode10
  rw [FirTalos.instructions] at hNil; cases hNil
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hC : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineCountParamLocal with
  | none => rw [hC] at h1; cases h1
  | some cntParamIdx =>
  rw [hC] at h1; cases h1
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hV : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineValueLocal with
  | none => rw [hV] at h2; cases h2
  | some valIdx =>
  rw [hV] at h2; cases h2
  rw [FirTalos.instruction] at h3; dsimp only at h3; rw [hV] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; dsimp only at h6; rw [hC] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  change FirTalos.instruction out g L (.localGet shiftRightInlineResultLocal) = .ok jLast at hLast
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) shiftRightInlineResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  obtain ⟨e1, eq1, he1, hE1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, eq2, he2, hE2, rfl⟩ := Linker.instructions_cons hE1
  obtain ⟨e3, eq3, he3, hE3, rfl⟩ := Linker.instructions_cons hE2
  obtain ⟨e4, eq4, he4, hENil, rfl⟩ := Linker.instructions_cons hE3
  rw [FirTalos.instructions] at hENil; cases hENil
  rw [FirTalos.instruction] at he1; dsimp only at he1; rw [hV] at he1; cases he1
  rw [FirTalos.instruction] at he2; dsimp only at he2; rw [hC] at he2; cases he2
  change FirTalos.instruction out g (none :: L) (.call (.declaration ResidentNatShift.function.name)) = .ok e3 at he3
  rw [FirTalos.instruction] at he3
  cases hCall : FirTalos.callIndex? out (.declaration ResidentNatShift.function.name) with
  | none => rw [hCall] at he3; cases he3
  | some i =>
  rw [hCall] at he3; cases he3
  change FirTalos.instruction out g (none :: L) (.localSet shiftRightInlineResultLocal) = .ok e4 at he4
  rw [FirTalos.instruction] at he4; dsimp only at he4; rw [hRes] at he4; cases he4
  obtain ⟨t1, tq1, ht1, hT1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, tq2, ht2, hT2, rfl⟩ := Linker.instructions_cons hT1
  obtain ⟨t3, tq3, ht3, hT3, rfl⟩ := Linker.instructions_cons hT2
  obtain ⟨t4, tq4, ht4, hT4, rfl⟩ := Linker.instructions_cons hT3
  obtain ⟨t5, tq5, ht5, hT5, rfl⟩ := Linker.instructions_cons hT4
  obtain ⟨t6, tq6, ht6, hT6, rfl⟩ := Linker.instructions_cons hT5
  obtain ⟨t7, tq7, ht7, hT7, rfl⟩ := Linker.instructions_cons hT6
  obtain ⟨t8, tq8, ht8, hTNil, rfl⟩ := Linker.instructions_cons hT7
  rw [FirTalos.instructions] at hTNil; cases hTNil
  rw [FirTalos.instruction] at ht1; dsimp only at ht1; rw [hC] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; cases ht2
  rw [FirTalos.instruction] at ht3; cases ht3
  rw [FirTalos.instruction] at ht4; dsimp only at ht4
  cases hCnt : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineCountLocal with
  | none => rw [hCnt] at ht4; cases ht4
  | some cntIdx =>
  rw [hCnt] at ht4; cases ht4
  rw [FirTalos.instruction] at ht5; dsimp only at ht5; rw [hCnt] at ht5; cases ht5
  rw [FirTalos.instruction] at ht6; cases ht6
  rw [FirTalos.instruction] at ht7; cases ht7
  rw [FirTalos.instruction] at ht8
  obtain ⟨itP, hIt, ht8⟩ := Linker.bind_ok ht8
  obtain ⟨ieP, hIe, ht8⟩ := Linker.bind_ok ht8
  cases ht8
  obtain ⟨a1, aq1, ha1, hA1, rfl⟩ := Linker.instructions_cons hIt
  obtain ⟨a2, aq2, ha2, hA2, rfl⟩ := Linker.instructions_cons hA1
  obtain ⟨a3, aq3, ha3, hA3, rfl⟩ := Linker.instructions_cons hA2
  obtain ⟨a4, aq4, ha4, hA4, rfl⟩ := Linker.instructions_cons hA3
  obtain ⟨a5, aq5, ha5, hA5, rfl⟩ := Linker.instructions_cons hA4
  obtain ⟨a6, aq6, ha6, hA6, rfl⟩ := Linker.instructions_cons hA5
  obtain ⟨a7, aq7, ha7, hA7, rfl⟩ := Linker.instructions_cons hA6
  obtain ⟨a8, aq8, ha8, hA8, rfl⟩ := Linker.instructions_cons hA7
  obtain ⟨a9, aq9, ha9, hA9, rfl⟩ := Linker.instructions_cons hA8
  obtain ⟨a10, aq10, ha10, hA10, rfl⟩ := Linker.instructions_cons hA9
  obtain ⟨a11, aq11, ha11, hA11, rfl⟩ := Linker.instructions_cons hA10
  obtain ⟨a12, aq12, ha12, hANil, rfl⟩ := Linker.instructions_cons hA11
  rw [FirTalos.instructions] at hANil; cases hANil
  rw [FirTalos.instruction] at ha1; dsimp only at ha1; rw [hV] at ha1; cases ha1
  rw [FirTalos.instruction] at ha2; cases ha2
  rw [FirTalos.instruction] at ha3; cases ha3
  rw [FirTalos.instruction] at ha4; dsimp only at ha4; rw [hCnt] at ha4; cases ha4
  rw [FirTalos.instruction] at ha5; cases ha5
  rw [FirTalos.instruction] at ha6; cases ha6
  rw [FirTalos.instruction] at ha7; cases ha7
  rw [FirTalos.instruction] at ha8; cases ha8
  rw [FirTalos.instruction] at ha9; cases ha9
  rw [FirTalos.instruction] at ha10; cases ha10
  rw [FirTalos.instruction] at ha11; cases ha11
  change FirTalos.instruction out g (none :: none :: L) (.localSet shiftRightInlineResultLocal) = .ok a12 at ha12
  rw [FirTalos.instruction] at ha12; dsimp only at ha12; rw [hRes] at ha12; cases ha12
  obtain ⟨b1, bq1, hb1, hB1, rfl⟩ := Linker.instructions_cons hIe
  obtain ⟨b2, bq2, hb2, hBNil, rfl⟩ := Linker.instructions_cons hB1
  rw [FirTalos.instructions] at hBNil; cases hBNil
  rw [FirTalos.instruction] at hb1; cases hb1
  change FirTalos.instruction out g (none :: none :: L) (.localSet shiftRightInlineResultLocal) = .ok b2 at hb2
  rw [FirTalos.instruction] at hb2; dsimp only at hb2; rw [hRes] at hb2; cases hb2
  exact ⟨valIdx, cntParamIdx, cntIdx, resIdx, i, rfl, rfl, rfl, rfl, rfl,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hV hC,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hCnt hV, rfl⟩

private theorem boxImmediate_u32_eq {v : Nat} (hv : v ≤ maxImmediatePayload) :
    UInt32.ofNat (((UInt64.ofNat (UInt32.ofNat v).toNat <<< (1 : UInt64)) ||| (1 : UInt64)).toNat % 2 ^ 32) =
      UInt32.ofNat (Word32.encodeImmediate v hv).value := by
  have hVLt : v < 2 ^ 31 := by unfold maxImmediatePayload at hv; omega
  have hU32 : UInt32.size = 2 ^ 32 := rfl
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat_of_lt' (by omega : v < UInt32.size),
    UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat_of_lt' (by rw [hU64]; omega : v < UInt64.size),
    show (1 : UInt64).toNat % 64 = 1 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : v * 2 ^ 1 < 2 ^ 64)]
  have hOr : (v * 2 ^ 1 ||| 1) = v * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have h1 : (v * 2 ^ 1).testBit (i + 1) = v.testBit i := by
        rw [Nat.testBit_mul_two_pow]; simp
      have h2 : (v * 2 + 1).testBit (i + 1) = v.testBit i := by
        have hEq : v * 2 + 1 = 2 ^ 1 * v + 1 := by omega
        rw [hEq, Nat.testBit_two_pow_mul_add v (by decide : 1 < 2 ^ 1) (i + 1)]; simp
      have h3 : (1 : Nat).testBit (i + 1) = false := Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (i + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
      rw [h1, h2, h3, Bool.or_false]
  rw [hOr, Nat.mod_eq_of_lt (by omega : v * 2 + 1 < 2 ^ 32),
    UInt32.toNat_ofNat_of_lt' (by rw [hU32]; omega),
    UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate v hv).isLt]
  rfl

private theorem operation_shiftRight_inline {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {l srIdx valIdx cntParamIdx cntIdx resIdx : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    {z : Shape} {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    {srActual : FwFunction} {srFn : Wasm.Function}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (hOrig : hosted.symbolic.imports[l]? = some row)
    (hAt : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hKey : row.key = .external ``Nat.shiftRight)
    (hTwo : TwoObjects mod ``Nat.shiftRight)
    (inst : BitwiseCoreInstalled art.linked (translated art.linked rows) g)
    (hSame : Same ResidentNatShift.function srActual)
    (hAdapt : FirTalos.function art.linked srActual = .ok srFn)
    (hFound : (translated art.linked rows).funcs[srIdx]? = some srFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends)
    (hValLo : z.own ≤ valIdx) (hValHi : valIdx < z.own + z.extra)
    (hCntPLo : z.own ≤ cntParamIdx) (hCntPHi : cntParamIdx < z.own + z.extra)
    (hCntLo : z.own ≤ cntIdx) (hCntHi : cntIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hNeVC : valIdx ≠ cntParamIdx) (hNeCV : cntIdx ≠ valIdx) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l
      (shiftRightCallSiteProgram srIdx valIdx cntParamIdx cntIdx resIdx) := by
  set n := translated art.linked rows
  set start := linkedReportFinish art.linked
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have emitted : FirTalos.ExecSteps.Emitted n := translated_emitted site.bytes
  obtain ⟨op, hHostAt, hOpName, hNotPanic, hParams, hParamsLen, hResultsLen⟩ :=
    natPair_external_host site hOrig hAt hKey hTwo
  obtain ⟨hf', hAt', hReturns, hTraps⟩ := mode.row hHostAt
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCapOrCut⟩ := hReturns rel inv
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uX, uY, x, y, e, hArgs, hRepX, hRepY, hBlkX, _, hSilent, hOutcome⟩ :=
          unpack_natPair_return site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· >>> ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uY :: .i32 uX :: tail := by
          have hTake : s.values.take 2 = [.i32 uY, .i32 uX] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uY :: .i32 uX :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetC, hGetC1, _, hMore1⟩ := more.setExtra (v := .i32 uY) hCntPLo hCntPHi
        obtain ⟨t2, hSetV, hGetV, hOtherV, hMore2⟩ := hMore1.setExtra (v := .i32 uX) hValLo hValHi
        have hGetC : t2.get cntParamIdx = some (.i32 uY) := (hOtherV cntParamIdx hNeVC.symm).trans hGetC1
        have hSetV' := setWith_values (.i32 uX :: tail) hSetV
        have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
            {target : StructuredWasmState Unit},
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running { t2 with values := .i32 ((1 &&& uY) &&& (1 &&& uX)) :: tail }
                ([.iff 0 0
                  [ .localGet cntParamIdx, .const 1, .shrU, .localSet cntIdx,
                    .localGet cntIdx, .const 32, .ltU,
                    .iff 0 0
                      [ .localGet valIdx, .const 1, .shrU, .localGet cntIdx, .shrU,
                        .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64, .localSet resIdx ]
                      [ .const 1, .localSet resIdx ] ]
                  [ .localGet valIdx, .localGet cntParamIdx, .call srIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ target →
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running t (shiftRightCallSiteProgram srIdx valIdx cntParamIdx cntIdx resIdx ++ rest), frames⟩ target := by
          intro b' rest frames target hRest
          unfold shiftRightCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetC])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetV'])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetV])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uX) :: tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
        by_cases hBoth : ((1 &&& uY) &&& (1 &&& uX)) ≠ 0
        · obtain ⟨hFitsX, hWX⟩ := natRep_imm_of_odd hRepX (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsY, hWY⟩ := natRep_imm_of_odd hRepY (natRep_odd_right_of_both hBoth)
          have hFitsSr : x >>> y ≤ maxImmediatePayload := by
            rw [Nat.shiftRight_eq_div_pow]; exact Nat.le_trans (Nat.div_le_self x _) hFitsX
          have hShrX : uX >>> (1 : UInt32) = UInt32.ofNat x := by
            rw [← hWordEq uX, hWX]; exact NaturalRep.immediate_shr1 hFitsX
          have hShrY : uY >>> (1 : UInt32) = UInt32.ofNat y := by
            rw [← hWordEq uY, hWY]; exact NaturalRep.immediate_shr1 hFitsY
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · let resW := Word32.encodeImmediate (x >>> y) hFitsSr
            obtain ⟨tCnt, hSetCnt, hGetCnt, hOtherCnt, hMoreCnt⟩ :=
              hMore2.setExtra (v := .i32 (UInt32.ofNat y)) hCntLo hCntHi
            have hGetVCnt : tCnt.get valIdx = some (.i32 uX) := (hOtherCnt valIdx hNeCV.symm).trans hGetV
            obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
              hMoreCnt.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
            refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x >>> y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [hResultsLen, hParamsLen, tail, resW]
              rw [hTakeOut]; exact hMoreRes.withValues _
            · refine hPrefixWalk ?_
              refine walk_before_step (.enterIffThen hBoth) rfl ?_
              simp only [List.drop_zero]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrY]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat y) :: tail) hSetCnt])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tCnt with values := tail } : Wasm.Locals).get cntIdx = some (.i32 (UInt32.ofNat y)) from hGetCnt])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              have hYLt32U : y < UInt32.size := by unfold maxImmediatePayload at hFitsY; change y < 4294967296; omega
              by_cases hY32 : y < 32
              · have hLtU : UInt32.ofNat y < (32 : UInt32) := by
                  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hYLt32U]; exact hY32
                rw [ite_eq_left hLtU]
                refine walk_before_step (.enterIffThen (by decide : (1 : UInt32) ≠ 0)) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tCnt with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetVCnt])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [show (1 : UInt32) % 32 = 1 from rfl, hShrX]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tCnt with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get cntIdx = some (.i32 (UInt32.ofNat y)) from hGetCnt])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                have hShrXY : UInt32.ofNat x >>> (UInt32.ofNat y % 32) = UInt32.ofNat (x >>> y) := by
                  apply UInt32.toNat_inj.mp
                  have hXLt32 : x < UInt32.size := by unfold maxImmediatePayload at hFitsX; change x < 4294967296; omega
                  have hSrLt32 : x >>> y < UInt32.size := by unfold maxImmediatePayload at hFitsSr; change _ < 4294967296; omega
                  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' hXLt32, UInt32.toNat_ofNat_of_lt' hSrLt32,
                    UInt32.toNat_mod, UInt32.toNat_ofNat_of_lt' hYLt32U, show (32 : UInt32).toNat = 32 from rfl,
                    Nat.mod_eq_of_lt hY32, Nat.mod_eq_of_lt hY32]
                rw [hShrXY]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                dsimp only
                rw [show (1 : UInt64) % 64 = 1 from rfl, boxImmediate_u32_eq hFitsSr]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
              · have hNotLtU : ¬ (UInt32.ofNat y < (32 : UInt32)) := by
                  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hYLt32U]; exact hY32
                have hSr0 : x >>> y = 0 := by
                  rw [Nat.shiftRight_eq_div_pow]
                  have hXLt : x < 2 ^ 32 := by unfold maxImmediatePayload at hFitsX; omega
                  have hPow : 2 ^ 32 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hY32)
                  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hXLt hPow)
                have hRes1 : UInt32.ofNat resW.value = 1 := by
                  simp [resW, hSr0, Word32.encodeImmediate]
                rw [ite_eq_right hNotLtU]
                refine walk_before_step .enterIffElse rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [← hRes1]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
          · omega
        · have hRef := shiftRight_allocating_refines store.allocating inst hSame hAdapt hFound
            rel hMemRel hRepX hRepY hBlkX (tail := tail)
          have hWrapElse : ∀ {b' : Store Unit} {wOut : Word32} {tRes : Wasm.Locals},
              t2.set? resIdx (.i32 (UInt32.ofNat wOut.value)) = some tRes →
              tRes.get resIdx = some (.i32 (UInt32.ofNat wOut.value)) →
              ∀ rest frames,
                (∀ rest0 frames0,
                  Walk n (Quiet view (Binary.Endless.callDepth frames0) b')
                    (Quiet view (Binary.Endless.callDepth frames0) b)
                    ⟨b, .running { t2 with values := tail }
                      ([.localGet valIdx, .localGet cntParamIdx, .call srIdx, .localSet resIdx] ++ rest0), frames0⟩
                    ⟨b', .running { tRes with values := tail } rest0, frames0⟩) →
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (shiftRightCallSiteProgram srIdx valIdx cntParamIdx cntIdx resIdx ++ rest), frames⟩
                  ⟨b', .running { tRes with values := .i32 (UInt32.ofNat wOut.value) :: tail } rest, frames⟩ := by
            intro b' wOut tRes _ hGetRes rest frames hCallW
            refine hPrefixWalk ?_
            have hZero : ((1 &&& uY) &&& (1 &&& uX)) = 0 := Classical.not_not.mp hBoth
            rw [hZero]
            refine walk_before_step .enterIffElse rfl ?_
            simp only [List.drop_zero]
            have hBodyW := hCallW [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
            simp only [List.append_nil] at hBodyW
            have hDepth : Binary.Endless.callDepth (.label 0 tail (.localGet resIdx :: rest) :: frames) =
                Binary.Endless.callDepth frames := rfl
            rw [hDepth] at hBodyW
            refine walk_trans_after hBodyW (.inr rfl) ?_
            refine walk_after_step .leaveLabel rfl ?_
            simp only [List.take_zero, List.nil_append]
            exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              let resW := Word32.encodeImmediate (x >>> y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x >>> y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetV])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uX :: tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { t2 with values := .i32 uY :: .i32 uX :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [hResultsLen, hParamsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapElse hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetV])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uX :: tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { t2 with values := .i32 uY :: .i32 uX :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
            · rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
              · omega
              · exact False.elim (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom)
            · obtain ⟨N, hTrap⟩ := hTrap
              have hT := hTrap N (Nat.le_refl _)
              rw [hWordEq, hWordEq] at hT
              refine .inr fun rest frames => ?_
              unfold shiftRightCallSiteProgram; simp only [List.cons_append, List.nil_append]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetC])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetV'])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetV])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uX) :: tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              have hZero : ((1 &&& uY) &&& (1 &&& uX)) = 0 := Classical.not_not.mp hBoth
              rw [hZero]
              refine exhausts_step .enterIffElse ?_
              simp only [List.drop_zero]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetV])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uX :: tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) ?_
              exact exhausts_call_trap (s := { t2 with values := .i32 uY :: .i32 uX :: tail }) emitted hT hCut hViewOom
  · -- `traps`
    intro a a' b s t fuel msg rel more run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, hAt, hAt'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run; cases run
        obtain ⟨hHostInv, hCut⟩ := hTraps rel inv ended
        obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
        obtain ⟨uX, uY, x, y, hArgs, hRepX, hRepY, hBlkX, _, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap site.program
            (by rw [hOpName]; rfl : leafTable op.name = some (fn2 (· >>> ·)))
            (by rw [hOpName]; decide) (by rw [hOpName]; rfl) (by rw [hOpName]; rfl)
            (hOpName ▸ hTwo) (store.pinned rel) hNotPanic hParams hMir hBase hHostInv
            (store.exhausted a' ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uY :: .i32 uX :: tail := by
          have hTake : s.values.take 2 = [.i32 uY, .i32 uX] := by
            rw [hParamsLen] at hArgs; have := congrArg List.reverse hArgs; simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uY :: .i32 uX :: tail := by rw [more.values, hVals]
        have hNotBoth : ((1 &&& uY) &&& (1 &&& uX)) = 0 := by
          by_contra hBoth
          obtain ⟨hFitsX, _⟩ := natRep_imm_of_odd hRepX (natRep_odd_left_of_both hBoth)
          have : x >>> y ≤ maxImmediatePayload := by
            rw [Nat.shiftRight_eq_div_pow]; exact Nat.le_trans (Nat.div_le_self x _) hFitsX
          omega
        have hRef := shiftRight_allocating_refines store.allocating inst hSame hAdapt hFound
          rel hMemRel hRepX hRepY hBlkX (tail := tail)
        cases hRef with
        | immediate hFits _ => omega
        | allocated _ _ _ _ _ hAlOk _ _ => rw [hAlOk] at hAlErr; cases hAlErr
        | oom _ _ _ hViewOom hTrap =>
          obtain ⟨N, hTrap⟩ := hTrap
          have hT := hTrap N (Nat.le_refl _)
          rw [hWordEq, hWordEq] at hT
          obtain ⟨t1, hSetC, hGetC1, _, hMore1⟩ := more.setExtra (v := .i32 uY) hCntPLo hCntPHi
          obtain ⟨t2, hSetV, hGetV, hOtherV, _⟩ := hMore1.setExtra (v := .i32 uX) hValLo hValHi
          have hGetC : t2.get cntParamIdx = some (.i32 uY) := (hOtherV cntParamIdx hNeVC.symm).trans hGetC1
          have hSetV' := setWith_values (.i32 uX :: tail) hSetV
          intro rest frames
          unfold shiftRightCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetC])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetV'])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetV])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uX) :: tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [hNotBoth]
          refine exhausts_step .enterIffElse ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get valIdx = some (.i32 uX) from hGetV])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uX :: tail } : Wasm.Locals).get cntParamIdx = some (.i32 uY) from hGetC])) ?_
          exact exhausts_call_trap (s := { t2 with values := .i32 uY :: .i32 uX :: tail }) emitted hT hCut hViewOom

/-! ### 4d. The 4 complete `HelperEntry tablePrimitives tableHostIn` definitions & combined `entry` -/

/-- Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.log2`. -/
noncomputable def log2Entry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ Log2.Typed mod n
  owns t := t = .declaration ``Nat.log2
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = [.call (.declaration ResidentNatShift.log2Function.name)] ∧
    fs = [ResidentNatShift.log2Function]
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natLog2_invariants.free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact Log2.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact Log2.served.related p t }
  installed := log2Installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hOne⟩ := covered
    have key : row.key = .external ``Nat.log2 := by
      have eq' : targetOf art.source row = .declaration ``Nat.log2 := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.log2 := eq
    rw [teq] at made
    obtain ⟨hCall, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCall
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨actual, there, move⟩ := moved ResidentNatShift.log2Function (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move natLog2_invariants.still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hBodyEq : k.body = ResidentNatShift.log2Function.body := same.body
    have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    obtain ⟨inst⟩ := log2CoreInstalled_of_mem site.compiled site.bytes site.frontier hVN hNC hNL hNH hMN
    exact operation_log2 site orig at_ key hOne inst same adapt func store mode

/-- Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.lor`. -/
noncomputable def lorEntry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ Lor.Typed mod n
  owns t := t = .declaration ``Nat.lor
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = [.call (.declaration ResidentNatArithmetic.lorFunction.name)] ∧
    fs = [ResidentNatArithmetic.lorFunction]
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natLor_invariants.free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact Lor.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact Lor.served.related p t }
  installed := lorInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.lor := by
      have eq' : targetOf art.source row = .declaration ``Nat.lor := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.lor := eq
    rw [teq] at made
    obtain ⟨hCall, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCall
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨actual, there, move⟩ := moved ResidentNatArithmetic.lorFunction (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move natLor_invariants.still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hBodyEq : k.body = ResidentNatArithmetic.lorFunction.body := same.body
    have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hBodyEq ▸ (by decide +kernel))
    obtain ⟨inst⟩ := bitwiseCoreInstalled_of_mem site.compiled site.bytes site.frontier hVN hNC hNL hNH hMN hBA
    exact operation_lor site orig at_ key hTwo inst same adapt func store mode

/-- Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.land`. -/
noncomputable def landEntry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ Land.Typed mod n
  owns t := t = .declaration ``Nat.land
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = landCallSiteRewrite.body ∧ fs = [ResidentNatArithmetic.landFunction]
  scratch := landScratch
  reserved := landReserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natLand_invariants.free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne, landCallSiteRewrite, binaryPrefix,
      binaryImmediateTest, retypeTaggedWord, binaryFallback]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact Land.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact Land.served.related p t }
  installed := landInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.land := by
      have eq' : targetOf art.source row = .declaration ``Nat.land := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.land := eq
    rw [teq] at made clean
    obtain ⟨hBodyEq, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨f, gf, L, atF, memG, placed, calls, hIns⟩ :=
      target_of_external_slot site.compiled site.imports.base srcAt key hit
    rw [hBodyEq] at hIns
    have hStillBody : Linker.regl ρ landCallSiteRewrite.body = landCallSiteRewrite.body := by
      simp [landCallSiteRewrite, binaryPrefix, binaryImmediateTest, retypeTaggedWord, binaryFallback,
        Linker.regl, Linker.reglOne]
    rw [hStillBody] at hIns
    obtain ⟨leftIdx, rightIdx, resIdx, landIdx, hL, hR, hRes, hCall, hNeLR, hShape⟩ :=
      instructions_landCallSite_decode hIns
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes hCall
    obtain ⟨actual, there, move⟩ := moved ResidentNatArithmetic.landFunction (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move natLand_invariants.still) hCall
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hABody : k.body = ResidentNatArithmetic.landFunction.body := same.body
    have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    obtain ⟨inst⟩ := bitwiseCoreInstalled_of_mem site.compiled site.bytes site.frontier hVN hNC hNL hNH hMN hBA
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocLe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen; omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ landScratch (.declaration ``Nat.land),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have hLeftLo : f.params.size + f.locals.size ≤ leftIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineLeftLocal (by simp [landScratch])) hL
    have hRightLo : f.params.size + f.locals.size ≤ rightIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineRightLocal (by simp [landScratch])) hR
    have hResLo : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV landInlineResultLocal (by simp [landScratch])) hRes
    have hLeftHi : leftIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hL
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hRightHi : rightIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hR
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hResHi : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hFindG : art.linked.functions.find? (·.name == f.name) = some gf := by
      rw [← placed.name]; exact find?_func_of_mem_valid site.bytes.valid memG
    have hShapeT : T.shape j = ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [T, Linker.table, atF, hFindG]
    rw [hShape, hShapeT]
    exact operation_land_inline site orig at_ key hTwo inst same adapt func store mode
      hLeftLo (by dsimp only; omega) hRightLo (by dsimp only; omega) hResLo (by dsimp only; omega) hNeLR

/-- Complete unconditional allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.shiftRight`. -/
noncomputable def shiftRightEntry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ ShiftRight.Typed mod n
  owns t := t = .declaration ``Nat.shiftRight
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make _ _ p fs := p = shiftRightCallSiteRewrite.body ∧ fs = [ResidentNatShift.function]
  scratch := shiftRightScratch
  reserved := shiftRightReserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natShiftRight_invariants.free
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne, shiftRightCallSiteRewrite, boxImmediateRaw]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact ShiftRight.served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact ShiftRight.served.related p t }
  installed := shiftRightInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.shiftRight := by
      have eq' : targetOf art.source row = .declaration ``Nat.shiftRight := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.shiftRight := eq
    rw [teq] at made clean
    obtain ⟨hBodyEq, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨f, gf, L, atF, memG, placed, calls, hIns⟩ :=
      target_of_external_slot site.compiled site.imports.base srcAt key hit
    rw [hBodyEq] at hIns
    have hStillBody : Linker.regl ρ shiftRightCallSiteRewrite.body = shiftRightCallSiteRewrite.body := by
      simp [shiftRightCallSiteRewrite, boxImmediateRaw, Linker.regl, Linker.reglOne]
    rw [hStillBody] at hIns
    obtain ⟨valIdx, cntParamIdx, cntIdx, resIdx, srIdx, hV, hC, hCnt, hRes, hCall, hNeVC, hNeCV, hShape⟩ :=
      instructions_shiftRightCallSite_decode hIns
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes hCall
    obtain ⟨actual, there, move⟩ := moved ResidentNatShift.function (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move natShiftRight_invariants.still) hCall
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have hABody : k.body = ResidentNatShift.function.body := same.body
    have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
      callee_mem_of_valid site.bytes.valid site.bytes.closed mem (hABody ▸ (by decide +kernel))
    obtain ⟨inst⟩ := bitwiseCoreInstalled_of_mem site.compiled site.bytes site.frontier hVN hNC hNL hNH hMN hBA
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocLe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen; omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ shiftRightScratch (.declaration ``Nat.shiftRight),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have hValLo : f.params.size + f.locals.size ≤ valIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineValueLocal (by simp [shiftRightScratch])) hV
    have hCntPLo : f.params.size + f.locals.size ≤ cntParamIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineCountParamLocal (by simp [shiftRightScratch])) hC
    have hCntLo : f.params.size + f.locals.size ≤ cntIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV inlineCountLocal (by simp [shiftRightScratch])) hCnt
    have hResLo : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq
        (hNoV shiftRightInlineResultLocal (by simp [shiftRightScratch])) hRes
    have hValHi : valIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hV
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hCntPHi : cntParamIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hC
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hCntHi : cntIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hCnt
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hResHi : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hFindG : art.linked.functions.find? (·.name == f.name) = some gf := by
      rw [← placed.name]; exact find?_func_of_mem_valid site.bytes.valid memG
    have hShapeT : T.shape j = ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [T, Linker.table, atF, hFindG]
    rw [hShape, hShapeT]
    exact operation_shiftRight_inline site orig at_ key hTwo inst same adapt func store mode
      hValLo (by dsimp only; omega) hCntPLo (by dsimp only; omega)
      hCntLo (by dsimp only; omega) hResLo (by dsimp only; omega) hNeVC hNeCV

/-- **Combined unconditional allocating `HelperEntry tablePrimitives tableHostIn`** for all 4
single-block-allocating bitwise/shift/log2 `Nat` primitives:
`Nat.log2`, `Nat.land`, `Nat.lor`, `Nat.shiftRight`.

Note: `Nat.shiftLeft` allocates intermediate `Nat.pow(2, right)` and `Nat.mul` blocks and releases
the intermediate factor onto the free list; it is explicitly excluded from `tableHostIn` (see
`JointReleased.lean`). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  (((log2Entry.union landEntry (by
      rintro _ rfl h; simp [landEntry] at h)).union
    lorEntry (by
      rintro _ (rfl | rfl) h <;> simp [lorEntry] at h)).union
    shiftRightEntry (by
      rintro _ ((rfl | rfl) | rfl) h <;> simp [shiftRightEntry] at h))

end Entries

end FirTalos.Linking.Joint.NatBitwise
