import FirTalos.Binary.LinkerFixedWidthNat
import FirTalos.Binary.ExternalContract
import FirTalos.Binary.ExternalWordContract
import FirTalos.Binary.CacheCore
import FirTalos.Binary.RuntimeOperations

/-!
# Binary contract, helper groups, and linker placement for `Nat ↔ FixedWidth` conversions

This module connects the semantic simulation proofs in `LinkerFixedWidthNat` to the
linker placement and end-to-end binary contract (`MeetsContract binaryModel`):

1. **Self-contained helper groups (`bigNumericNatGroup`, `numericAllocNatGroup`)**:
   - Proves `Settled`, `Group`, `Free`, `Still`, `isHelper`, `body ≠ []`, `Linker.terminal = []`
     for the 4 `ResidentBigNumeric` validator/limb helpers, all 12 `NonAllocNatConv` helpers,
     and all 3 allocating `AllocNatConv` helpers (`UInt32.toNat`, `UInt64.toNat`, `USize.toNat`).
   - Proves all 15 declaration names are hierarchical (`¬ ExternalNames.Flat`), non-panic, and
     (for the 12 non-allocating ops) satisfy `ScalarExternalNoLeaf`.

2. **Automatic pruning survival and `BigNumericNatHelpers.of_decoded`**:
   - Whenever any `NonAllocNatConv` helper survives pruning in a valid closed `Decoded` module
     whose pre-pruning module held `bigNumericNatGroup`, the call chain
     `k.helperFn → validateNatural → {validateCommon, naturalLow, naturalHigh}` forces all 4
     helpers of `bigNumericNatGroup` to survive pruning as well, automatically constructing
     `BigNumericNatHelpers art.linked (translated art.linked rows) {}` and
     `ScalarHelperOperation`.

3. **Group-aware linker placement (`BigNumericReady`, `GroupInstalls`, `DeclGroupResolved`)**:
   - Proves `BigNumericReady` as a `PlanInvariant` (installed by `.bigNumeric`, preserved across
     all later steps, batches, and tail-call rewrites).
   - Proves `GroupInstalls` for the actual linker installation steps:
     - `.bigNumeric` installs `bigNumericNatGroup` and spares all 12 `NonAllocNatConv` +
       3 `AllocNatConv` probe slots;
     - `.fixedWidthAvailable` installs all 10 `ResidentFixedWidth` `NonAllocNatConv` helpers
       (and `UInt32.toNat`) while sparing `USize.ofNatLT`;
     - `.usizeAvailable` installs `ResidentUSize.ofNatLTFunction` while sparing all 10
       `ResidentFixedWidth` `NonAllocNatConv` ops;
     - `.floatAvailable` installs `ResidentFloat.uint64ToNatFunction` for `UInt64.toNat`.
   - Lifts `link_core_caches_with` to `compiled_core_caches_with_group`, sharing one `(c, ρ, g)`
     across all core ops, cache ops, and group-backed external helpers.

4. **End-to-end 3-clause `MeetsContract binaryModel` theorem**:
   - `fixedWidthNat_mixedPlacement` constructs `MixedPlacement` directly from `SingleCallNatConvDecls`,
     discharging `HelperFacts` completely from `LinkerFixedWidthNat`!
   - `binaryMeetsContract_regular_or_ground_fixedWidthNat` proves all 3 binary contract clauses
     (`ArtifactRefines`, `NoExhaustionWithinHeadroom`, `ValidCutIsReal`) for regular and
     simple-ground entries whose private externals are drawn from the 11 single-call
     `NonAllocNatConv` primitives (plus `NonAllocatingOps ∨ AllocatingOps` core runtime ops).
-/

set_option autoImplicit false

namespace FirTalos.Linking.FixedWidthNat

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.HelperStays FirTalos.Binary.HelperExports
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.ExternalNames (Flat)
open FirTalos.ExecSteps (Emitted)
open FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Linker (Code Free Front Placed keep andThen substOne planCode PlanResult
  persistentPlan planTargets probeModule bind_ok shape_moves linkModule_runs
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare reference)

open private isTailCallStep applyStep applySteps applyPersistentPlan applyStepsPlanned
  requiresMaterializedBodies RewritePlan RewritePlan.callSiteRewrites rewriteFunctionBatch
  helperTailCalls rewriteProbeName rewriteProbeLabel
  from Fir.Wasm.Emit.ResidentLinker
open private markPersistentName from Fir.Wasm.Emit.ResidentCache
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall
open private list_mapM_getElem? from FirTalos.HostedBackend
open private compiled_code_entry from FirTalos.HostedVoidEntry
open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint
  from FirTalos.Binary.AllocOpsPlaced
open private checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical
  from Fir.Wasm.Validate
open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name
open private load32 equalsConst trapWhenTrue trapUnlessTrue scale8 limbAddress
  dynamicLimbLoad requireOrdinaryOrPersistent requireReservedZero loadTopLow loadTopHigh
  requireTopNonzero naturalBigValidation valueParam indexParam countLocal scaledLocal
  naturalLimbFunction
  from Fir.Wasm.Emit.ResidentBigNumeric

/-! ## 1. Self-contained helper groups and static metadata -/

/-- The 4 `ResidentBigNumeric` helpers required by every non-allocating
`Nat → FixedWidth` conversion (`validateCommon`, `validateNatural`,
`naturalLow`, `naturalHigh`). -/
def bigNumericNatGroup : List Fir.Wasm.Function := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction]

/-- The 3 allocating `FixedWidth → Nat` conversions (`UInt32.toNat`,
`UInt64.toNat`, `USize.toNat`) whose resident helpers use `ResidentNumeric.makeNaturalName`. -/
inductive AllocNatConv where
  | uint32ToNat
  | uint64ToNat
  | usizeToNat
  deriving DecidableEq, Repr

/-- Source declaration name for each allocating `FixedWidth → Nat` conversion. -/
def AllocNatConv.declName : AllocNatConv → Name
  | .uint32ToNat => ``UInt32.toNat
  | .uint64ToNat => ``UInt64.toNat
  | .usizeToNat  => ``USize.toNat

/-- Emitted resident helper function for each allocating `FixedWidth → Nat` conversion. -/
def AllocNatConv.helperFn : AllocNatConv → Fir.Wasm.Function
  | .uint32ToNat => ResidentFixedWidth.uint32ToNatFunction
  | .uint64ToNat => ResidentFloat.uint64ToNatFunction
  | .usizeToNat  => ResidentUSize.toNatFunction

/-- Self-contained allocator + numeric helper group called by all 3 allocating
`FixedWidth → Nat` conversions. -/
def numericAllocNatGroup (g : Nat) : List Fir.Wasm.Function := [
  ResidentAllocator.oomTrapFunction g,
  ResidentAllocator.allocateFunction g,
  ResidentNumeric.allocateOneLimbFunction,
  ResidentNumeric.makeNaturalFunction]

/-- Single-call subset of `NonAllocNatConv` (11 of the 12 conversions; excludes
`USize.ofNat`, which uses the inline call-site rewrite `ResidentUSize.ofNatCallSiteRewrite`). -/
def NonAllocNatConv.isSingleCall : NonAllocNatConv → Bool
  | .usizeOfNat => false
  | _ => true

/-- Whether a `NonAllocNatConv` is installed by `.fixedWidthAvailable` (10 ops)
versus `.usizeAvailable` (`USize.ofNat`, `USize.ofNatLT`). -/
def NonAllocNatConv.isFixedWidth : NonAllocNatConv → Bool
  | .usizeOfNat | .usizeOfNatLT => false
  | _ => true

/-- Helper relation associating each `NonAllocNatConv` declaration name with its
emitted resident helper function. -/
def NonAllocNatConv.Makes (n : Name) (f : Fir.Wasm.Function) : Prop :=
  ∃ k : NonAllocNatConv, k.declName = n ∧ f = k.helperFn

/-- Helper relation associating each single-call `NonAllocNatConv` declaration name
with its emitted resident helper function. -/
def NonAllocNatConv.SingleMakes (n : Name) (f : Fir.Wasm.Function) : Prop :=
  ∃ k : NonAllocNatConv, k.isSingleCall = true ∧ k.declName = n ∧ f = k.helperFn

def callsOnlyB (p : Name → Bool) : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => callsOnlyOneB p i && callsOnlyB p is
where
  callsOnlyOneB (p : Name → Bool) : Fir.Wasm.Instruction → Bool
    | .call (.declaration n) => p n
    | .call (.runtime _) => false
    | .block _ b => callsOnlyB p b
    | .loop _ b => callsOnlyB p b
    | .ifElse a b => callsOnlyB p a && callsOnlyB p b
    | _ => true

private theorem calls_of_callsOnlyB {p : Name → Bool} {P : Name → Prop}
    (hp : ∀ n, p n = true → P n) :
    ∀ is : List Fir.Wasm.Instruction, callsOnlyB p is = true → Calls P is
  | [], _ => by rw [Calls]; trivial
  | i :: is, h => by
    simp only [callsOnlyB, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨one i h.1, calls_of_callsOnlyB hp is h.2⟩
where
  one (i : Fir.Wasm.Instruction) (h : callsOnlyB.callsOnlyOneB p i = true) : CallsOne P i := by
    cases i with
    | call t =>
      cases t with
      | declaration n => rw [CallsOne]; exact hp n h
      | runtime _ => simp [callsOnlyB.callsOnlyOneB] at h
    | block _ b => rw [CallsOne]; exact calls_of_callsOnlyB hp b h
    | loop _ b => rw [CallsOne]; exact calls_of_callsOnlyB hp b h
    | ifElse a b =>
      simp only [callsOnlyB.callsOnlyOneB, Bool.and_eq_true] at h
      rw [CallsOne]
      exact ⟨calls_of_callsOnlyB hp a h.1, calls_of_callsOnlyB hp b h.2⟩
    | _ => simp [CallsOne]

def isBigNumericNatName (n : Name) : Bool :=
  n == ResidentBigNumeric.validateCommonName ||
  n == ResidentBigNumeric.validateNaturalName ||
  n == ResidentBigNumeric.naturalLowName ||
  n == ResidentBigNumeric.naturalHighName

private theorem mem_bigNumericNatGroup_of_name {n : Name} (h : isBigNumericNatName n = true) :
    ∃ f ∈ bigNumericNatGroup, f.name = n := by
  simp only [isBigNumericNatName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact ⟨ResidentBigNumeric.validateCommonFunction, by simp [bigNumericNatGroup], rfl⟩
  · exact ⟨ResidentBigNumeric.validateNaturalFunction, by simp [bigNumericNatGroup], rfl⟩
  · exact ⟨ResidentBigNumeric.naturalLowFunction, by simp [bigNumericNatGroup], rfl⟩
  · exact ⟨ResidentBigNumeric.naturalHighFunction, by simp [bigNumericNatGroup], rfl⟩

def isNumericAllocNatName (n : Name) : Bool :=
  n == ResidentAllocator.oomTrapName ||
  n == ResidentAllocator.allocateName ||
  n == ResidentNumeric.allocateOneLimbName ||
  n == ResidentNumeric.makeNaturalName

private theorem mem_numericAllocNatGroup_of_name (g : Nat) {n : Name}
    (h : isNumericAllocNatName n = true) :
    ∃ f ∈ numericAllocNatGroup g, f.name = n := by
  simp only [isNumericAllocNatName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact ⟨ResidentAllocator.oomTrapFunction g, by simp [numericAllocNatGroup], rfl⟩
  · exact ⟨ResidentAllocator.allocateFunction g, by simp [numericAllocNatGroup], rfl⟩
  · exact ⟨ResidentNumeric.allocateOneLimbFunction, by simp [numericAllocNatGroup], rfl⟩
  · exact ⟨ResidentNumeric.makeNaturalFunction, by simp [numericAllocNatGroup], rfl⟩

def stillB : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => stillOneB i && stillB is
where
  stillOneB : Fir.Wasm.Instruction → Bool
    | .globalGet _ _ | .globalSet _ _ => false
    | .block _ b | .loop _ b => stillB b
    | .ifElse a b => stillB a && stillB b
    | _ => true

private theorem still_of_stillB : ∀ is : List Fir.Wasm.Instruction, stillB is = true → Still is
  | [], _ => Still.nil
  | i :: is, h => by
    simp only [stillB, Bool.and_eq_true] at h
    exact Still.cons (one i h.1) (still_of_stillB is h.2)
where
  one (i : Fir.Wasm.Instruction) (h : stillB.stillOneB i = true) (ρ : Nat → Nat) :
      Linker.reglOne ρ i = i := by
    cases i with
    | globalGet _ _ => simp [stillB.stillOneB] at h
    | globalSet _ _ => simp [stillB.stillOneB] at h
    | block l b => rw [Linker.reglOne, still_of_stillB b h ρ]
    | loop l b => rw [Linker.reglOne, still_of_stillB b h ρ]
    | ifElse a b =>
      simp only [stillB.stillOneB, Bool.and_eq_true] at h
      rw [Linker.reglOne, still_of_stillB a h.1 ρ, still_of_stillB b h.2 ρ]
    | _ => simp [Linker.reglOne]

private theorem firstByte_append (x y : String) :
    x.toByteArray[0]?.or y.toByteArray[0]? = (x ++ y).toByteArray[0]? := by
  rw [String.toByteArray_append]
  by_cases hx : 0 < x.toByteArray.size
  · have h1 : x.toByteArray[0]? = some (x.toByteArray[0]'hx) := getElem?_pos x.toByteArray 0 hx
    have hLt : 0 < (x.toByteArray ++ y.toByteArray).size := by
      rw [ByteArray.size_append]; omega
    have h2 : (x.toByteArray ++ y.toByteArray)[0]? = some (x.toByteArray[0]'hx) := by
      rw [getElem?_pos (x.toByteArray ++ y.toByteArray) 0 hLt, ByteArray.getElem_append_left hx]
    rw [h1, h2]; rfl
  · have h0 : x.toByteArray.size = 0 := by omega
    have hEmpty : x.toByteArray = ByteArray.empty := by
      apply ByteArray.ext
      exact Array.eq_empty_of_size_eq_zero h0
    simp [hEmpty]

private theorem firstByte_appendSlice (x : String) (y : String.Slice) :
    x.toByteArray[0]?.or y.copy.toByteArray[0]? = (x ++ y).toByteArray[0]? := by
  change x.toByteArray[0]?.or y.copy.toByteArray[0]? = (x.append y.copy).toByteArray[0]?
  exact firstByte_append x y.copy

private theorem fold_const_some
    {α β γ : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    [Std.IteratorLoop α Id Id] [Std.LawfulIteratorLoop α Id Id]
    {rhs : β → Option γ} {c : γ} (it : Std.Iter (α := α) β) :
    Std.Iter.fold (fun opt step => opt.or (rhs step)) (some c) it = some c := by
  induction it using Std.Iter.inductSteps with
  | step it ih_yield ih_skip =>
    rw [Std.Iter.fold_eq_match_step]
    cases h : it.step with
    | mk s hs =>
      cases s with
      | yield it' out => exact ih_yield hs
      | skip it' => exact ih_skip hs
      | done => rfl

private theorem fold_step_firstByte
    {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    [Std.IteratorLoop α Id Id] [Std.LawfulIteratorLoop α Id Id]
    {f : String → β → String} {rhs : β → Option UInt8}
    (hf : ∀ x step, x.toByteArray[0]?.or (rhs step) = (f x step).toByteArray[0]?)
    {init : String} {b : UInt8}
    (it : Std.Iter (α := α) β) (hInit : init.toByteArray[0]? = some b) :
    (Std.Iter.fold f init it).toByteArray[0]? = some b := by
  have hHom := @Std.Iter.fold_hom α β String (Option UInt8) _ _ _ _ _ _ it
    (fun s => s.toByteArray[0]?) f (fun opt step => opt.or (rhs step)) init hf
  rw [← hHom, hInit]
  exact fold_const_some it

private theorem replace_dot_firstByte (s : String) (b : UInt8)
    (hFirst : s.toByteArray[0]? = some b) (hNeDot : b ≠ 46) :
    (s.replace "." "_").toByteArray[0]? = some b := by
  have hPosSize : 0 < s.toByteArray.size := by
    cases hS : s.toByteArray.size with
    | zero =>
      have : s.toByteArray[0]? = none := by simp [hS]
      rw [hFirst] at this; cases this
    | succ n => omega
  have hPos : 0 < s.utf8ByteSize := by simpa [String.size_toByteArray] using hPosSize
  have hB : s.toByteArray[0]'hPosSize = b := by
    have hEq : s.toByteArray[0]? = some (s.toByteArray[0]'hPosSize) := getElem?_pos s.toByteArray 0 hPosSize
    rw [hFirst] at hEq
    exact Option.some.inj hEq.symm
  unfold String.replace String.Slice.replace
  rw [Std.Iter.fold_eq_match_step]
  have hDotPos : (0 : String.Pos.Raw) < ".".toSlice.rawEndPos := by decide
  have hStackLt : (0 : String.Pos.Raw) < s.toSlice.rawEndPos := by
    change 0 < s.utf8ByteSize; exact hPos
  have hStep :
      (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).step.val =
      Std.IterStep.yield
        { internalState := String.Slice.Pattern.ForwardSliceSearcher.proper
            ".".toSlice
            (String.Slice.Pattern.ForwardSliceSearcher.buildTable ".".toSlice)
            rfl
            (s.toSlice.posGT 0 hStackLt).offset
            0
            hDotPos }
        (String.Slice.Pattern.SearchStep.rejected
          (s.toSlice.pos! 0)
          (s.toSlice.posGT 0 hStackLt)) := by
    change (String.Slice.Pattern.ForwardSliceSearcher.iter ".".toSlice s.toSlice).step.val = _
    unfold String.Slice.Pattern.ForwardSliceSearcher.iter
    have hPatNe : ".".toSlice.utf8ByteSize ≠ 0 := by decide
    rw [dite_eq_right (fun h => absurd h hPatNe)]
    have hLe : (s.toSlice.startPos.offset.unoffsetBy ".".toSlice.startPos.offset).increaseBy
        ".".toSlice.utf8ByteSize ≤ s.toSlice.rawEndPos := by
      show 0 + 1 ≤ s.utf8ByteSize; omega
    have hByteEq : s.toSlice.getUTF8Byte s.toSlice.startPos.offset hStackLt = b := by
      simpa [String.Slice.getUTF8Byte, String.getUTF8Byte] using hB
    have hPatByte : ".".toSlice.getUTF8Byte ".".toSlice.startPos.offset (by decide) = 46 := by decide
    have hNe : s.toSlice.getUTF8Byte s.toSlice.startPos.offset hStackLt ≠
        ".".toSlice.getUTF8Byte ".".toSlice.startPos.offset hDotPos := by
      rw [hByteEq, hPatByte]; exact hNeDot
    simp only [Std.Iter.step, Std.Iter.toIterM, Std.IterM.step, Id.run]
    dsimp only [Std.Iterator.step, String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep]
    have hStart0 : ".".toSlice.startPos.offset = 0 := rfl
    rw [dite_eq_left_of_eq_true (eq_true hLe)]
    simp only [hNe, ↓reduceIte]
    rw [dite_eq_left_of_eq_true (eq_true hStart0)]
    simp [pure, Std.Shrink.inflate_deflate]
  cases hIt : (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).step with
  | mk stepVal hProp =>
    rw [hIt] at hStep
    dsimp only at hStep
    subst hStep
    dsimp only
    apply fold_step_firstByte (rhs := fun step => match step with
      | .matched _ _ => (String.ToSlice.toSlice "_").copy.toByteArray[0]?
      | .rejected start stop => (s.toSlice.slice! start stop).copy.toByteArray[0]?)
    · intro x step
      cases step <;> exact firstByte_appendSlice x _
    · rw [← firstByte_appendSlice]
      have hEmpty0 : ("" : String).toByteArray[0]? = none := by decide
      rw [hEmpty0]
      show (s.toSlice.slice! (s.toSlice.pos! 0) (s.toSlice.posGT 0 hStackLt)).copy.toByteArray[0]? = some b
      have hZeroPos : s.toSlice.pos! 0 = s.toSlice.startPos := by
        simp [String.Slice.pos!, String.Slice.pos, String.Slice.startPos]
      have hGT : 0 < (s.toSlice.posGT 0 hStackLt).offset.byteIdx :=
        String.Slice.lt_offset_posGT (s := s.toSlice) (p := 0) (h := hStackLt)
      have hStartLe : s.toSlice.startPos ≤ s.toSlice.posGT 0 hStackLt := by
        show 0 ≤ (s.toSlice.posGT 0 hStackLt).offset.byteIdx; omega
      have hEndLe : (s.toSlice.posGT 0 hStackLt).offset.byteIdx ≤ s.toByteArray.size := by
        have hValid := (s.toSlice.posGT 0 hStackLt).isValidForSlice.le_utf8ByteSize
        simpa [String.size_toByteArray] using hValid
      rw [hZeroPos, ← String.Slice.slice_eq_slice! (h := hStartLe), String.Slice.toByteArray_copy]
      dsimp only [String.Slice.slice]
      have hStart0' : s.toSlice.startPos.str.offset.byteIdx = 0 := rfl
      have hEndEq : (s.toSlice.posGT 0 hStackLt).str.offset.byteIdx =
          (s.toSlice.posGT 0 hStackLt).offset.byteIdx := by
        simp [String.Slice.Pos.str]
      rw [hStart0', hEndEq]
      have hExtSize : 0 < (s.toByteArray.extract 0 (s.toSlice.posGT 0 hStackLt).offset.byteIdx).size := by
        rw [ByteArray.size_extract]; omega
      rw [getElem?_pos _ 0 hExtSize, ByteArray.getElem_extract]
      simpa using hB

private theorem simple_escapePart (s : String) (nonempty : 0 < s.utf8ByteSize)
    (first : Lean.isIdFirst (s.front?.getD 'A') = true)
    (rest : (s.toRawSubstring.drop 1).all Lean.isIdRest = true) :
    Lean.Name.escapePart s false = some s := by
  simp [Lean.Name.escapePart, Lean.Name.needsNoEscape, nonempty, first, rest]

private theorem pair_toString_firstByte (a b : String) (byte : UInt8)
    (ha : Lean.Name.escapePart a false = some a)
    (hByte : a.toByteArray[0]? = some byte) :
    (Lean.Name.str (Lean.Name.str .anonymous a) b).toString.toByteArray[0]? = some byte := by
  simp only [Lean.Name.toString, Lean.Name.toStringWithToken, Lean.Name.toStringWithSep]
  have hEsc : ∀ esc : Bool, Lean.Name.toStringWithSep.maybeEscape esc a false = a := by
    intro esc; cases esc <;> simp [Lean.Name.toStringWithSep.maybeEscape, ha]
  rw [hEsc]
  split <;> rw [← firstByte_append, ← firstByte_append, hByte] <;> rfl

private theorem extName_byte4 (d : Name) :
    (toString "fir_ext_" ++ toString (d.toString.replace "." "_")).toByteArray[4]? = some 101 := by
  change ("fir_ext_" ++ d.toString.replace "." "_").toByteArray[4]? = some 101
  rw [String.toByteArray_append]
  have hLt : 4 < ("fir_ext_".toByteArray ++ (d.toString.replace "." "_").toByteArray).size := by
    rw [ByteArray.size_append]; change 4 < 8 + _; omega
  rw [getElem?_pos _ 4 hLt, ByteArray.getElem_append_left (by decide)]
  decide

private theorem extName_byte8 (a b : String) (byte : UInt8)
    (ha : Lean.Name.escapePart a false = some a)
    (hByte : a.toByteArray[0]? = some byte) (hNeDot : byte ≠ 46) :
    (toString "fir_ext_" ++
      toString ((Lean.Name.str (Lean.Name.str .anonymous a) b).toString.replace "." "_")).toByteArray[8]? =
      some byte := by
  change ("fir_ext_" ++ (Lean.Name.str (Lean.Name.str .anonymous a) b).toString.replace "." "_").toByteArray[8]? =
    some byte
  have hRep := replace_dot_firstByte _ byte (pair_toString_firstByte a b byte ha hByte) hNeDot
  have hPos : 0 < ((Lean.Name.str (Lean.Name.str .anonymous a) b).toString.replace "." "_").toByteArray.size := by
    cases hS : ((Lean.Name.str (Lean.Name.str .anonymous a) b).toString.replace "." "_").toByteArray.size with
    | zero =>
      have : ((Lean.Name.str (Lean.Name.str .anonymous a) b).toString.replace "." "_").toByteArray[0]? = none := by
        simp [hS]
      rw [hRep] at this; cases this
    | succ n => omega
  rw [String.toByteArray_append]
  have hPreSize : "fir_ext_".toByteArray.size = 8 := by decide
  have hLt : 8 < ("fir_ext_".toByteArray ++
      ((Lean.Name.str (Lean.Name.str .anonymous a) b).toString.replace "." "_").toByteArray).size := by
    rw [ByteArray.size_append, hPreSize]; omega
  rw [getElem?_pos _ 8 hLt, ByteArray.getElem_append_right (by omega)]
  simp only [hPreSize, Nat.sub_self]
  have hEq := getElem?_pos ((Lean.Name.str (Lean.Name.str .anonymous a) b).toString.replace "." "_").toByteArray 0 hPos
  rw [hRep] at hEq
  exact congrArg some (Option.some.inj hEq.symm)

private theorem simple_ne_ext_of_byte4 {s : String} {d : Name} {b : UInt8}
    (h4 : s.toByteArray[4]? = some b) (hNe : b ≠ 101) :
    Name.mkSimple s ≠ Name.mkSimple s!"fir_ext_{d.toString.replace "." "_"}" := by
  intro hEq
  unfold Name.mkSimple at hEq
  injection hEq with _ hStr
  have hL : (toString "fir_ext_" ++ toString (d.toString.replace "." "_")).toByteArray[4]? = some 101 :=
    extName_byte4 d
  rw [← hStr, h4] at hL
  exact hNe (Option.some.inj hL)

private theorem ext_ne_ext_of_byte8 {a1 b1 a2 b2 : String} {x1 x2 : UInt8}
    (ha1 : Lean.Name.escapePart a1 false = some a1) (hx1 : a1.toByteArray[0]? = some x1) (hn1 : x1 ≠ 46)
    (ha2 : Lean.Name.escapePart a2 false = some a2) (hx2 : a2.toByteArray[0]? = some x2) (hn2 : x2 ≠ 46)
    (hNe : x1 ≠ x2) :
    Name.mkSimple s!"fir_ext_{(Lean.Name.str (Lean.Name.str .anonymous a1) b1).toString.replace "." "_"}" ≠
    Name.mkSimple s!"fir_ext_{(Lean.Name.str (Lean.Name.str .anonymous a2) b2).toString.replace "." "_"}" := by
  intro hEq
  unfold Name.mkSimple at hEq
  injection hEq with _ hStr
  have h1 := extName_byte8 a1 b1 x1 ha1 hx1 hn1
  have h2 := extName_byte8 a2 b2 x2 ha2 hx2 hn2
  rw [hStr] at h1
  rw [h1] at h2
  exact hNe (Option.some.inj h2)

private theorem escape_Array : Lean.Name.escapePart "Array" false = some "Array" :=
  simple_escapePart "Array" (by decide) (by cbv) (by cbv)
private theorem escape_Int : Lean.Name.escapePart "Int" false = some "Int" :=
  simple_escapePart "Int" (by decide) (by cbv) (by cbv)
private theorem escape_Nat : Lean.Name.escapePart "Nat" false = some "Nat" :=
  simple_escapePart "Nat" (by decide) (by cbv) (by cbv)
private theorem escape_UInt8 : Lean.Name.escapePart "UInt8" false = some "UInt8" :=
  simple_escapePart "UInt8" (by decide) (by cbv) (by cbv)
private theorem escape_UInt16 : Lean.Name.escapePart "UInt16" false = some "UInt16" :=
  simple_escapePart "UInt16" (by decide) (by cbv) (by cbv)
private theorem escape_UInt32 : Lean.Name.escapePart "UInt32" false = some "UInt32" :=
  simple_escapePart "UInt32" (by decide) (by cbv) (by cbv)
private theorem escape_UInt64 : Lean.Name.escapePart "UInt64" false = some "UInt64" :=
  simple_escapePart "UInt64" (by decide) (by cbv) (by cbv)
private theorem escape_USize : Lean.Name.escapePart "USize" false = some "USize" :=
  simple_escapePart "USize" (by decide) (by cbv) (by cbv)

private theorem boundsFunction_is_arrayExt {h : Fir.Wasm.Function}
    (mem : h ∈ ResidentArray.boundsFunctions) :
    ∃ b : String, h.name = ResidentArray.externalName (Name.str (Name.str .anonymous "Array") b) := by
  have hNames : ResidentArray.boundsFunctions.toList.map (·.name) =
      [ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!,
       ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!] := rfl
  have hMem : h.name ∈ ResidentArray.boundsFunctions.toList.map (·.name) :=
    List.mem_map.mpr ⟨h, Array.mem_toList_iff.mpr mem, rfl⟩
  rw [hNames] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with hEq | hEq | hEq | hEq | hEq | hEq
  · exact ⟨"get!InternalBorrowed", hEq⟩
  · exact ⟨"get!Internal", hEq⟩
  · exact ⟨"set!", hEq⟩
  · exact ⟨"get!InternalBorrowed", hEq⟩
  · exact ⟨"get!Internal", hEq⟩
  · exact ⟨"set!", hEq⟩

private theorem numericExtDecl_is_intOrNat {d : Name}
    (mem : d ∈ ResidentNumeric.externalDeclarations) :
    (∃ b : String, d = Name.str (Name.str .anonymous "Int") b) ∨
    (∃ b : String, d = Name.str (Name.str .anonymous "Nat") b) := by
  have hList : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub, `Int.add,
       `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := rfl
  have hIn : d ∈ ResidentNumeric.externalDeclarations.toList := Array.mem_toList_iff.mpr mem
  rw [hList] at hIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
  rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨"ofNat", rfl⟩
  · exact .inl ⟨"decLt", rfl⟩
  · exact .inl ⟨"natAbs", rfl⟩
  · exact .inl ⟨"sub", rfl⟩
  · exact .inr ⟨"add", rfl⟩
  · exact .inr ⟨"decEq", rfl⟩
  · exact .inr ⟨"sub", rfl⟩
  · exact .inl ⟨"add", rfl⟩
  · exact .inr ⟨"decLt", rfl⟩
  · exact .inr ⟨"decLe", rfl⟩
  · exact .inl ⟨"negSucc", rfl⟩
  · exact .inl ⟨"neg", rfl⟩
  · exact .inl ⟨"decEq", rfl⟩
  · exact .inl ⟨"decLe", rfl⟩

private theorem free_of_byte4 {s : String} (b : UInt8)
    (h1 : Name.mkSimple s ≠ ResidentAllocator.rewindName)
    (h2 : Name.mkSimple s ≠ ResidentPanicReport.appendBoundsName)
    (h4 : s.toByteArray[4]? = some b) (hNe : b ≠ 101) :
    Free (Name.mkSimple s) :=
  ⟨h1, h2, fun h mem hEq => by
    obtain ⟨meth, hHName⟩ := boundsFunction_is_arrayExt mem
    rw [hHName] at hEq
    exact simple_ne_ext_of_byte4 h4 hNe hEq.symm⟩

private theorem isHelper_of_byte4 {s : String} (b : UInt8)
    (hPre : "fir_".toList.isPrefixOf s.toList = true)
    (h4 : s.toByteArray[4]? = some b) (hNe : b ≠ 101) :
    isHelper (Name.mkSimple s) = true := by
  simp only [isHelper, hPre, Bool.true_and, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  intro hC
  obtain ⟨d, _, hEq⟩ := Array.mem_map.mp (Array.contains_iff_mem.mp hC)
  exact simple_ne_ext_of_byte4 h4 hNe hEq.symm

private theorem free_of_uExt (a b : String)
    (ha : Lean.Name.escapePart a false = some a)
    (hByte : a.toByteArray[0]? = some 85) :
    Free (Name.mkSimple s!"fir_ext_{(Name.str (Name.str .anonymous a) b).toString.replace "." "_"}") := by
  refine ⟨?_, ?_, ?_⟩
  · exact (simple_ne_ext_of_byte4 (s := "fir_heap_rewind") (b := 104) (by decide) (by decide)).symm
  · exact (simple_ne_ext_of_byte4 (s := "fir_panic_report_append_bounds") (b := 112) (by decide) (by decide)).symm
  · intro h mem hEq
    obtain ⟨meth, hHName⟩ := boundsFunction_is_arrayExt mem
    rw [hHName] at hEq
    exact ext_ne_ext_of_byte8 (x1 := 85) (x2 := 65) ha hByte (by decide)
      escape_Array (by decide) (by decide) (by decide) hEq.symm

private theorem isHelper_of_uExt (a b : String)
    (ha : Lean.Name.escapePart a false = some a)
    (hByte : a.toByteArray[0]? = some 85) :
    isHelper (Name.mkSimple s!"fir_ext_{(Name.str (Name.str .anonymous a) b).toString.replace "." "_"}") = true := by
  have hPre : "fir_".toList.isPrefixOf
      (toString "fir_ext_" ++ toString ((Name.str (Name.str .anonymous a) b).toString.replace "." "_")).toList = true := by
    change "fir_".toList.isPrefixOf ("fir_ext_" ++ _).toList = true
    simp [String.toList_append]
  simp only [isHelper, hPre, Bool.true_and, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  intro hC
  obtain ⟨d, hDMem, hEq⟩ := Array.mem_map.mp (Array.contains_iff_mem.mp hC)
  rcases numericExtDecl_is_intOrNat hDMem with ⟨meth, rfl⟩ | ⟨meth, rfl⟩
  · exact ext_ne_ext_of_byte8 (x1 := 85) (x2 := 73) ha hByte (by decide)
      escape_Int (by decide) (by decide) (by decide) hEq.symm
  · exact ext_ne_ext_of_byte8 (x1 := 85) (x2 := 78) ha hByte (by decide)
      escape_Nat (by decide) (by decide) (by decide) hEq.symm

theorem bigNumericNatGroup_settled : ∀ f ∈ bigNumericNatGroup, Settled f := by
  intro f mem
  simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide +kernel, calls_of_callsOnlyB (p := isBigNumericNatName) (fun n hn => ?_) _ (by decide +kernel), by decide +kernel⟩
    simp only [isBigNumericNatName, Bool.or_eq_true, beq_iff_eq] at hn
    rcases hn with ((rfl | rfl) | rfl) | rfl <;>
      exact isHelper_of_byte4 98 (by decide) (by decide) (by decide)

theorem bigNumericNatGroup_calls_self :
    ∀ f ∈ bigNumericNatGroup, Calls (fun n => ∃ g ∈ bigNumericNatGroup, g.name = n) f.body := by
  intro f mem
  simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals
    exact calls_of_callsOnlyB (p := isBigNumericNatName) (fun _ h => mem_bigNumericNatGroup_of_name h) _ (by decide +kernel)

theorem bigNumericNatGroup_group : Group bigNumericNatGroup :=
  fun f mem => ⟨bigNumericNatGroup_settled f mem, bigNumericNatGroup_calls_self f mem⟩

theorem bigNumericNatGroup_free : ∀ f ∈ bigNumericNatGroup, Free f.name := by
  intro f mem
  simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
    exact free_of_byte4 98 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem bigNumericNatGroup_still : ∀ f ∈ bigNumericNatGroup, Still f.body := by
  intro f mem
  simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact still_of_stillB _ (by decide +kernel)

theorem bigNumericNatGroup_real :
    ∀ f ∈ bigNumericNatGroup, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f mem
  simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, isHelper_of_byte4 98 (by decide) (by decide) (by decide)⟩

theorem validateCommon_terminal :
    Linker.terminal ResidentBigNumeric.validateCommonFunction.body = [] := by decide +kernel

private theorem NonAllocNatConv.helperFn_name_uExt (k : NonAllocNatConv) :
    ∃ a b : String, Lean.Name.escapePart a false = some a ∧ a.toByteArray[0]? = some 85 ∧
      k.helperFn.name =
        Name.mkSimple s!"fir_ext_{(Name.str (Name.str .anonymous a) b).toString.replace "." "_"}" := by
  cases k with
  | uint8OfBitVec  => exact ⟨"UInt8",  "ofBitVec", escape_UInt8,  by decide, rfl⟩
  | uint8OfNat     => exact ⟨"UInt8",  "ofNat",    escape_UInt8,  by decide, rfl⟩
  | uint8OfNatLT   => exact ⟨"UInt8",  "ofNatLT",  escape_UInt8,  by decide, rfl⟩
  | uint16OfNat    => exact ⟨"UInt16", "ofNat",    escape_UInt16, by decide, rfl⟩
  | uint32OfBitVec => exact ⟨"UInt32", "ofBitVec", escape_UInt32, by decide, rfl⟩
  | uint32OfNat    => exact ⟨"UInt32", "ofNat",    escape_UInt32, by decide, rfl⟩
  | uint32OfNatLT  => exact ⟨"UInt32", "ofNatLT",  escape_UInt32, by decide, rfl⟩
  | uint64OfBitVec => exact ⟨"UInt64", "ofBitVec", escape_UInt64, by decide, rfl⟩
  | uint64OfNat    => exact ⟨"UInt64", "ofNat",    escape_UInt64, by decide, rfl⟩
  | uint64OfNatLT  => exact ⟨"UInt64", "ofNatLT",  escape_UInt64, by decide, rfl⟩
  | usizeOfNat     => exact ⟨"USize",  "ofNat",    escape_USize,  by decide, rfl⟩
  | usizeOfNatLT   => exact ⟨"USize",  "ofNatLT",  escape_USize,  by decide, rfl⟩

mutual
private theorem noSelfTail_of_callsNe {f : Fir.Wasm.Function} :
    ∀ p : List Fir.Wasm.Instruction, Calls (fun n => n ≠ f.name) p →
      containsDirectSelfTailCall f p = false
  | p, h => by
    rw [containsDirectSelfTailCall.eq_def]
    split
    · next callee =>
      rw [Calls, CallsOne] at h
      exact beq_false_of_ne h.1
    · next callee _ _ =>
      rw [Calls, CallsOne] at h
      simp [beq_false_of_ne h.1]
    · next i rest _ _ =>
      rw [Calls] at h
      rw [noSelfTailOne_of_callsNe i h.1, noSelfTail_of_callsNe rest h.2]
      rfl
    · rfl
termination_by p => sizeOf p

private theorem noSelfTailOne_of_callsNe {f : Fir.Wasm.Function} :
    ∀ i : Fir.Wasm.Instruction, CallsOne (fun n => n ≠ f.name) i →
      instructionContainsDirectSelfTailCall f i = false
  | i, h => by
    cases i
    case block l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case loop l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case ifElse a b =>
      rw [CallsOne] at h
      simp only [instructionContainsDirectSelfTailCall]
      rw [noSelfTail_of_callsNe a h.1, noSelfTail_of_callsNe b h.2]; rfl
    all_goals simp only [instructionContainsDirectSelfTailCall]
termination_by i => sizeOf i
end

theorem NonAllocNatConv.helperFn_settled (k : NonAllocNatConv) : Settled k.helperFn := by
  obtain ⟨a, b, ha, hByte, hNameEq⟩ := k.helperFn_name_uExt
  have hName : k.helperFn.name ≠ ResidentAllocator.rewindName := by
    rw [hNameEq]
    exact (simple_ne_ext_of_byte4 (s := "fir_heap_rewind") (b := 104) (by decide) (by decide)).symm
  have hBN : Calls (fun n => isBigNumericNatName n = true) k.helperFn.body := by
    cases k <;> exact calls_of_callsOnlyB (fun _ h => h) _ (by decide +kernel)
  have hCalls : Calls (fun n => isHelper n = true) k.helperFn.body :=
    hBN.imp (fun n hn => by
      simp only [isBigNumericNatName, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with ((rfl | rfl) | rfl) | rfl <;>
        exact isHelper_of_byte4 98 (by decide) (by decide) (by decide)) _
  have hNeSelf : Calls (fun n => n ≠ k.helperFn.name) k.helperFn.body :=
    hBN.imp (fun n hn => by
      rw [hNameEq]
      simp only [isBigNumericNatName, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with ((rfl | rfl) | rfl) | rfl <;>
        exact simple_ne_ext_of_byte4 (b := 98) (by decide) (by decide)) _
  exact ⟨hName, hCalls, noSelfTail_of_callsNe k.helperFn.body hNeSelf⟩

theorem NonAllocNatConv.helperFn_free (k : NonAllocNatConv) : Free k.helperFn.name := by
  obtain ⟨a, b, ha, hByte, hNameEq⟩ := k.helperFn_name_uExt
  rw [hNameEq]
  exact free_of_uExt a b ha hByte

theorem NonAllocNatConv.helperFn_still (k : NonAllocNatConv) : Still k.helperFn.body := by
  cases k <;> exact still_of_stillB _ (by decide +kernel)

theorem NonAllocNatConv.helperFn_real (k : NonAllocNatConv) :
    k.helperFn.body ≠ [] ∧ isHelper k.helperFn.name = true := by
  obtain ⟨a, b, ha, hByte, hNameEq⟩ := k.helperFn_name_uExt
  refine ⟨by cases k <;> decide +kernel, ?_⟩
  rw [hNameEq]
  exact isHelper_of_uExt a b ha hByte

theorem NonAllocNatConv.helperFn_terminal_fixedWidth {k : NonAllocNatConv}
    (hFW : k.isFixedWidth = true) :
    Linker.terminal k.helperFn.body = [] := by
  cases k <;> first | decide +kernel | (simp [NonAllocNatConv.isFixedWidth] at hFW)

theorem NonAllocNatConv.helperFn_calls_bigNumeric (k : NonAllocNatConv) :
    Calls (fun n => ∃ g ∈ bigNumericNatGroup, g.name = n) k.helperFn.body := by
  cases k <;> exact calls_of_callsOnlyB (fun _ h => mem_bigNumericNatGroup_of_name h) _ (by decide +kernel)

theorem NonAllocNatConv.group (k : NonAllocNatConv) :
    Group (k.helperFn :: bigNumericNatGroup) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | memG
  · refine ⟨k.helperFn_settled, ?_⟩
    exact (k.helperFn_calls_bigNumeric).imp
      (fun _ ⟨g, mg, eq⟩ => ⟨g, List.mem_cons_of_mem _ mg, eq⟩) _
  · refine ⟨bigNumericNatGroup_settled f memG, ?_⟩
    exact (bigNumericNatGroup_calls_self f memG).imp
      (fun _ ⟨g, mg, eq⟩ => ⟨g, List.mem_cons_of_mem _ mg, eq⟩) _

theorem NonAllocNatConv.not_flat (k : NonAllocNatConv) : ¬ Flat k.declName := by
  rintro ⟨s, hEq⟩
  cases k <;> cases hEq

theorem NonAllocNatConv.not_panic (k : NonAllocNatConv) :
    k.declName ≠ ResidentPanicReport.panicFunction.name := by
  cases k <;> decide

theorem AllocNatConv.not_flat (a : AllocNatConv) : ¬ Flat a.declName := by
  rintro ⟨s, hEq⟩
  cases a <;> cases hEq

private theorem AllocNatConv.helperFn_name_uExt (a : AllocNatConv) :
    ∃ p b : String, Lean.Name.escapePart p false = some p ∧ p.toByteArray[0]? = some 85 ∧
      a.helperFn.name =
        Name.mkSimple s!"fir_ext_{(Name.str (Name.str .anonymous p) b).toString.replace "." "_"}" := by
  cases a with
  | uint32ToNat => exact ⟨"UInt32", "toNat", escape_UInt32, by decide, rfl⟩
  | uint64ToNat => exact ⟨"UInt64", "toNat", escape_UInt64, by decide, rfl⟩
  | usizeToNat  => exact ⟨"USize",  "toNat", escape_USize,  by decide, rfl⟩

theorem AllocNatConv.helperFn_free (a : AllocNatConv) : Free a.helperFn.name := by
  obtain ⟨p, b, hp, hByte, hNameEq⟩ := a.helperFn_name_uExt
  rw [hNameEq]
  exact free_of_uExt p b hp hByte

theorem AllocNatConv.helperFn_still (a : AllocNatConv) : Still a.helperFn.body := by
  cases a <;> exact still_of_stillB _ (by decide +kernel)

theorem AllocNatConv.helperFn_settled (a : AllocNatConv) : Settled a.helperFn := by
  obtain ⟨p, b, hp, hByte, hNameEq⟩ := a.helperFn_name_uExt
  have hName : a.helperFn.name ≠ ResidentAllocator.rewindName := by
    rw [hNameEq]
    exact (simple_ne_ext_of_byte4 (s := "fir_heap_rewind") (b := 104) (by decide) (by decide)).symm
  have hNA : Calls (fun n => isNumericAllocNatName n = true) a.helperFn.body := by
    cases a <;> exact calls_of_callsOnlyB (fun _ h => h) _ (by decide +kernel)
  have hCalls : Calls (fun n => isHelper n = true) a.helperFn.body :=
    hNA.imp (fun n hn => by
      simp only [isNumericAllocNatName, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with ((rfl | rfl) | rfl) | rfl
      · exact isHelper_of_byte4 104 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 104 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 110 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 110 (by decide) (by decide) (by decide)) _
  have hNeSelf : Calls (fun n => n ≠ a.helperFn.name) a.helperFn.body :=
    hNA.imp (fun n hn => by
      rw [hNameEq]
      simp only [isNumericAllocNatName, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with ((rfl | rfl) | rfl) | rfl
      · exact simple_ne_ext_of_byte4 (b := 104) (by decide) (by decide)
      · exact simple_ne_ext_of_byte4 (b := 104) (by decide) (by decide)
      · exact simple_ne_ext_of_byte4 (b := 110) (by decide) (by decide)
      · exact simple_ne_ext_of_byte4 (b := 110) (by decide) (by decide)) _
  exact ⟨hName, hCalls, noSelfTail_of_callsNe a.helperFn.body hNeSelf⟩

theorem AllocNatConv.helperFn_real (a : AllocNatConv) :
    a.helperFn.body ≠ [] ∧ isHelper a.helperFn.name = true := by
  obtain ⟨p, b, hp, hByte, hNameEq⟩ := a.helperFn_name_uExt
  refine ⟨by cases a <;> decide +kernel, ?_⟩
  rw [hNameEq]
  exact isHelper_of_uExt p b hp hByte

theorem AllocNatConv.helperFn_calls_numericAlloc (a : AllocNatConv) (g : Nat) :
    Calls (fun n => ∃ h ∈ numericAllocNatGroup g, h.name = n) a.helperFn.body := by
  cases a <;> exact calls_of_callsOnlyB (fun _ h => mem_numericAllocNatGroup_of_name g h) _ (by decide +kernel)

theorem numericAllocNatGroup_settled (g : Nat) : ∀ f ∈ numericAllocNatGroup g, Settled f := by
  intro f mem
  simp only [numericAllocNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨by show ResidentAllocator.oomTrapName ≠ _; decide +kernel, ?_, ?_⟩
    · simp [ResidentAllocator.oomTrapFunction, Calls, CallsOne]
    · simp [ResidentAllocator.oomTrapFunction, containsDirectSelfTailCall,
        instructionContainsDirectSelfTailCall]
  · exact allocateFunction_settled g
  · refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    have hNA : Calls (fun n => isNumericAllocNatName n = true) ResidentNumeric.allocateOneLimbFunction.body :=
      calls_of_callsOnlyB (fun _ h => h) _ (by decide +kernel)
    exact hNA.imp (fun n hn => by
      simp only [isNumericAllocNatName, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with ((rfl | rfl) | rfl) | rfl
      · exact isHelper_of_byte4 104 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 104 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 110 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 110 (by decide) (by decide) (by decide)) _
  · refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    have hNA : Calls (fun n => isNumericAllocNatName n = true) ResidentNumeric.makeNaturalFunction.body :=
      calls_of_callsOnlyB (fun _ h => h) _ (by decide +kernel)
    exact hNA.imp (fun n hn => by
      simp only [isNumericAllocNatName, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with ((rfl | rfl) | rfl) | rfl
      · exact isHelper_of_byte4 104 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 104 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 110 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 110 (by decide) (by decide) (by decide)) _

theorem numericAllocNatGroup_free (g : Nat) : ∀ f ∈ numericAllocNatGroup g, Free f.name := by
  intro f mem
  simp only [numericAllocNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · show Free ResidentAllocator.oomTrapName
    exact free_of_byte4 104 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · show Free ResidentAllocator.allocateName
    exact free_of_byte4 104 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact free_of_byte4 110 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact free_of_byte4 110 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem numericAllocNatGroup_real (g : Nat) :
    ∀ f ∈ numericAllocNatGroup g, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f mem
  simp only [numericAllocNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨by simp [ResidentAllocator.oomTrapFunction],
      isHelper_of_byte4 104 (by decide) (by decide) (by decide)⟩
  · exact allocateFunction_real g
  · exact ⟨by decide +kernel, isHelper_of_byte4 110 (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide +kernel, isHelper_of_byte4 110 (by decide) (by decide) (by decide)⟩

theorem numericAllocNatGroup_group (g : Nat) : Group (numericAllocNatGroup g) := by
  intro f mem
  refine ⟨numericAllocNatGroup_settled g f mem, ?_⟩
  simp only [numericAllocNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · simp [ResidentAllocator.oomTrapFunction, Calls, CallsOne]
  · exact Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)
  · exact calls_of_callsOnlyB (fun _ h => mem_numericAllocNatGroup_of_name g h) _ (by decide +kernel)
  · exact calls_of_callsOnlyB (fun _ h => mem_numericAllocNatGroup_of_name g h) _ (by decide +kernel)

theorem AllocNatConv.group (a : AllocNatConv) (g : Nat) :
    Group (a.helperFn :: numericAllocNatGroup g) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | memG
  · refine ⟨a.helperFn_settled, ?_⟩
    exact (a.helperFn_calls_numericAlloc g).imp
      (fun _ ⟨h, mh, eq⟩ => ⟨h, List.mem_cons_of_mem _ mh, eq⟩) _
  · refine ⟨numericAllocNatGroup_settled g f memG, ?_⟩
    exact (numericAllocNatGroup_group g f memG).2.imp
      (fun _ ⟨h, mh, eq⟩ => ⟨h, List.mem_cons_of_mem _ mh, eq⟩) _

/-! ## 2. Call-graph pruning survival and `BigNumericNatHelpers.of_decoded` -/

/-- Decidable check that `.call (.declaration target)` occurs somewhere inside an
instruction list. -/
private def mentionsDecl (target : Name) : List Fir.Wasm.Instruction → Bool
  | [] => false
  | i :: is => mentionsDeclOne target i || mentionsDecl target is
where
  mentionsDeclOne (target : Name) : Fir.Wasm.Instruction → Bool
    | .call (.declaration n) => n == target
    | .block _ b | .loop _ b => mentionsDecl target b
    | .ifElse a b => mentionsDecl target a || mentionsDecl target b
    | _ => false

-- If `FirTalos.instructions sm fn labels is = .ok prog` and `mentionsDecl target is = true`,
-- then `FirTalos.callIndex? sm (.declaration target)` succeeds (`isSome`).
mutual
private theorem callIndex_some_of_mentionsDecl {sm : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : Name} :
    ∀ (labels : FirTalos.LabelContext) (is : List Fir.Wasm.Instruction) (prog : Wasm.Program),
      FirTalos.instructions sm fn labels is = .ok prog →
      mentionsDecl target is = true →
      ∃ idx, FirTalos.callIndex? sm (.declaration target) = some idx
  | _, [], _, _, hM => by simp [mentionsDecl] at hM
  | labels, i :: rest, prog, hOk, hM => by
    simp only [FirTalos.instructions, Bind.bind, Except.bind, pure, Except.pure] at hOk
    cases h1 : FirTalos.instruction sm fn labels i with
    | error e => rw [h1] at hOk; cases hOk
    | ok p1 =>
      rw [h1] at hOk
      cases h2 : FirTalos.instructions sm fn labels rest with
      | error e => rw [h2] at hOk; cases hOk
      | ok p2 =>
        simp only [mentionsDecl, Bool.or_eq_true] at hM
        rcases hM with hOne | hRest
        · exact callIndex_some_of_mentionsDeclOne labels i p1 h1 hOne
        · exact callIndex_some_of_mentionsDecl labels rest p2 h2 hRest
termination_by _ is _ _ _ => sizeOf is

private theorem callIndex_some_of_mentionsDeclOne {sm : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : Name} :
    ∀ (labels : FirTalos.LabelContext) (i : Fir.Wasm.Instruction) (p : Wasm.Instruction),
      FirTalos.instruction sm fn labels i = .ok p →
      mentionsDecl.mentionsDeclOne target i = true →
      ∃ idx, FirTalos.callIndex? sm (.declaration target) = some idx
  | labels, i, p, hOk, hM => by
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        have hEq : n = target := eq_of_beq hM
        subst hEq
        simp only [FirTalos.instruction] at hOk
        cases hIdx : FirTalos.callIndex? sm (.declaration n) with
        | none => simp [hIdx] at hOk
        | some idx => exact ⟨idx, rfl⟩
      | runtime _ => simp [mentionsDecl.mentionsDeclOne] at hM
    | block lbl body =>
      simp only [FirTalos.instruction, Bind.bind, Except.bind] at hOk
      cases hB : FirTalos.instructions sm fn (some lbl :: labels) body with
      | error e => rw [hB] at hOk; cases hOk
      | ok pb => exact callIndex_some_of_mentionsDecl (some lbl :: labels) body pb hB hM
    | loop lbl body =>
      simp only [FirTalos.instruction, Bind.bind, Except.bind] at hOk
      cases hB : FirTalos.instructions sm fn (some lbl :: labels) body with
      | error e => rw [hB] at hOk; cases hOk
      | ok pb => exact callIndex_some_of_mentionsDecl (some lbl :: labels) body pb hB hM
    | ifElse tb eb =>
      simp only [FirTalos.instruction, Bind.bind, Except.bind] at hOk
      cases hT : FirTalos.instructions sm fn (none :: labels) tb with
      | error e => rw [hT] at hOk; cases hOk
      | ok pt =>
        rw [hT] at hOk
        cases hE : FirTalos.instructions sm fn (none :: labels) eb with
        | error e => rw [hE] at hOk; cases hOk
        | ok pe =>
          simp only [mentionsDecl.mentionsDeclOne, Bool.or_eq_true] at hM
          rcases hM with hMt | hMe
          · exact callIndex_some_of_mentionsDecl (none :: labels) tb pt hT hMt
          · exact callIndex_some_of_mentionsDecl (none :: labels) eb pe hE hMe
    | _ => simp [mentionsDecl.mentionsDeclOne] at hM
termination_by _ i _ _ _ => sizeOf i
end

/-- In any closed `Decoded` module, any declaration mentioned in the body of a
function `f ∈ linked.functions` must itself exist in `linked.functions`. -/
theorem mem_functions_of_mentionsDecl {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    {f : Fir.Wasm.Function} (hMem : f ∈ linked.functions)
    {target : Name} (hMentions : mentionsDecl target f.body = true) :
    ∃ g ∈ linked.functions, g.name = target := by
  obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hMem
  obtain ⟨adapted, _, hFn⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAt)
  unfold FirTalos.function at hFn
  cases hIns : FirTalos.instructions linked f [] f.body with
  | error e => simp [hIns, Bind.bind, Except.bind] at hFn
  | ok prog =>
    obtain ⟨idx, hIdx⟩ := callIndex_some_of_mentionsDecl [] f.body prog hIns hMentions
    obtain ⟨g, _, _, hGMem, hGName, _, _⟩ := decoded_func_of_callIndex d hIdx
    exact ⟨g, hGMem, hGName⟩

private theorem NonAllocNatConv.mentions_validateNatural (k : NonAllocNatConv) :
    mentionsDecl ResidentBigNumeric.validateNaturalName k.helperFn.body = true := by
  cases k <;> decide

private theorem validateNatural_mentions_validateCommon :
    mentionsDecl ResidentBigNumeric.validateCommonName
      ResidentBigNumeric.validateNaturalFunction.body = true := by decide

private theorem validateNatural_mentions_naturalLow :
    mentionsDecl ResidentBigNumeric.naturalLowName
      ResidentBigNumeric.validateNaturalFunction.body = true := by decide

private theorem validateNatural_mentions_naturalHigh :
    mentionsDecl ResidentBigNumeric.naturalHighName
      ResidentBigNumeric.validateNaturalFunction.body = true := by decide

/-- Helper lemma: moving a `Free`, `Still` function through `Ends x out d ρ`
when a function of the same name survives in `out.functions`. -/
private theorem ends_same_of_has {x out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {ρ : Nat → Nat}
    (ends : Ends x out d ρ) {f : Fir.Wasm.Function}
    (hHas : ∃ g ∈ x.functions, Same f g)
    (hFree : Free f.name) (hStill : Still f.body)
    (hThere : ∃ g ∈ out.functions, g.name = f.name) :
    ∃ g ∈ out.functions, Same f g := by
  obtain ⟨l, last, _, moves, _⟩ := ends
  obtain ⟨g, hMemX, hSame⟩ := hHas
  obtain ⟨h, hMemOut, hName⟩ := hThere
  obtain ⟨k, hMemR, hNameR⟩ := reserveRange_names last hMemOut
  have hBack : ∃ m ∈ l.functions, m.name = f.name := by
    rcases installBounds_names hMemR with hBad | ⟨m, hMemL, hEqL⟩
    · exact absurd ((hName.symm.trans hNameR.symm).trans hBad) hFree.2.1
    · exact ⟨m, hMemL, hEqL.trans (hNameR.trans hName)⟩
  obtain ⟨m, hMemL, hNameL⟩ := hBack
  have hAtL := moves g hMemX ⟨m, hMemL, hNameL.trans hSame.name.symm⟩
  have hMoved : Moved ρ f { g with body := Linker.regl ρ g.body } :=
    ⟨hSame.name, hSame.params, hSame.results, hSame.locals, by dsimp only; rw [hSame.body]⟩
  have hFreeG : Free g.name := by rw [hSame.name]; exact hFree
  have hMemOut' : { g with body := Linker.regl ρ g.body } ∈ out.functions :=
    reserveRange_keeps last (installBounds_keeps _ _ hAtL hFreeG) hFreeG.1
  exact ⟨{ g with body := Linker.regl ρ g.body }, hMemOut', moved_same_of_still hMoved hStill⟩

/-- Automatic pruning survival for `bigNumericNatGroup`: if `x` held
`bigNumericNatGroup`, `Ends x linked dP ρ` produced `linked`, and ANY
`NonAllocNatConv` helper survives in `linked.functions`, then ALL FOUR helpers
of `bigNumericNatGroup` survive in `linked.functions`! -/
theorem bigNumericNatGroup_survives_of_caller
    {x linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {dP : ResidentPanicReport.Descriptor} {ρ : Nat → Nat}
    (d : Decoded linked bytes rows decoded)
    (hHasX : Has x.functions bigNumericNatGroup)
    (ends : Ends x linked dP ρ)
    (k : NonAllocNatConv)
    {actual : Fir.Wasm.Function}
    (hActMem : actual ∈ linked.functions)
    (hActSame : Same k.helperFn actual) :
    Has linked.functions bigNumericNatGroup := by
  have hValNatThere : ∃ g ∈ linked.functions, g.name = ResidentBigNumeric.validateNaturalName :=
    mem_functions_of_mentionsDecl d hActMem (by rw [hActSame.body]; exact k.mentions_validateNatural)
  have hValNatSame : ∃ g ∈ linked.functions, Same ResidentBigNumeric.validateNaturalFunction g :=
    ends_same_of_has ends
      (hHasX ResidentBigNumeric.validateNaturalFunction (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup]))
      hValNatThere
  obtain ⟨vnFn, hVnMem, hVnSame⟩ := hValNatSame
  have hComThere : ∃ g ∈ linked.functions, g.name = ResidentBigNumeric.validateCommonName :=
    mem_functions_of_mentionsDecl d hVnMem (by rw [hVnSame.body]; exact validateNatural_mentions_validateCommon)
  have hLowThere : ∃ g ∈ linked.functions, g.name = ResidentBigNumeric.naturalLowName :=
    mem_functions_of_mentionsDecl d hVnMem (by rw [hVnSame.body]; exact validateNatural_mentions_naturalLow)
  have hHighThere : ∃ g ∈ linked.functions, g.name = ResidentBigNumeric.naturalHighName :=
    mem_functions_of_mentionsDecl d hVnMem (by rw [hVnSame.body]; exact validateNatural_mentions_naturalHigh)
  intro f mem
  simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ends_same_of_has ends
      (hHasX _ (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup])) hComThere
  · exact ⟨vnFn, hVnMem, hVnSame⟩
  · exact ends_same_of_has ends
      (hHasX _ (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup])) hLowThere
  · exact ends_same_of_has ends
      (hHasX _ (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
      (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup])) hHighThere

/-- When `f.locals = #[]`, `Same f k` forces literal equality `k = f`. -/
private theorem eq_of_same_empty_locals {f k : Fir.Wasm.Function}
    (hLoc : f.locals = #[]) (hSame : Same f k) : k = f := by
  have hKLoc : k.locals = #[] := by
    have h := hSame.locals
    rw [hLoc] at h
    have hNil : k.locals.toList = [] := List.map_eq_nil_iff.mp h
    cases hk : k.locals with
    | mk ls =>
      rw [hk] at hNil
      change ls = [] at hNil
      subst hNil; rfl
  cases f; cases k
  simp only [Fir.Wasm.Function.mk.injEq]
  exact ⟨hSame.name, hSame.params, hSame.results, hKLoc.trans hLoc.symm, hSame.body⟩

private theorem checkInstructions_append {ctx : Fir.Wasm.CheckContext}
    {s : Option Fir.Wasm.OperandStack} {xs ys : List Fir.Wasm.Instruction}
    {f1 f2 : Fir.Wasm.Flow}
    (h1 : Fir.Wasm.checkInstructions ctx s xs = .ok f1)
    (h2 : Fir.Wasm.checkInstructions ctx f1.fallthrough ys = .ok f2) :
    Fir.Wasm.checkInstructions ctx s (xs ++ ys) =
      .ok { fallthrough := f2.fallthrough, branches := f1.branches ++ f2.branches } := by
  induction xs generalizing s f1 with
  | nil =>
    rw [Fir.Wasm.checkInstructions] at h1; cases h1
    simpa using h2
  | cons x rest ih =>
    rw [List.cons_append, Fir.Wasm.checkInstructions_cons]
    rw [Fir.Wasm.checkInstructions_cons] at h1
    cases hx : Fir.Wasm.checkInstruction ctx s x with
    | error e => rw [hx] at h1; cases h1
    | ok fx =>
      rw [hx] at h1
      simp only [Bind.bind, Except.bind] at h1 ⊢
      cases hr : Fir.Wasm.checkInstructions ctx fx.fallthrough rest with
      | error e => rw [hr] at h1; cases h1
      | ok fr =>
        rw [hr] at h1
        simp only [pure, Except.pure, Except.ok.injEq] at h1
        subst h1
        simp only [ih hr h2, pure, Except.pure, List.append_assoc]

private theorem checkInstructions_append_nil {ctx : Fir.Wasm.CheckContext}
    {s s1 s2 : Option Fir.Wasm.OperandStack} {xs ys : List Fir.Wasm.Instruction}
    (h1 : Fir.Wasm.checkInstructions ctx s xs = .ok { fallthrough := s1 })
    (h2 : Fir.Wasm.checkInstructions ctx s1 ys = .ok { fallthrough := s2 }) :
    Fir.Wasm.checkInstructions ctx s (xs ++ ys) = .ok { fallthrough := s2 } :=
  checkInstructions_append h1 h2

private theorem i32_beq_self : (Fir.Wasm.ValueType.i32 == Fir.Wasm.ValueType.i32) = true := rfl

private theorem checkInstructions_load32 {ctx : Fir.Wasm.CheckContext}
    (hMem : ctx.module.memory.isSome = true)
    {v : FVarId} (hv : ctx.localKind? v = some .tobject)
    (off : Nat) (st : Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstructions ctx (some st) (load32 v off) =
      .ok { fallthrough := some (st ++ [.uint32]) } := by
  simp [load32, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hv,
    checkLoadPhysical, hMem, Option.mapM, Fir.Wasm.AbiKind.valueType, i32_beq_self,
    Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem leanCompatible_refl (k : Fir.Wasm.AbiKind) : k.leanCompatible k = true := by
  cases k <;> rfl

private theorem stackMatches_refl (s : Fir.Wasm.OperandStack) :
    Fir.Wasm.stackMatches s s = true := by
  unfold Fir.Wasm.stackMatches
  simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, Prod.forall]
  intro a b hMem
  induction s with
  | nil => simp at hMem
  | cons x xs ih =>
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hMem
    rcases hMem with ⟨h1, h2⟩ | hTail
    · subst h1; subst h2; exact leanCompatible_refl _
    · exact ih hTail

private theorem checkInstructions_ifElse_none {ctx : Fir.Wasm.CheckContext}
    {st : Fir.Wasm.OperandStack} {t e : List Fir.Wasm.Instruction}
    (ht : Fir.Wasm.checkInstructions ctx (some st) t = .ok { fallthrough := none })
    (he : Fir.Wasm.checkInstructions ctx (some st) e = .ok { fallthrough := none }) :
    Fir.Wasm.checkInstructions ctx (some (st ++ [.uint32])) [.ifElse t e] =
      .ok { fallthrough := none } := by
  simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, Fir.Wasm.popKinds,
    Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines,
    Fir.Wasm.mergeFallthrough, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
    ht, he]

private theorem stackEquivalent_refl (s : Fir.Wasm.OperandStack) :
    Fir.Wasm.stackEquivalent s s = true := by
  simp [Fir.Wasm.stackEquivalent, stackMatches_refl]

private theorem checkInstructions_equalsConst {ctx : Fir.Wasm.CheckContext}
    (n : UInt32) (st : Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstructions ctx (some (st ++ [.uint32])) (equalsConst .uint32 n) =
      .ok { fallthrough := some (st ++ [.uint32]) } := by
  simp [equalsConst, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
    Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
    i32_beq_self, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem checkInstructions_trapWhenTrue {ctx : Fir.Wasm.CheckContext}
    {cond : List Fir.Wasm.Instruction} {st : Fir.Wasm.OperandStack}
    (hCond : Fir.Wasm.checkInstructions ctx (some st) cond =
      .ok { fallthrough := some (st ++ [.uint32]) }) :
    Fir.Wasm.checkInstructions ctx (some st) (trapWhenTrue cond) =
      .ok { fallthrough := some st } := by
  unfold trapWhenTrue
  exact checkInstructions_append_nil hCond (by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines,
      stackEquivalent_refl, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map])

private theorem checkInstructions_trapUnlessTrue {ctx : Fir.Wasm.CheckContext}
    {cond : List Fir.Wasm.Instruction} {st : Fir.Wasm.OperandStack}
    (hCond : Fir.Wasm.checkInstructions ctx (some st) cond =
      .ok { fallthrough := some (st ++ [.uint32]) }) :
    Fir.Wasm.checkInstructions ctx (some st) (trapUnlessTrue cond) =
      .ok { fallthrough := some st } := by
  unfold trapUnlessTrue
  exact checkInstructions_trapWhenTrue
    (checkInstructions_append_nil hCond (checkInstructions_equalsConst 0 st))

private theorem checkInstructions_naturalLimbAux {sm : Fir.Wasm.Module}
    (hMem : sm.memory.isSome = true) (f : Fir.Wasm.Function) (offset : Nat)
    (hParams : f.params = #[(valueParam, .tobject), (indexParam, .uint32)])
    (hResults : f.results = #[.uint32])
    (hLocals : f.locals = #[(scaledLocal, .uint32)])
    (hBody : f.body = [
      .localGet valueParam,
      .i32Const .uint32 1,
      .i32And,
      .ifElse
        ([.localGet indexParam,
          .i32Const .uint32 0,
          .i32Eq,
          .ifElse
            (if offset == 0 then
              [.localGet valueParam,
                .i32Const .uint32 1,
                .i32ShrU,
                .ret]
             else
              [.i32Const .uint32 0, .ret])
            [.i32Const .uint32 0, .ret]])
        (dynamicLimbLoad valueParam indexParam scaledLocal offset ++ [.ret])]) :
    ∃ flow, Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow := by
  let ctx : Fir.Wasm.CheckContext :=
    { module := sm, function := f, locals := (f.params ++ f.locals).toList }
  have hLocV : ctx.localKind? valueParam = some .tobject := by
    simp [ctx, hParams, hLocals, Fir.Wasm.CheckContext.localKind?, Fir.Wasm.findLocalKind?]
  have hLocI : ctx.localKind? indexParam = some .uint32 := by
    have hNe : valueParam.name ≠ indexParam.name := by unfold valueParam indexParam; decide
    simp [ctx, hParams, hLocals, Fir.Wasm.CheckContext.localKind?, Fir.Wasm.findLocalKind?, hNe]
  have hLocS : ctx.localKind? scaledLocal = some .uint32 := by
    have hNe1 : valueParam.name ≠ scaledLocal.name := by unfold valueParam scaledLocal; decide
    have hNe2 : indexParam.name ≠ scaledLocal.name := by unfold indexParam scaledLocal; decide
    simp [ctx, hParams, hLocals, Fir.Wasm.CheckContext.localKind?, Fir.Wasm.findLocalKind?, hNe1, hNe2]
  have hDyn : Fir.Wasm.checkInstructions ctx (some [])
      (dynamicLimbLoad valueParam indexParam scaledLocal offset) =
      .ok { fallthrough := some [.uint32] } := by
    unfold dynamicLimbLoad limbAddress scale8
    have hMemCtx : ctx.module.memory.isSome = true := hMem
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      hLocV, hLocI, hLocS, checkBinaryPhysical, checkLoadPhysical, hMemCtx,
      Fir.Wasm.popKinds, Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType, i32_beq_self,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hResCtx : ctx.function.results = #[.uint32] := hResults
  have hElse : Fir.Wasm.checkInstructions ctx (some [])
      (dynamicLimbLoad valueParam indexParam scaledLocal offset ++ [.ret]) =
      .ok { fallthrough := none } :=
    checkInstructions_append_nil hDyn (by
      simp [hResCtx, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
        Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines,
        Bind.bind, Except.bind, pure, Except.pure])
  have hThenInner : Fir.Wasm.checkInstructions ctx (some [])
      (if offset == 0 then
        [.localGet valueParam, .i32Const .uint32 1, .i32ShrU, .ret]
       else [.i32Const .uint32 0, .ret]) = .ok { fallthrough := none } := by
    split <;>
      simp [hResCtx, hLocV, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
        checkBinaryPhysical, Fir.Wasm.stackMatches,
        Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, Option.mapM,
        Fir.Wasm.AbiKind.valueType, i32_beq_self, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map]
  have hRet0 : Fir.Wasm.checkInstructions ctx (some []) [.i32Const .uint32 0, .ret] =
      .ok { fallthrough := none } := by
    simp [hResCtx, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines,
      Fir.Wasm.AbiKind.valueType, i32_beq_self, Bind.bind, Except.bind, pure, Except.pure]
  have hIdxPrefix : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet indexParam, .i32Const .uint32 0, .i32Eq] =
      .ok { fallthrough := some ([] ++ [.uint32]) } := by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hLocI,
      Fir.Wasm.AbiKind.refines, Option.mapM, Fir.Wasm.AbiKind.valueType, i32_beq_self,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hThenOuter : Fir.Wasm.checkInstructions ctx (some [])
      ([.localGet indexParam, .i32Const .uint32 0, .i32Eq] ++
       [.ifElse
         (if offset == 0 then
           [.localGet valueParam, .i32Const .uint32 1, .i32ShrU, .ret]
          else [.i32Const .uint32 0, .ret])
         [.i32Const .uint32 0, .ret]]) = .ok { fallthrough := none } :=
    checkInstructions_append_nil hIdxPrefix (checkInstructions_ifElse_none hThenInner hRet0)
  have hValPrefix : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet valueParam, .i32Const .uint32 1, .i32And] =
      .ok { fallthrough := some ([] ++ [.uint32]) } := by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hLocV,
      checkBinaryPhysical, Option.mapM, Fir.Wasm.AbiKind.valueType, i32_beq_self,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  refine ⟨{ fallthrough := none }, ?_⟩
  change Fir.Wasm.checkInstructions ctx (some []) f.body = _
  rw [hBody]
  exact checkInstructions_append_nil hValPrefix (checkInstructions_ifElse_none hThenOuter hElse)

private theorem checkInstructions_naturalLimb {sm : Fir.Wasm.Module}
    (hMem : sm.memory.isSome = true) (f : Fir.Wasm.Function)
    (hf : f = ResidentBigNumeric.naturalLowFunction ∨ f = ResidentBigNumeric.naturalHighFunction) :
    ∃ flow, Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow := by
  rcases hf with rfl | rfl
  · exact checkInstructions_naturalLimbAux hMem _ 0 rfl rfl rfl rfl
  · exact checkInstructions_naturalLimbAux hMem _ 4 rfl rfl rfl rfl

private theorem callSignature_of_valid_closed {sm : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule sm = .ok ()) (hClosed : sm.imports = #[])
    {f g : Fir.Wasm.Function} (hGMem : g ∈ sm.functions) (hName : g.name = f.name)
    (hParams : g.params = f.params) (hResults : g.results = f.results) :
    Fir.Wasm.CheckContext.callSignature?
      { module := sm, function := ResidentBigNumeric.validateNaturalFunction,
        locals := (ResidentBigNumeric.validateNaturalFunction.params ++
          ResidentBigNumeric.validateNaturalFunction.locals).toList }
      (.declaration f.name) = some { params := f.params.map Prod.snd, results := f.results } := by
  have hNodup := ((Renaming.names_iff sm).mp (Renaming.valid_shape hValid).1).1
  dsimp only [Renaming.defined] at hNodup
  have hFind : sm.functions.find? (·.name == f.name) = some g := by
    cases hF : sm.functions.find? (·.name == f.name) with
    | none =>
      have hNone := Array.find?_eq_none.mp hF g hGMem
      simp [hName] at hNone
    | some g' =>
      have hG'Mem := Array.mem_of_find?_eq_some hF
      have hG'Name : g'.name = f.name := eq_of_beq (by simpa using Array.find?_some hF)
      obtain ⟨i, hI⟩ := Array.getElem?_of_mem hGMem
      obtain ⟨j, hJ⟩ := Array.getElem?_of_mem hG'Mem
      have hILt := (Array.getElem?_eq_some_iff.mp hI).1
      have hJLt := (Array.getElem?_eq_some_iff.mp hJ).1
      have hIEq := (Array.getElem?_eq_some_iff.mp hI).2
      have hJEq := (Array.getElem?_eq_some_iff.mp hJ).2
      have hIJ := (List.nodup_iff_eq_of_getElem_eq.mp hNodup) i j
        (by simp; omega) (by simp; omega)
        (by simp only [List.getElem_map, Array.getElem_toList, hIEq, hJEq]; exact hName.trans hG'Name.symm)
      subst hIJ
      rw [hIEq] at hJEq; rw [hJEq]
  simp only [Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Module.callSignature?,
    hClosed, Array.find?_empty, hFind, Fir.Wasm.Function.signature, hParams, hResults,
    Option.map_some]

private theorem checkInstructions_validateNatural {sm : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule sm = .ok ()) (hClosed : sm.imports = #[])
    (hMem : sm.memory.isSome = true) (hHas : Has sm.functions bigNumericNatGroup) :
    ∃ flow, Fir.Wasm.checkInstructions
      { module := sm, function := ResidentBigNumeric.validateNaturalFunction,
        locals := (ResidentBigNumeric.validateNaturalFunction.params ++
          ResidentBigNumeric.validateNaturalFunction.locals).toList }
      (some []) ResidentBigNumeric.validateNaturalFunction.body = .ok flow := by
  obtain ⟨gc, hGCMem, hCSame⟩ := hHas ResidentBigNumeric.validateCommonFunction (by simp [bigNumericNatGroup])
  obtain ⟨gl, hGLMem, hLSame⟩ := hHas ResidentBigNumeric.naturalLowFunction (by simp [bigNumericNatGroup])
  obtain ⟨gh, hGHMem, hHSame⟩ := hHas ResidentBigNumeric.naturalHighFunction (by simp [bigNumericNatGroup])
  let ctx : Fir.Wasm.CheckContext :=
    { module := sm, function := ResidentBigNumeric.validateNaturalFunction,
      locals := (ResidentBigNumeric.validateNaturalFunction.params ++
        ResidentBigNumeric.validateNaturalFunction.locals).toList }
  have hSigC : ctx.callSignature? (.declaration ResidentBigNumeric.validateCommonName) =
      some { params := #[.tobject], results := #[.uint32] } := by
    simpa [ctx, ResidentBigNumeric.validateCommonFunction] using
      callSignature_of_valid_closed hValid hClosed hGCMem hCSame.name hCSame.params hCSame.results
  have hSigL : ctx.callSignature? (.declaration ResidentBigNumeric.naturalLowName) =
      some { params := #[.tobject, .uint32], results := #[.uint32] } := by
    simpa [ctx, ResidentBigNumeric.naturalLowFunction, naturalLimbFunction] using
      callSignature_of_valid_closed hValid hClosed hGLMem hLSame.name hLSame.params hLSame.results
  have hSigH : ctx.callSignature? (.declaration ResidentBigNumeric.naturalHighName) =
      some { params := #[.tobject, .uint32], results := #[.uint32] } := by
    simpa [ctx, ResidentBigNumeric.naturalHighFunction, naturalLimbFunction] using
      callSignature_of_valid_closed hValid hClosed hGHMem hHSame.name hHSame.params hHSame.results
  have hLocV : ctx.localKind? valueParam = some .tobject := by
    simp [ctx, ResidentBigNumeric.validateNaturalFunction,
      Fir.Wasm.CheckContext.localKind?, Fir.Wasm.findLocalKind?]
  have hLocC : ctx.localKind? countLocal = some .uint32 := by
    have hNe : valueParam.name ≠ countLocal.name := by unfold valueParam countLocal; decide
    simp [ctx, ResidentBigNumeric.validateNaturalFunction,
      Fir.Wasm.CheckContext.localKind?, Fir.Wasm.findLocalKind?, hNe]
  have hLoad : ∀ off st, Fir.Wasm.checkInstructions ctx (some st) (load32 valueParam off) =
      .ok { fallthrough := some (st ++ [.uint32]) } :=
    fun off st => checkInstructions_load32 (ctx := ctx) hMem hLocV off st
  have hTopLow0 : Fir.Wasm.checkInstructions ctx (some []) loadTopLow =
      .ok { fallthrough := some ([] ++ [.uint32]) } := by
    simp [loadTopLow, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      hLocV, hLocC, hSigL, checkBinaryPhysical, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      Fir.Wasm.AbiKind.leanCompatible, Option.mapM, Fir.Wasm.AbiKind.refines,
      Fir.Wasm.AbiKind.valueType, i32_beq_self, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]
  have hTopHigh0 : Fir.Wasm.checkInstructions ctx (some []) loadTopHigh =
      .ok { fallthrough := some ([] ++ [.uint32]) } := by
    simp [loadTopHigh, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      hLocV, hLocC, hSigH, checkBinaryPhysical, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      Fir.Wasm.AbiKind.leanCompatible, Option.mapM, Fir.Wasm.AbiKind.refines,
      Fir.Wasm.AbiKind.valueType, i32_beq_self, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]
  have hTopHigh1 : Fir.Wasm.checkInstructions ctx (some [.uint32]) loadTopHigh =
      .ok { fallthrough := some ([.uint32] ++ [.uint32]) } := by
    simp [loadTopHigh, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      hLocV, hLocC, hSigH, checkBinaryPhysical, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      Fir.Wasm.AbiKind.leanCompatible, Option.mapM, Fir.Wasm.AbiKind.refines,
      Fir.Wasm.AbiKind.valueType, i32_beq_self, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]
  have hOrdPers : Fir.Wasm.checkInstructions ctx (some []) requireOrdinaryOrPersistent =
      .ok { fallthrough := some [] } := by
    unfold requireOrdinaryOrPersistent
    have hCond := checkInstructions_append_nil
      (hLoad Fir.Wasm.Concrete.headerFlagsOffset [])
      (checkInstructions_equalsConst (Fir.Wasm.Concrete.liveFlag + Fir.Wasm.Concrete.persistentFlag) [])
    have hThen := checkInstructions_trapWhenTrue (hLoad Fir.Wasm.Concrete.headerRefCountOffset [])
    have hElse1 := checkInstructions_trapUnlessTrue
      (checkInstructions_append_nil
        (hLoad Fir.Wasm.Concrete.headerFlagsOffset [])
        (checkInstructions_equalsConst Fir.Wasm.Concrete.liveFlag []))
    have hElse := checkInstructions_append_nil hElse1
      (checkInstructions_trapUnlessTrue (hLoad Fir.Wasm.Concrete.headerRefCountOffset []))
    refine checkInstructions_append_nil hCond ?_
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hThen, hElse,
      Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, stackEquivalent_refl,
      Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hResZero : Fir.Wasm.checkInstructions ctx (some []) requireReservedZero =
      .ok { fallthrough := some [] } := by
    unfold requireReservedZero
    exact checkInstructions_append_nil
      (checkInstructions_trapWhenTrue (hLoad Fir.Wasm.Concrete.headerAux2Offset []))
      (checkInstructions_trapWhenTrue (hLoad Fir.Wasm.Concrete.headerAux3Offset []))
  have hTopNz : Fir.Wasm.checkInstructions ctx (some []) requireTopNonzero =
      .ok { fallthrough := some [] } := by
    unfold requireTopNonzero
    refine checkInstructions_trapUnlessTrue ?_
    have h1 := checkInstructions_append_nil hTopLow0 (checkInstructions_equalsConst 0 [])
    have h2 := checkInstructions_append_nil hTopHigh1 (checkInstructions_equalsConst 0 [.uint32])
    have h3 : Fir.Wasm.checkInstructions ctx (some ([.uint32] ++ [.uint32])) [.i32And] =
        .ok { fallthrough := some ([] ++ [.uint32]) } := by
      simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
        Option.mapM, Fir.Wasm.AbiKind.valueType, i32_beq_self,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    exact checkInstructions_append_nil (checkInstructions_append_nil (checkInstructions_append_nil h1 h2) h3)
      (checkInstructions_equalsConst 0 [])
  have hBigVal : Fir.Wasm.checkInstructions ctx (some []) naturalBigValidation =
      .ok { fallthrough := some [] } := by
    unfold naturalBigValidation
    have hPre := checkInstructions_append_nil (checkInstructions_append_nil hOrdPers hResZero) hTopNz
    refine checkInstructions_append_nil hPre ?_
    have hInnerCond : Fir.Wasm.checkInstructions ctx (some [])
        (loadTopLow ++ [.i32Const .uint32 2147483648, .i32LtU]) =
        .ok { fallthrough := some ([] ++ [.uint32]) } :=
      checkInstructions_append_nil hTopLow0 (by
        simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
          Option.mapM, Fir.Wasm.AbiKind.valueType,
          i32_beq_self, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map])
    have hInnerTrap := checkInstructions_trapWhenTrue hInnerCond
    have hMid : Fir.Wasm.checkInstructions ctx (some [])
        (loadTopHigh ++ (equalsConst .uint32 0 ++
          [.ifElse (trapWhenTrue (loadTopLow ++ [.i32Const .uint32 2147483648, .i32LtU])) []])) =
        .ok { fallthrough := some [] } := by
      rw [← List.append_assoc]
      refine checkInstructions_append_nil
        (checkInstructions_append_nil hTopHigh0 (checkInstructions_equalsConst 0 [])) ?_
      simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hInnerTrap,
        Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
        Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, stackEquivalent_refl,
        Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hLocC, hMid,
      Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines,
      stackEquivalent_refl, Option.mapM, Fir.Wasm.AbiKind.valueType, i32_beq_self,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hElsePrefix : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet valueParam, .call (.declaration ResidentBigNumeric.validateCommonName),
       .localSet countLocal] = .ok { fallthrough := some [] } := by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hLocV, hLocC, hSigC,
      Fir.Wasm.popKinds, Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.AbiKind.refines,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hKindCheck := checkInstructions_trapUnlessTrue
    (checkInstructions_append_nil
      (hLoad Fir.Wasm.Concrete.headerKindOffset [])
      (checkInstructions_equalsConst Fir.Wasm.Concrete.ObjectKind.natural.code []))
  have hAux0Check := checkInstructions_trapUnlessTrue
    (checkInstructions_append_nil
      (hLoad Fir.Wasm.Concrete.headerAux0Offset [])
      (checkInstructions_equalsConst Fir.Wasm.Concrete.bigNaturalMarker []))
  have hRet : Fir.Wasm.checkInstructions ctx (some []) [.ret] = .ok { fallthrough := none } := by
    simp [ctx, ResidentBigNumeric.validateNaturalFunction, Fir.Wasm.checkInstructions,
      Fir.Wasm.checkInstruction, Fir.Wasm.stackMatches,
      Bind.bind, Except.bind, pure, Except.pure]
  have hElse := checkInstructions_append_nil
    (checkInstructions_append_nil
      (checkInstructions_append_nil (checkInstructions_append_nil hElsePrefix hKindCheck) hAux0Check)
      hBigVal) hRet
  have hPrefix : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet valueParam, .i32Const .uint32 1, .i32And] =
      .ok { fallthrough := some ([] ++ [.uint32]) } := by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hLocV, checkBinaryPhysical,
      Fir.Wasm.AbiKind.valueType, i32_beq_self, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  refine ⟨{ fallthrough := none }, ?_⟩
  change Fir.Wasm.checkInstructions ctx (some []) ResidentBigNumeric.validateNaturalFunction.body = _
  have hBodyEq : ResidentBigNumeric.validateNaturalFunction.body =
      [.localGet valueParam, .i32Const .uint32 1, .i32And] ++
      [.ifElse [.ret]
        (([.localGet valueParam, .call (.declaration ResidentBigNumeric.validateCommonName),
           .localSet countLocal] ++
          trapUnlessTrue (load32 valueParam Fir.Wasm.Concrete.headerKindOffset ++
            equalsConst .uint32 Fir.Wasm.Concrete.ObjectKind.natural.code)) ++
         trapUnlessTrue (load32 valueParam Fir.Wasm.Concrete.headerAux0Offset ++
           equalsConst .uint32 Fir.Wasm.Concrete.bigNaturalMarker) ++
         naturalBigValidation ++ [.ret])] := rfl
  rw [hBodyEq]
  exact checkInstructions_append_nil hPrefix (checkInstructions_ifElse_none hRet hElse)

private theorem helper_of_decoded_checked
    {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    {f : Fir.Wasm.Function}
    (hHas : ∃ g ∈ linked.functions, Same f g)
    (hAdaptFrom : ∀ g ∈ linked.functions, Same f g → ∀ fn,
      FirTalos.function linked g = .ok fn → FirTalos.function linked f = .ok fn) :
    ∃ idx fn,
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      FirTalos.function linked f = .ok fn ∧
      (translated linked rows).imports[idx]? = none ∧
      (translated linked rows).funcs[idx - (translated linked rows).imports.length]? = some fn := by
  obtain ⟨g, hGMem, hSame⟩ := hHas
  have hClosed : (translated linked rows).imports = [] := by
    simp [translated, d.closed]
  have hNodup := ((Renaming.names_iff linked).mp (Renaming.valid_shape d.valid).1).1
  dsimp only [Renaming.defined] at hNodup
  obtain ⟨idx, hGAt⟩ := Array.getElem?_of_mem hGMem
  have hLt : idx < linked.functions.size := (Array.getElem?_eq_some_iff.mp hGAt).1
  have hGEq : linked.functions[idx] = g := (Array.getElem?_eq_some_iff.mp hGAt).2
  have hFind : linked.functions.findIdx? (·.name == f.name) = some idx := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hLt, by simp [hGEq, hSame.name], fun j hJ hBeq => ?_⟩
    have hNameEq : linked.functions[j].name = linked.functions[idx].name := by
      rw [eq_of_beq hBeq, hGEq, hSame.name]
    have hJList : j < (linked.functions.toList.map (·.name)).length := by simp; omega
    have hIList : idx < (linked.functions.toList.map (·.name)).length := by simp; omega
    have hEq := (List.nodup_iff_eq_of_getElem_eq.mp hNodup) j idx hJList hIList
      (by simp only [List.getElem_map, Array.getElem_toList]; exact hNameEq)
    omega
  have hCallIdx : FirTalos.callIndex? linked (.declaration f.name) = some idx := by
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
      d.closed, hFind, Option.orElse]
  obtain ⟨fn, hRow, hAdaptG⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hGAt)
  have hAdaptF : FirTalos.function linked f = .ok fn := hAdaptFrom g hGMem hSame fn hAdaptG
  refine ⟨idx, fn, hCallIdx, hAdaptF, ?_, ?_⟩
  · rw [hClosed]; rfl
  · simp only [hClosed, List.length_nil, Nat.sub_zero]
    exact hRow

/-- Construct `BigNumericNatHelpers linked (translated linked rows) {}`
automatically from `Decoded linked bytes rows decoded` and `Has linked.functions bigNumericNatGroup`! -/
theorem exists_bigNumericNatHelpers_of_decoded
    {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (hHas : Has linked.functions bigNumericNatGroup) :
    Nonempty (BigNumericNatHelpers (host := Unit) linked (translated linked rows) {}) := by
  have hMem : linked.memory.isSome = true := d.hasMemory
  obtain ⟨cIdx, cFn, hCCall, hCAdapt, hCNotImp, hCInst⟩ :=
    helper_of_decoded_checked d
      (hHas ResidentBigNumeric.validateCommonFunction (by simp [bigNumericNatGroup]))
      (fun g hg hs fn hf => function_of_same_terminal_nil d.valid hg hs hf validateCommon_terminal)
  obtain ⟨vIdx, vFn, hVCall, hVAdapt, hVNotImp, hVInst⟩ :=
    helper_of_decoded_checked d
      (hHas ResidentBigNumeric.validateNaturalFunction (by simp [bigNumericNatGroup]))
      (fun g hg hs fn hf => function_of_same_checked d.valid hg hs hf
        (checkInstructions_validateNatural d.valid d.closed hMem hHas))
  obtain ⟨lIdx, lFn, hLCall, hLAdapt, hLNotImp, hLInst⟩ :=
    helper_of_decoded_checked d
      (hHas ResidentBigNumeric.naturalLowFunction (by simp [bigNumericNatGroup]))
      (fun g hg hs fn hf => function_of_same_checked d.valid hg hs hf
        (checkInstructions_naturalLimb hMem _ (.inl rfl)))
  obtain ⟨hIdx, hFn, hHCall, hHAdapt, hHNotImp, hHInst⟩ :=
    helper_of_decoded_checked d
      (hHas ResidentBigNumeric.naturalHighFunction (by simp [bigNumericNatGroup]))
      (fun g hg hs fn hf => function_of_same_checked d.valid hg hs hf
        (checkInstructions_naturalLimb hMem _ (.inr rfl)))
  exact ⟨{
    validateCommonIdx := cIdx
    validateNaturalIdx := vIdx
    naturalLowIdx := lIdx
    naturalHighIdx := hIdx
    validateCommonFn := cFn
    validateNaturalFn := vFn
    naturalLowFn := lFn
    naturalHighFn := hFn
    validateCommonCall := hCCall
    validateNaturalCall := hVCall
    naturalLowCall := hLCall
    naturalHighCall := hHCall
    validateCommonAdapted := hCAdapt
    validateNaturalAdapted := hVAdapt
    naturalLowAdapted := hLAdapt
    naturalHighAdapted := hHAdapt
    validateCommonNotImport := hCNotImp
    validateCommonInstalled := hCInst
    validateNaturalNotImport := hVNotImp
    validateNaturalInstalled := hVInst
    naturalLowNotImport := hLNotImp
    naturalLowInstalled := hLInst
    naturalHighNotImport := hHNotImp
    naturalHighInstalled := hHInst }⟩

/-- Helper lemma: derive `ExternalOperation` metadata from `resolveHostsIn` and
an external import `srcImp.key = .external k.declName` with matching signature. -/
private theorem resolved_external_of_import
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {l : Nat} {srcImp : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    (k : NonAllocNatConv)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (orig : hosted.symbolic.imports[l]? = some srcImp)
    (adaptedImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external k.declName)
    (sigParams : srcImp.signature.params =
      if k.hasProof then #[.tobject, .erased] else #[.tobject])
    (sigResults : srcImp.signature.results.size = 1)
    (hNotPanic : ∀ types, srcImp.externalTypes? = some types → types.isPanicCore = false) :
    ∃ op resKind,
      hosts.env.funcs[l]? = some (externalFn op resKind) ∧
      op.name = k.declName ∧
      op.signature.params = (if k.hasProof then #[.tobject, .erased] else #[.tobject]) ∧
      imp.results.length = 1 ∧
      op.isPanicCore = false := by
  have hTargetFound := FirTalos.Concrete.adaptedImport_at hosted.adaptedFromSource orig
  have hImpEq : imp = FirTalos.importDecl srcImp :=
    (Option.some.inj (hTargetFound.symm.trans adaptedImp)).symm
  have hResLen : imp.results.length = 1 := by
    rw [hImpEq]
    simp [FirTalos.importDecl, sigResults]
  obtain ⟨types, resKind?, host, hTypes, hResEq, _, hHostAt, hFnEq⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at resolved orig key
  cases resKind? with
  | none =>
    rw [hResEq] at sigResults
    simp at sigResults
  | some resKind =>
    have hEnvAt : hosts.env.funcs[l]? = some host.function := by
      simp only [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hHostAt, Option.map_some]
    rw [hFnEq] at hEnvAt
    exact ⟨_, resKind, hEnvAt, rfl, sigParams, hResLen, hNotPanic types hTypes⟩

/-- `ScalarHelperOperation` for EVERY `NonAllocNatConv` (`k`), deriving
`BigNumericNatHelpers` automatically from pre-pruning `Has x.functions bigNumericNatGroup`
and `Ends x art.linked dP ρ`! -/
theorem NonAllocNatConv.scalarHelperOperation
    {mod : Spec.Module} {art : BinaryArtifact} {hosted : HostedArtifact}
    {x : Fir.Wasm.Module} {dP : ResidentPanicReport.Descriptor} {ρ : Nat → Nat}
    (k : NonAllocNatConv)
    (hHasX : Has x.functions bigNumericNatGroup)
    (ends : Ends x art.linked dP ρ)
    {l : Nat}
    (sigCheck : ∀ srcImp : Fir.Wasm.Import,
      art.source.imports[l]? = some srcImp → srcImp.key = .external k.declName →
      srcImp.signature.params = (if k.hasProof then #[.tobject, .erased] else #[.tobject]) ∧
      srcImp.signature.results.size = 1 ∧
      ∀ types, srcImp.externalTypes? = some types → types.isPanicCore = false) :
    ScalarHelperOperation art hosted
      (canonicalNatTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod))
      k.declName l k.helperFn := by
  intro rows decoded hosts d same resolved imp srcImp orig adaptedImp key i actual adapted
    sameFn adaptAct funcAt g heap R endsStore store V view full z
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hHasLinked : Has art.linked.functions bigNumericNatGroup := by
    have hValNatThere : ∃ g ∈ art.linked.functions, g.name = ResidentBigNumeric.validateNaturalName := by
      unfold FirTalos.function at adaptAct
      cases hIns : FirTalos.instructions art.linked actual [] actual.body with
      | error e => simp [hIns, Bind.bind, Except.bind] at adaptAct
      | ok prog =>
        obtain ⟨idx, hIdx⟩ := callIndex_some_of_mentionsDecl [] actual.body prog hIns
          (by rw [sameFn.body]; exact k.mentions_validateNatural)
        obtain ⟨g, _, _, hGMem, hGName, _, _⟩ := decoded_func_of_callIndex d hIdx
        exact ⟨g, hGMem, hGName⟩
    have hValNatSame : ∃ g ∈ art.linked.functions, Same ResidentBigNumeric.validateNaturalFunction g :=
      ends_same_of_has ends
        (hHasX ResidentBigNumeric.validateNaturalFunction (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup]))
        hValNatThere
    obtain ⟨vnFn, hVnMem, hVnSame⟩ := hValNatSame
    have hComThere : ∃ g ∈ art.linked.functions, g.name = ResidentBigNumeric.validateCommonName :=
      mem_functions_of_mentionsDecl d hVnMem (by rw [hVnSame.body]; exact validateNatural_mentions_validateCommon)
    have hLowThere : ∃ g ∈ art.linked.functions, g.name = ResidentBigNumeric.naturalLowName :=
      mem_functions_of_mentionsDecl d hVnMem (by rw [hVnSame.body]; exact validateNatural_mentions_naturalLow)
    have hHighThere : ∃ g ∈ art.linked.functions, g.name = ResidentBigNumeric.naturalHighName :=
      mem_functions_of_mentionsDecl d hVnMem (by rw [hVnSame.body]; exact validateNatural_mentions_naturalHigh)
    intro f mem
    simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ends_same_of_has ends
        (hHasX _ (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup])) hComThere
    · exact ⟨vnFn, hVnMem, hVnSame⟩
    · exact ends_same_of_has ends
        (hHasX _ (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup])) hLowThere
    · exact ends_same_of_has ends
        (hHasX _ (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_free _ (by simp [bigNumericNatGroup]))
        (bigNumericNatGroup_still _ (by simp [bigNumericNatGroup])) hHighThere
  obtain ⟨H⟩ := exists_bigNumericNatHelpers_of_decoded d hHasLinked
  have hSig := sigCheck srcImp (same ▸ orig) key
  obtain ⟨op, resKind, hHostAt, hOpName, hOpParams, hImpRes, hOrdinary⟩ :=
    resolved_external_of_import k resolved orig adaptedImp key hSig.1 hSig.2.1 hSig.2.2
  have hAdaptHelper : FirTalos.function art.linked k.helperFn = .ok adapted := by
    cases hFW : k.isFixedWidth with
    | true =>
      have hTerm := k.helperFn_terminal_fixedWidth hFW
      refine function_of_same sameFn adaptAct ?_
      have hT1 : FirTalos.functionTerminal art.linked k.helperFn = [] := by
        cases hChk : Fir.Wasm.checkInstructions
            { module := art.linked, function := k.helperFn,
              locals := (k.helperFn.params ++ k.helperFn.locals).toList } (some []) k.helperFn.body with
        | error _ => unfold FirTalos.functionTerminal; dsimp only; rw [hChk]
        | ok flow => exact (Linker.functionTerminal_eq ⟨flow, hChk⟩).trans hTerm
      have hT2 : FirTalos.functionTerminal art.linked actual = [] := by
        cases hChk : Fir.Wasm.checkInstructions
            { module := art.linked, function := actual,
              locals := (actual.params ++ actual.locals).toList } (some []) actual.body with
        | error _ => unfold FirTalos.functionTerminal; dsimp only; rw [hChk]
        | ok flow =>
          exact (Linker.functionTerminal_eq ⟨flow, hChk⟩).trans (by rw [sameFn.body]; exact hTerm)
      rw [hT1, hT2]
    | false =>
      have hEmptyLoc : k.helperFn.locals = #[] := by
        cases k <;> rfl
      have hEq : actual = k.helperFn := eq_of_same_empty_locals hEmptyLoc sameFn
      rwa [← hEq]
  exact k.operation_of_scalarStore H store hClosed hEmitted adaptedImp hHostAt
    hOpName hOpParams hImpRes hOrdinary hAdaptHelper
    (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using funcAt)

/-! ## 3. `BigNumericReady` plan invariant and group-aware linker placement -/

/-- Order condition guaranteeing that `.bigNumeric` appears in `ss` strictly
before `.fixedWidthAvailable` and `.usizeAvailable` (and appears at most once). -/
def BigNumericBefore : List ResidentLinker.Step → Prop
  | [] => False
  | .bigNumeric :: post => .bigNumeric ∉ post
  | s :: rest => s ≠ .fixedWidthAvailable ∧ s ≠ .usizeAvailable ∧ BigNumericBefore rest

/-- Every function name in `fs` is defined in `a`. -/
def HasNames (a : Array Fir.Wasm.Function) (fs : List Fir.Wasm.Function) : Prop :=
  ∀ f ∈ fs, ∃ g ∈ a, g.name = f.name

private theorem hasNames_of_has {a : Array Fir.Wasm.Function} {fs : List Fir.Wasm.Function}
    (h : Has a fs) : HasNames a fs := fun f mem =>
  let ⟨g, hg, same⟩ := h f mem; ⟨g, hg, same.name⟩

/-- Plan invariant tracking that either `.bigNumeric` has not yet run (and
appears strictly before `.fixedWidthAvailable` and `.usizeAvailable`), or
all 4 helper names of `bigNumericNatGroup` are already defined in `m.functions`.
Preserved across `probeModule` (which clears bodies while keeping names). -/
def BigNumericNamesReady (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  BigNumericBefore ss ∨ HasNames m.functions bigNumericNatGroup

/-- Run invariant tracking full `Has m.functions bigNumericNatGroup` (with bodies)
on the real module after `.bigNumeric` runs. -/
def BigNumericReady (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  BigNumericBefore ss ∨ Has m.functions bigNumericNatGroup

theorem bigNumericNamesReady_has_at_fixedWidth {ss : List ResidentLinker.Step} {m : Fir.Wasm.Module}
    (h : BigNumericNamesReady (.fixedWidthAvailable :: ss) m) :
    HasNames m.functions bigNumericNatGroup := by
  rcases h with hBef | hHas
  · exact (hBef.1 rfl).elim
  · exact hHas

theorem bigNumericNamesReady_has_at_usize {ss : List ResidentLinker.Step} {m : Fir.Wasm.Module}
    (h : BigNumericNamesReady (.usizeAvailable :: ss) m) :
    HasNames m.functions bigNumericNatGroup := by
  rcases h with hBef | hHas
  · exact (hBef.2.1 rfl).elim
  · exact hHas

theorem bigNumeric_installs_group {m out : Fir.Wasm.Module}
    (ok : applyStep false .bigNumeric m = .ok out) :
    Has out.functions bigNumericNatGroup := by
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hPost : Post (fun out => Has out.functions bigNumericNatGroup)
      (ResidentBigNumeric.internalize m false) := by
    unfold ResidentBigNumeric.internalize
    simp only [Bool.false_eq_true, ite_false]
    post
    intro f mem
    refine ⟨f, ?_, .refl f⟩
    apply Array.mem_append_left
    apply Array.mem_append_right
    simp only [ResidentBigNumeric.internalFunctions]
    apply Array.mem_append_left
    apply Array.mem_append_left
    simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      simp [ResidentBigNumeric.validationAndAccessFunctions]
  exact hPost out ok'

private theorem has_of_stay {a b : Array Fir.Wasm.Function} {fs : List Fir.Wasm.Function}
    (has : Has a fs) (settled : ∀ f ∈ fs, Settled f) (stay : Stay a b) : Has b fs := by
  intro f mem
  obtain ⟨g, hGMem, hSame⟩ := has f mem
  obtain ⟨h, hHMem, hSame'⟩ := stay g hGMem (hSame.settled (settled f mem))
  exact ⟨h, hHMem, hSame.trans hSame'⟩

private theorem bigNumericBefore_append {xs rest : List ResidentLinker.Step}
    (h : BigNumericBefore (xs ++ rest)) :
    .bigNumeric ∈ xs ∨ (BigNumericBefore rest ∧
      ∀ s ∈ xs, s ≠ .bigNumeric ∧ s ≠ .fixedWidthAvailable ∧ s ≠ .usizeAvailable) := by
  induction xs with
  | nil =>
    exact .inr ⟨h, fun _ m => (List.not_mem_nil m).elim⟩
  | cons s ts ih =>
    cases s with
    | bigNumeric => exact .inl (by simp)
    | _ =>
      have hStep : _ ≠ ResidentLinker.Step.fixedWidthAvailable ∧
          _ ≠ ResidentLinker.Step.usizeAvailable ∧ BigNumericBefore (ts ++ rest) := h
      rcases ih hStep.2.2 with hIn | ⟨hRest, hAll⟩
      · exact .inl (List.mem_cons_of_mem _ hIn)
      · refine .inr ⟨hRest, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨(by intro hc; cases hc), hStep.1, hStep.2.1⟩
        · exact hAll t ht'

private theorem steps_bigNumericReady {xs : List ResidentLinker.Step}
    (plain : ∀ s ∈ xs, isTailCallStep s = false)
    {m out : Fir.Wasm.Module}
    (hMem : .bigNumeric ∈ xs)
    (ok : applySteps false xs m = .ok out) :
    Has out.functions bigNumericNatGroup := by
  induction xs generalizing m with
  | nil => cases hMem
  | cons s rest ih =>
    rw [applySteps] at ok
    obtain ⟨mid, first, more⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · have hMid := bigNumeric_installs_group first
      have hTrack := steps_track (W := fun _ => False) rest
        (fun t mt => ⟨plain t (List.mem_cons_of_mem _ mt), fun _ h => h.elim⟩) mid out more
      exact has_of_stay hMid bigNumericNatGroup_settled hTrack.stay
    · exact ih (fun t mt => plain t (List.mem_cons_of_mem _ mt)) hInRest more

private theorem hasNames_of_names {a b : Array Fir.Wasm.Function} {fs : List Fir.Wasm.Function}
    (has : HasNames a fs) (names : ∀ f ∈ a, ∃ g ∈ b, g.name = f.name) : HasNames b fs := by
  intro f mem
  obtain ⟨g, hGMem, hGName⟩ := has f mem
  obtain ⟨h, hHMem, hHName⟩ := names g hGMem
  exact ⟨h, hHMem, hHName.trans hGName⟩

private theorem tailCall_rewriteFunction_name (g : Fir.Wasm.Function) :
    (TailCall.rewriteFunction g).1.name = g.name := by
  unfold TailCall.rewriteFunction
  split <;> rfl

private theorem rewriteFunctionBatch_name {plan : RewritePlan} {g h : Fir.Wasm.Function}
    (ok : rewriteFunctionBatch plan g = .ok h) : h.name = g.name := by
  unfold rewriteFunctionBatch at ok
  obtain ⟨x, first, ok⟩ := bind_ok ok
  have hRef := refine_same (RewritePlan.callSiteRewrites plan) g
  have hKeep := FirTalos.Linker.reserveLocals_keeps (Binary.CompiledAbi.mapError_ok first)
  split at ok <;> (cases ok; exact hKeep.name.trans hRef.name)

private theorem plan_hasNames_of_old {xs : Array ResidentLinker.Step}
    {m out p : Fir.Wasm.Module} {plan : RewritePlan}
    (r : PlanResult xs m out p plan) {fs : List Fir.Wasm.Function}
    (hHas : HasNames m.functions fs) : HasNames out.functions fs := by
  obtain ⟨gs, hMapM, hOut⟩ := r.functions
  rw [Array.mapM_eq_mapM_toList] at hMapM
  cases hL : m.functions.toList.mapM (rewriteFunctionBatch plan) with
  | error _ => simp [hL] at hMapM
  | ok ys =>
    simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hMapM
    subst hMapM
    intro f mem
    obtain ⟨g, hGMem, hGName⟩ := hHas f mem
    obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
    obtain ⟨k, hKAt, hBatch⟩ := list_mapM_getElem? hL (Array.getElem?_toList.trans hAt)
    have hKMem : k ∈ ys.toArray := Array.mem_toList_iff.mp (List.mem_of_getElem? hKAt)
    exact ⟨k, hOut ▸ Array.mem_append_left _ hKMem, (rewriteFunctionBatch_name hBatch).trans hGName⟩

theorem bigNumericNamesReady_invariant : PlanInvariant BigNumericNamesReady where
  probe h := h.imp id fun has f mem => by
    obtain ⟨g, hg, hName⟩ := has f mem
    simp only [probeModule]
    refine ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem hg), hName⟩
  step {s ss m out} plain h ok := by
    cases s with
    | bigNumeric => exact .inr (hasNames_of_has (bigNumeric_installs_group ok))
    | _ =>
      rcases h with hBef | hHas
      · exact .inl hBef.2.2
      · have hTrack := step_track (W := fun _ => False) plain (fun _ h => h.elim) m out ok
        exact .inr (hasNames_of_names hHas hTrack.names)
  tails {s ss m} n tail h := by
    rcases h with hBef | hHas
    · cases s with
      | bigNumeric => simp [isTailCallStep] at tail
      | _ => exact .inl hBef.2.2
    · refine .inr fun f mem => ?_
      obtain ⟨g, hGMem, hName⟩ := hHas f mem
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls
      dsimp only
      by_cases hIdx : i < n
      · refine ⟨g, ?_, hName⟩
        refine Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], ?_⟩
        rw [Array.getElem_mapIdx]; simp [hIdx, hEq]
      · refine ⟨(TailCall.rewriteFunction g).1, ?_, (tailCall_rewriteFunction_name g).trans hName⟩
        refine Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], ?_⟩
        rw [Array.getElem_mapIdx]; simp [hIdx, hEq]
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h
      exact h
    · rcases h with hBef | hHas
      · rcases bigNumericBefore_append hBef with hInXs | ⟨hRest, _⟩
        · have hP := steps_bigNumericReady (fun s ms => plain s (Array.mem_toList_iff.mp ms))
            hInXs r.steps
          exact .inr (hasNames_of_has (plan_new r hP bigNumericNatGroup_real))
        · exact .inl hRest
      · exact .inr (plan_hasNames_of_old r hHas)

theorem bigNumericReady_runInvariant : RunInvariant BigNumericReady where
  cache {ss m out} h ok := by
    rcases h with hBef | hHas
    · exact .inl hBef.2.2
    · have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
      exact .inr (has_of_stay hHas bigNumericNatGroup_settled hTrack.stay)
  tails {s ss m} n tail h := by
    rcases h with hBef | hHas
    · cases s with
      | bigNumeric => simp [isTailCallStep] at tail
      | _ => exact .inl hBef.2.2
    · refine .inr fun f mem => ?_
      obtain ⟨g, hGMem, hSame⟩ := hHas f mem
      have hGSet := hSame.settled (bigNumericNatGroup_settled f mem)
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls
      dsimp only
      by_cases hIdx : i < n
      · refine ⟨g, ?_, hSame⟩
        refine Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], ?_⟩
        rw [Array.getElem_mapIdx]; simp [hIdx, hEq]
      · refine ⟨(TailCall.rewriteFunction g).1, ?_, hSame.trans (tail_same g hGSet)⟩
        refine Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], ?_⟩
        rw [Array.getElem_mapIdx]; simp [hIdx, hEq]
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h
      exact h
    · rcases h with hBef | hHas
      · rcases bigNumericBefore_append hBef with hInXs | ⟨hRest, _⟩
        · have hP := steps_bigNumericReady (fun s ms => plain s (Array.mem_toList_iff.mp ms))
            hInXs r.steps
          exact .inr (plan_new r hP bigNumericNatGroup_real)
        · exact .inl hRest
      · exact .inr (plan_function r hHas bigNumericNatGroup_group)

/-- Keep the `.bigNumeric` step order abstract while applying placement theorems. -/
structure BigNumericOrder (policy : ResidentLinker.Policy) : Prop where
  before : BigNumericBefore policy.steps.toList

theorem closed_before_bigNumeric (m : Fir.Wasm.Module) (exports : Array Name) :
    BigNumericOrder (ResidentLinker.closedApplicationAvailablePolicy m exports) := by
  constructor
  simp only [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
    ResidentLinker.commonSteps, Array.toList_append, Array.toList_filter]
  cases getTag : m.runtimeOperations.contains .getTag <;>
    cases shared : m.runtimeOperations.contains .isShared <;>
      simp [List.filter, ResidentLinker.closedApplicationFamilySteps, BigNumericBefore]

/-- How one linker step treats a declaration whose helper calls functions in a
self-contained group `gs` (such as `bigNumericNatGroup`). -/
def GroupInstalls (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (F : Name → Fir.Wasm.Function → Prop) (gs : List Fir.Wasm.Function)
    (n : Name) (s : ResidentLinker.Step) : Prop :=
  ∀ {ss} m out, I (s :: ss) m → applyStep false s m = .ok out →
    Slots n n m.functions out.functions ∨
    ∃ f, F n f ∧ Rooted out.functions f ∧
      Calls (fun name => ∃ h ∈ gs, h.name = name) f.body ∧
      Slots n f.name m.functions out.functions

private theorem helper_slots_group {n : Name} {a b : Array Fir.Wasm.Function}
    (helper : isHelper n = true) (track : Track (fun _ => False) a b) : Slots n n a b := by
  intro i f at_
  obtain ⟨g, there, link⟩ := track i f at_
  refine ⟨g, there, fun cells => ⟨(link.cells cells).cells, ?_⟩⟩
  intro j l block
  exact (link.cells cells).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨helper, trivial⟩)

private theorem steps_group_slots
    {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {F : Name → Fir.Wasm.Function → Prop} {gs : List Fir.Wasm.Function} {n : Name}
    (inv : PlanInvariant I) (rest : List ResidentLinker.Step)
    (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, isTailCallStep s = false ∧ GroupInstalls I F gs n s)
    {m out : Fir.Wasm.Module}
    (ready : I (steps ++ rest) m)
    (ok : applySteps false steps m = .ok out) :
    Slots n n m.functions out.functions ∨
      ∃ f, F n f ∧ Rooted out.functions f ∧
        Calls (fun name => ∃ h ∈ gs, h.name = name) f.body ∧
        Slots n f.name m.functions out.functions := by
  induction steps generalizing m with
  | nil =>
    rw [applySteps] at ok; cases ok
    exact .inl (.refl _ _)
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨a, first, more⟩ := bind_ok ok
    have hS := all s (by simp)
    have hMore := fun t mem => all t (List.mem_cons_of_mem s mem)
    have hReadyA : I (xs ++ rest) a := inv.step hS.1 ready first
    rcases hS.2 m a ready first with same | ⟨f, made, root, callsGs, slots⟩
    · rcases ih hMore hReadyA more with names | ⟨f, made, root, callsGs, slots⟩
      · exact .inl (same.trans names)
      · exact .inr ⟨f, made, root, callsGs, same.trans slots⟩
    · have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨(hMore t mem).1, fun _ h => h.elim⟩) a out more
      exact .inr ⟨f, made, root.next track.stay track.names, callsGs,
        slots.trans (helper_slots_group root.helper track)⟩

private theorem group_decl_plan
    {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {F : Name → Fir.Wasm.Function → Prop} {gs : List Fir.Wasm.Function} {Ext : Name → Prop}
    (inv : PlanInvariant I) (rest : List ResidentLinker.Step)
    {xs : Array ResidentLinker.Step} {m out p : Fir.Wasm.Module}
    {plan : RewritePlan} (r : PlanResult xs m out p plan)
    (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ n, Ext n → GroupInstalls I F gs n s)
    (ready : I (xs.toList ++ rest) m)
    (hasGs : HasNames out.functions gs) :
    DeclStage F Ext out.functions (planCode plan) := by
  intro n ext
  rcases r.code (.declaration n) with same | ⟨i, _, target, block⟩
  · exact .inl same
  have slots := steps_group_slots inv rest xs.toList
    (fun s mem => let h := all s (by simpa using mem); ⟨h.1, h.2 n ext⟩)
    (inv.probe ready) r.steps
  have get : ∀ t, Slots n t (probeModule m).functions p.functions →
      planCode plan (.declaration n) = [.call (.declaration t)] := by
    intro t rows
    let probe : Fir.Wasm.Function := {
      name := rewriteProbeName, params := #[], results := #[], locals := #[]
      body := (planTargets m).toList.zipIdx.map fun (t, i) =>
        Fir.Wasm.Instruction.block (rewriteProbeLabel i) [.call t] }
    have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
      simp only [probeModule]
      rw [Array.getElem?_push, ite_eq_left (by simp)]
    have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide, fun i mem => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
    have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.declaration n)]) := by
      show (List.map _ _)[i]? = _
      rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]
      simp
    obtain ⟨g, there, put⟩ := rows _ _ at_
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [getElem!_pos p.functions _ lt, eq, (put cells).2 i _ here] at block
    exact (Fir.Wasm.Instruction.block.inj (Option.some.inj block)).2.symm
  rcases slots with same | ⟨f, made, root, callsGs, slots⟩
  · exact .inl (get _ same)
  · refine .inr ⟨f, made, ⟨?_, root.settled, ?_, root.helper, root.real⟩, get _ slots⟩
    · exact plan_new r (fs := [f])
        (fun k mem => by rw [List.mem_singleton.mp mem]; exact root.here)
        (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨root.real, root.helper⟩)
        f (by simp)
    · exact callsGs.imp (fun name ⟨h, hMem, hEq⟩ => by
        obtain ⟨k, hKMem, hKName⟩ := hasGs h hMem
        exact ⟨k, hKMem, hKName.trans hEq⟩) _

/-- One non-tail, non-materializing batch step for a group-backed external family. -/
def GroupBatchStep (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (G : Maker) (D : RuntimeOp → Prop) (F : Name → Fir.Wasm.Function → Prop)
    (gs : List Fir.Wasm.Function) (Ext : Name → Prop) (s : ResidentLinker.Step) : Prop :=
  s ≠ .cacheSets ∧ isTailCallStep s = false ∧ KnownUnder I G D s ∧
    ∀ n, Ext n → GroupInstalls I F gs n s

/-- Group-aware analog of `ExternalSlots.planned_joint_marked`. -/
theorem planned_group_joint_marked
    {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {F : Name → Fir.Wasm.Function → Prop}
    {gs : List Fir.Wasm.Function} {Ext : Name → Prop}
    (inv : PlanInvariant I)
    (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (hasAfter : ∀ {xs : Array ResidentLinker.Step} {rest : List ResidentLinker.Step}
      {m out : Fir.Wasm.Module},
      (∀ s ∈ xs, s ≠ .cacheSets ∧ isTailCallStep s = false) →
      I (xs.toList ++ rest) m → applyPersistentPlan xs m = .ok out →
      (∀ n, Ext n → ∀ s ∈ xs, ∀ {ts} m' out', I (s :: (ts ++ rest)) m' →
        applyStep false s m' = .ok out' → Slots n n m'.functions out'.functions) ∨
      HasNames out.functions gs)
    (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → isTailCallStep s = false →
      GroupBatchStep I G D F gs Ext s)
    (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, GroupBatchStep I G D F gs Ext s)
    {m out : Fir.Wasm.Module} (ready : I (pending.toList ++ steps) m)
    (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, Joint G D F Ext k m.functions out.functions c ∧
      ((∀ s ∈ pending, s ≠ .cacheSets) →
        MarkerStage m.closureDescriptors m.functions out.functions c) := by
  have batch : ∀ {rest : List ResidentLinker.Step} {xs : Array ResidentLinker.Step}
      {a b : Fir.Wasm.Module}, (∀ s ∈ xs, GroupBatchStep I G D F gs Ext s) →
      I (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
      ∃ c, Joint G D F Ext k a.functions b.functions c ∧
        ((∀ s ∈ xs, s ≠ .cacheSets) →
          MarkerStage a.closureDescriptors a.functions b.functions c) := by
    intro rest xs a b known ready ok
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨keep, ⟨.refl _ _, .unchanged (fun _ => rfl)⟩, fun _ => .refl _ _⟩
    · refine ⟨planCode plan, ⟨?_, ?_⟩, ?_⟩
      · exact plan_stage_of inv rest (fun s mem => let h := known s mem; ⟨h.2.1, h.2.2.1 h.2.1⟩) ready r k
      · rcases hasAfter (fun s ms => ⟨(known s ms).1, (known s ms).2.1⟩) ready ok with hAllSame | hHasGs
        · intro n ext
          rcases r.code (.declaration n) with same | ⟨i, _, target, block⟩
          · exact .inl same
          · left
            have hSteps : Slots n n (probeModule a).functions p.functions := by
              have hAux : ∀ (ls : List ResidentLinker.Step) (u v : Fir.Wasm.Module),
                  (∀ s ∈ ls, s ∈ xs) → I (ls ++ rest) u → applySteps false ls u = .ok v →
                  Slots n n u.functions v.functions := by
                intro ls
                induction ls with
                | nil =>
                  intro u v _ _ hOk; rw [applySteps] at hOk; cases hOk; exact .refl _ _
                | cons s ts ih =>
                  intro u v hSub hR hOk
                  rw [applySteps] at hOk
                  obtain ⟨mid, h1, h2⟩ := bind_ok hOk
                  have hSIn : s ∈ xs := hSub s (by simp)
                  have hSlot1 := hAllSame n ext s hSIn u mid hR h1
                  have hR2 := inv.step (known s hSIn).2.1 hR h1
                  exact hSlot1.trans (ih mid v (fun t mt => hSub t (List.mem_cons_of_mem _ mt)) hR2 h2)
              exact hAux xs.toList (probeModule a) p (fun s ms => Array.mem_toList_iff.mp ms)
                (inv.probe ready) r.steps
            let probe : Fir.Wasm.Function := {
              name := rewriteProbeName, params := #[], results := #[], locals := #[]
              body := (planTargets a).toList.zipIdx.map fun (t, i) =>
                Fir.Wasm.Instruction.block (rewriteProbeLabel i) [.call t] }
            have at_ : (probeModule a).functions[a.functions.size]? = some probe := by
              simp only [probeModule]; rw [Array.getElem?_push, ite_eq_left (by simp)]
            have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide, fun j mem => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
            have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.declaration n)]) := by
              show (List.map _ _)[i]? = _
              rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]; simp
            obtain ⟨g, there, put⟩ := hSteps _ _ at_
            obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
            rw [getElem!_pos p.functions _ lt, eq, (put cells).2 i _ here] at block
            exact (Fir.Wasm.Instruction.block.inj (Option.some.inj block)).2.symm
        · exact group_decl_plan inv rest r
            (fun s mem => let h := known s mem; ⟨h.2.1, h.2.2.2⟩) ready hHasGs
      · intro other
        exact plan_marked (fun s mem => ⟨(known s mem).2.1, other s mem⟩) r a.closureDescriptors
  induction steps generalizing pending m out with
  | nil =>
    rw [applyStepsPlanned] at ok
    exact batch known ready ok
  | cons s xs ih =>
    have rest := ih fun t mem => all t (List.mem_cons_of_mem s mem)
    have left := fun a first => inv.plan (xs := pending) (out := a)
      (fun t mem => (known t mem).2.1) ready first
    have table := fun a (first : applyPersistentPlan pending m = .ok a) =>
      congrArg Prod.snd (FirTalos.Binary.ClosureTables.persistent pending m a first)
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one, mark⟩ := batch known ready first
      obtain ⟨d, two, more⟩ := rest #[] (by simp) (inv.tails k (by assumption) (left a first)) run
      have more := more (by simp)
      rw [show (helperTailCalls k a).closureDescriptors = m.closureDescriptors from table a first] at more
      exact ⟨_, (one.trans ⟨tails_stage k a, .unchanged (fun _ => rfl)⟩).trans two,
        fun other => ((mark other).trans (tails_marked k a m.closureDescriptors)).trans more⟩
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      obtain ⟨c, one, mark⟩ := batch known ready first
      have cache : s = .cacheSets := by
        cases s <;> first | rfl |
          (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
          (simp only [isTailCallStep, not_true_eq_false] at plain)
      subst cache
      obtain ⟨d, two, decl, put⟩ := cache_stage_marked (own a (left a first)) second k
      obtain ⟨e, three, last⟩ := rest #[] (by simp) (inv.step rfl (left a first) second) run
      have last := last (by simp)
      rw [show a.closureDescriptors = m.closureDescriptors from table a first] at put
      rw [show b.closureDescriptors = m.closureDescriptors from
        (congrArg Prod.snd (FirTalos.Binary.ClosureTables.step _ a b second)).trans (table a first)] at last
      exact ⟨_, (one.trans ⟨two, .unchanged decl⟩).trans three,
        fun other => ((mark other).trans put).trans last⟩
    · rename_i light
      obtain ⟨c, stage, mark⟩ := rest (pending.push s) (fun t mem => by
        rcases Array.mem_push.mp mem with mem | rfl
        · exact known t mem
        · exact all t (by simp) (by rintro rfl; exact light rfl) (by simpa using plain))
        (by simpa using ready) ok
      refine ⟨c, stage, fun other => mark fun t mem => ?_⟩
      rcases Array.mem_push.mp mem with mem | rfl
      · exact other t mem
      · rintro rfl; exact light rfl

open private link_joint_post from FirTalos.Binary.ExternalFinish

/-- Group-aware analog of `ExternalSlots.link_joint_run` preserving `BigNumericReady`,
yielding `Has x.functions bigNumericNatGroup ∧ Ends x out d ρ` in the pre-pruning witness! -/
theorem link_bigNumeric_group_run
    {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop}
    {I R : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (external : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n →
      GroupInstalls BigNumericNamesReady F bigNumericNatGroup n s)
    (sparesBefore : ∀ s, s ≠ .cacheSets → s ≠ .bigNumeric → s ≠ .fixedWidthAvailable →
      s ≠ .usizeAvailable → isTailCallStep s = false → ∀ n, Ext n →
      ∀ m out, applyStep false s m = .ok out → Slots n n m.functions out.functions)
    (inv : PlanInvariant I) (run : RunInvariant R) {G : Maker} {D : RuntimeOp → Prop}
    (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (planned : policy.validateEachStep = false)
    (known : ∀ s ∈ policy.steps, s ≠ .cacheSets → KnownUnder I G D s)
    (start : ∀ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      I policy.steps.toList s ∧ R policy.steps.toList s ∧ BigNumericBefore policy.steps.toList)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : FirTalos.Linker.Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved G D out c ρ ∧ DeclResolved F Ext out c ρ ∧
        (∃ x, I [] x ∧ R [] x ∧ Has x.functions bigNumericNatGroup ∧ Ends x out d ρ) ∧
        MarkerResolved out c := by
  let J := fun ss mod => I ss mod ∧ BigNumericNamesReady ss mod
  have invJ : PlanInvariant J := inv.and bigNumericNamesReady_invariant
  let R' := fun ss mod => R ss mod ∧ BigNumericReady ss mod
  have runR' : RunInvariant R' := {
    cache := fun h ok => ⟨run.cache h.1 ok, bigNumericReady_runInvariant.cache h.2 ok⟩
    tails := fun n t h => ⟨run.tails n t h.1, bigNumericReady_runInvariant.tails n t h.2⟩
    plan := fun p h ok => ⟨run.plan p h.1 ok, bigNumericReady_runInvariant.plan p h.2 ok⟩ }
  let P := fun s x c => I [] x ∧ R [] x ∧ Has x.functions bigNumericNatGroup ∧
    MarkerStage (s : Fir.Wasm.Module).closureDescriptors s.functions x.functions c
  have plans : ∀ p s x, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      ∃ c, Joint G D F Ext s.functions.size s.functions x.functions c ∧ P s x c := by
    intro p s x install front steps
    obtain ⟨readyI, actualR, hBefStart⟩ := start p s install front
    have hReadyJ : J ((#[] : Array ResidentLinker.Step).toList ++ policy.steps.toList) s :=
      ⟨readyI, .inl hBefStart⟩
    have hReadyR' : R' ((#[] : Array ResidentLinker.Step).toList ++ policy.steps.toList) s :=
      ⟨actualR, .inl hBefStart⟩
    have hHasAfter : ∀ {xs : Array ResidentLinker.Step} {rest : List ResidentLinker.Step}
        {a b : Fir.Wasm.Module},
        (∀ t ∈ xs, t ≠ .cacheSets ∧ isTailCallStep t = false) →
        J (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
        (∀ n, Ext n → ∀ t ∈ xs, ∀ {ts} m' out', J (t :: (ts ++ rest)) m' →
          applyStep false t m' = .ok out' → Slots n n m'.functions out'.functions) ∨
        HasNames b.functions bigNumericNatGroup := by
      intro xs rest a b hGood hJ hPlanOk
      rcases hJ.2 with hBefAll | hHasA
      · rcases bigNumericBefore_append hBefAll with hInXs | ⟨_, hNoneInXs⟩
        · rcases persistentPlan xs a b hPlanOk with ⟨hEmpty, _⟩ | ⟨p', _, r'⟩
          · rw [Array.isEmpty_iff.mp hEmpty] at hInXs; cases hInXs
          · exact .inr (hasNames_of_has (plan_new r' (steps_bigNumericReady
              (fun t mt => (hGood t (Array.mem_toList_iff.mp mt)).2) hInXs r'.steps)
              bigNumericNatGroup_real))
        · left
          intro n ext t hTIn ts m' out' _ hStepOk
          have hNot := hNoneInXs t (Array.mem_toList_iff.mpr hTIn)
          exact sparesBefore t (hGood t hTIn).1 hNot.1 hNot.2.1 hNot.2.2 (hGood t hTIn).2
            n ext m' out' hStepOk
      · rcases persistentPlan xs a b hPlanOk with ⟨_, rfl⟩ | ⟨_, _, r'⟩
        · exact .inr hHasA
        · exact .inr (plan_hasNames_of_old r' hHasA)
    obtain ⟨c, joint, mark⟩ := planned_group_joint_marked (I := J) invJ
      (fun {_} m' hJ' => own m' hJ'.1) hHasAfter
      s.functions.size policy.steps.toList
      (fun t mem nc light => ⟨nc, light, (known t (by simpa using mem) nc).weaken (fun _ _ h => h.1),
        fun n ext {_} m' out' hJ' hOk => external t nc light n ext m' out' hJ'.2 hOk⟩)
      #[] (by simp) hReadyJ steps
    have hEndJ := planned_invariant invJ _ _ #[] (by simp) _ _ hReadyJ steps
    have hEndR' := planned_run runR' _ _ #[] (by simp) _ _ hReadyR' steps
    have hEndBN : Has x.functions bigNumericNatGroup := hEndR'.2.resolve_left (by simp [BigNumericBefore])
    exact ⟨c, joint, hEndJ.1, hEndR'.1, hEndBN, mark (by simp)⟩
  obtain ⟨p, s, first, front, c, ρ, shape, resolved, ext, x, ⟨held, actual, hasBN, mark⟩, last, finish⟩ :=
    link_joint_post (policy := policy) (P := P) planned named declFree plans ok
  exact ⟨p, s, first, front, c, ρ, shape, resolved, ext, ⟨x, held, actual, hasBN, last⟩, finish mark⟩

/-- Policy-abstract core + cache + `bigNumericNatGroup`-backed external placement. -/
theorem link_core_caches_with_bigNumeric_group
    {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop}
    {config : ResidentPanicReport.Config} {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (external : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n →
      GroupInstalls BigNumericNamesReady F bigNumericNatGroup n s)
    (sparesBefore : ∀ s, s ≠ .cacheSets → s ≠ .bigNumeric → s ≠ .fixedWidthAvailable →
      s ≠ .usizeAvailable → isTailCallStep s = false → ∀ n, Ext n →
      ∀ m out, applyStep false s m = .ok out → Slots n n m.functions out.functions)
    (plain : policy.validateEachStep = false)
    (order : AllocatorOrder policy) (ahead : FrontierOrder policy) (bnOrder : BigNumericOrder policy)
    (start : ∀ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      s.initializers = source.initializers ∧ s.globals = #[])
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : FirTalos.Linker.Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        Resolved CacheSets IsCacheSet out c ρ ∧ MarkerResolved out c ∧ FloorLinked source out d c ρ ∧
        DeclResolved F Ext out c ρ ∧
        (∃ x, Has x.functions bigNumericNatGroup ∧ Ends x out d ρ) ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op → Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  let G := ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
    (Guarded (AllocatingMaker source) AllocatingOps)).or
    (FloorSets source.cacheGlobalCount)
  let D := fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op
  have notCache : ∀ op, NonAllocatingOps op ∨ AllocatingOps op →
      ResidentCache.isCacheSet op = false := fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have core : ∀ s, s ≠ .cacheSets → KnownUnder (AllocReady source)
      ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
        (Guarded (AllocatingMaker source) AllocatingOps))
      (fun op => NonAllocatingOps op ∨ AllocatingOps op) s := fun s nc =>
    (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc)).or
      (KnownUnder.guarded (allocating_known source s))
  obtain ⟨p, s, install, front, c, ρ, shape, all, declarations, ⟨x, _, at_, hasBN, ends⟩, marker⟩ :=
    link_bigNumeric_group_run declFree external sparesBefore
      ((allocReady_invariant source).and (slotsReady_invariant source))
      (frontierAt_run source) (G := G) (D := D)
      (fun {_} x' ready => by
        rintro op (one | one) set k floor f floors index made
        · rw [notCache op one] at set; cases set
        · exact .inr (floorSets_own source x' ready.2 op one set k floor f floors index made))
      (by
        rintro op p' f _ ((⟨non, made⟩ | ⟨_, made⟩) | made)
        · exact nonAllocatingRecycled_free _ _ _ non made
        · exact (allocating_core made).free
        · exact cacheSets_free made.cacheSets)
      plain
      (fun s _ other => ((core s other).weaken fun _ _ h => h.1).or (floorSets_known _ s other).under)
      (fun p s install front =>
        have rest := start p s install front
        ⟨⟨allocReady_start order.before install front,
          rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩,
          ⟨rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩,
          bnOrder.before⟩) ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inl h)) ?_
    rintro op p' f b ((⟨_, made⟩ | ⟨a, _⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
    · cases notCache _ (.inl b)
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inr h)) ?_
    rintro op p' f a ((⟨b, _⟩ | ⟨_, made⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
    · cases notCache _ (.inr a)
  have floor : Resolved (FloorSets source.cacheGlobalCount) IsCacheSet out c ρ := by
    refine all.pick (fun _ => .inr) ?_
    rintro _ p' f ⟨_, _, rfl⟩ ((⟨b, _⟩ | ⟨a, _⟩) | made)
    · cases notCache _ (.inl b)
    · cases notCache _ (.inr a)
    · exact made
  exact ⟨p, s, install, front, c, ρ, shape, non, alloc,
    floor.pick (fun _ h => h) (fun _ _ _ _ made => made.cacheSets),
    marker, ⟨floor, x, at_, ends⟩, declarations, ⟨x, hasBN, ends⟩,
    fun _ h => h.elim (nonAllocatingRecycled_falls non) (allocating_falls alloc)⟩

/-- Shared code/global placement for core ops, cache ops, AND a `bigNumericNatGroup`-backed
external helper family, exposing the pre-pruning witness `Has x.functions bigNumericNatGroup ∧ Ends x art.linked d ρ`! -/
theorem compiled_core_caches_with_bigNumeric_group
    {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop}
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (external : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n →
      GroupInstalls BigNumericNamesReady F bigNumericNatGroup n s)
    (sparesBefore : ∀ s, s ≠ .cacheSets → s ≠ .bigNumeric → s ≠ .fixedWidthAvailable →
      s ≠ .usizeAvailable → isTailCallStep s = false → ∀ n, Ext n →
      ∀ m out, applyStep false s m = .ok out → Slots n n m.functions out.functions)
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : FirTalos.Linker.Code) (ρ : Nat → Nat) (g : Nat),
      CoreCachePlaced entries art p s d c ρ g ∧
      DeclResolved F Ext art.linked c ρ ∧
      ∃ x, Has x.functions bigNumericNatGroup ∧ Ends x art.linked d ρ := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  obtain ⟨g, heap⟩ := FirTalos.Linker.compiled_heapStart success
  have storage := (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source success)).2.1
  have empty : (prepare art.source).globals = #[] :=
    (FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans storage
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, caches, marker, floor, declarations,
      bnWitness, falls⟩ :=
    link_core_caches_with_bigNumeric_group declFree external sparesBefore rfl
      (closed_before_allocator _ _) (closed_frontier_ahead _ _) (closed_before_bigNumeric _ _)
      (fun p s first front => ⟨(front_rest front).1.trans (install_rest first).1,
        (front_rest front).2.trans ((install_rest first).2.trans empty)⟩) link
  exact ⟨p, s, d, c, ρ, g,
    ⟨install, front, shape, non, alloc, caches, marker, floor, heap, falls⟩,
    declarations, bnWitness⟩

/-! ## 4. Concrete linker installation proofs (`.bigNumeric`, `.fixedWidthAvailable`, `.usizeAvailable`, `.floatAvailable`) -/

private theorem slots_of_map {n t : Name} {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (hBlock : ∀ l b, φ (.block l b) = .block l (b.map φ))
    (hCall : φ (.call (.declaration n)) = .call (.declaration t))
    (fs : Array Fir.Wasm.Function) :
    Slots n t fs (fs.map fun f => { f with body := f.body.map φ }) := by
  intro i f hAt
  obtain ⟨hLt, rfl⟩ := Array.getElem?_eq_some_iff.mp hAt
  refine ⟨{ fs[i] with body := fs[i].body.map φ }, ?_, fun hCells => ⟨⟨hCells.name, ?_⟩, ?_⟩⟩
  · rw [Array.getElem?_map, Array.getElem?_eq_getElem hLt]; rfl
  · intro ins hMem
    obtain ⟨orig, hOrigMem, rfl⟩ := List.mem_map.mp hMem
    obtain ⟨l, b, rfl⟩ := hCells.blocks orig hOrigMem
    exact ⟨l, b.map φ, hBlock l b⟩
  · intro j l hBody
    rw [List.getElem?_map, hBody]
    simp [hBlock, hCall]

private theorem slots_append {n t : Name} {a b c : Array Fir.Wasm.Function}
    (h : Slots n t a b) : Slots n t a (b ++ c) := by
  intro i f hAt
  obtain ⟨g, hGAt, hSlot⟩ := h i f hAt
  obtain ⟨hLt, rfl⟩ := Array.getElem?_eq_some_iff.mp hGAt
  refine ⟨b[i], ?_, hSlot⟩
  rw [Array.getElem?_append_left hLt, Array.getElem?_eq_getElem hLt]

section CallSiteUntouched

open private rewriteFunction rewriteInstructions rewriteInstruction
  from Fir.Wasm.Emit.ResidentCallSite

private theorem slots_callSite_untouched {n : Name} {r : Array ResidentCallSite.Rewrite}
    (hNone : r.find? (·.target == .declaration n) = none)
    {m : Fir.Wasm.Module} {out : Array Fir.Wasm.Function}
    (hOk : ResidentCallSite.rewriteModuleFunctions r m = .ok out) :
    Slots n n m.functions out := by
  unfold ResidentCallSite.rewriteModuleFunctions at hOk
  obtain ⟨_, _, hMapM⟩ := bind_ok hOk
  intro i f hAt
  have hAtList : m.functions.toList[i]? = some f := Array.getElem?_toList.trans hAt
  rw [Array.mapM_eq_mapM_toList] at hMapM
  cases hL : m.functions.toList.mapM (rewriteFunction r) with
  | error _ => simp [hL] at hMapM
  | ok ys =>
    simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hMapM
    subst hMapM
    obtain ⟨g, hGAt, hRewrite⟩ := list_mapM_getElem? hL hAtList
    refine ⟨g, Array.getElem?_toList.symm.trans hGAt, ?_⟩
    unfold rewriteFunction at hRewrite
    obtain ⟨x, hRes, hEq⟩ := bind_ok hRewrite
    cases hEq
    have hRef := refine_same r f
    have hKeep := FirTalos.Linker.reserveLocals_keeps hRes
    have hBodyX : x.body = f.body := by rw [hKeep.body, FirTalos.Linker.subst_keep, hRef.body]
    have hNameX : x.name = f.name := hKeep.name.trans hRef.name
    intro hCells
    have hCellsX : Cells x := ⟨by rw [hNameX]; exact hCells.name, by rw [hBodyX]; exact hCells.blocks⟩
    have hList : ∀ bs : List Fir.Wasm.Instruction,
        (∀ ins ∈ bs, ∃ l b, ins = Fir.Wasm.Instruction.block l b) →
        (rewriteInstructions r bs).length = bs.length ∧
        (∀ ins ∈ rewriteInstructions r bs, ∃ l b, ins = Fir.Wasm.Instruction.block l b) ∧
        (∀ (j : Nat) l, bs[j]? = some (Fir.Wasm.Instruction.block l [.call (.declaration n)]) →
          (rewriteInstructions r bs)[j]? = some (Fir.Wasm.Instruction.block l [.call (.declaration n)])) := by
      intro bs
      induction bs with
      | nil =>
        intro _
        simp [rewriteInstructions]
      | cons hd tl ih =>
        intro hBs
        obtain ⟨l0, b0, rfl⟩ := hBs hd (by simp)
        obtain ⟨hLen, hBlks, hAtJ⟩ := ih (fun ins hm => hBs ins (List.mem_cons_of_mem _ hm))
        have hStep : rewriteInstructions r (Fir.Wasm.Instruction.block l0 b0 :: tl) =
            Fir.Wasm.Instruction.block l0 (rewriteInstructions r b0) ::
            rewriteInstructions r tl := by
          simp [rewriteInstructions, rewriteInstruction]
        rw [hStep]
        refine ⟨by simp [hLen], ?_, ?_⟩
        · intro ins hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨l0, _, rfl⟩
          · exact hBlks ins hm'
        · intro j l hJ
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq,
              Fir.Wasm.Instruction.block.injEq] at hJ ⊢
            obtain ⟨rfl, rfl⟩ := hJ
            simp [rewriteInstructions, rewriteInstruction, hNone]
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hJ ⊢
            exact hAtJ j' l hJ
    obtain ⟨_, hBlksOut, hAtOut⟩ := hList x.body hCellsX.blocks
    refine ⟨⟨by rw [hNameX]; exact hCells.name, hBlksOut⟩, fun j l hJ => ?_⟩
    exact hAtOut j l (by rw [hBodyX]; exact hJ)

end CallSiteUntouched

section BigNumericSpares

open private rewriteInstruction rewriteFunction replacementNames internalCallSiteRewrites
  from Fir.Wasm.Emit.ResidentBigNumeric

/-- `.bigNumeric` leaves probe slots for every non-flat declaration name (in
particular all 12 `NonAllocNatConv` and all 3 `AllocNatConv` names) untouched! -/
theorem bigNumeric_spares_nonflat {n : Name} (hNotFlat : ¬ Flat n)
    {m out : Fir.Wasm.Module} (ok : applyStep false .bigNumeric m = .ok out) :
    Slots n n m.functions out.functions := by
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hNoneCS : internalCallSiteRewrites.find? (·.target == .declaration n) = none := by
    rw [Array.find?_eq_none]
    intro rw_ hMem hEq
    have hT := eq_of_beq hEq
    simp only [internalCallSiteRewrites, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
      cases hT <;> exact hNotFlat ⟨_, rfl⟩
  have hNoneMap : replacementNames.get? n = none := by
    -- Every key in `replacementNames` is a flat `ResidentNumeric.externalName d`.
    have hAux : ∀ (ds : List Name) (acc : Std.HashMap Name Name),
        acc.get? n = none →
        (∀ d ∈ ds, Flat (ResidentNumeric.externalName d)) →
        (ds.foldl (fun names d => names.insert (ResidentNumeric.externalName d)
          (ResidentBigNumeric.externalName d)) acc).get? n = none := by
      intro ds
      induction ds with
      | nil => intro acc hAcc _; exact hAcc
      | cons d rest ih =>
        intro acc hAcc hFlat
        rw [List.foldl_cons]
        apply ih
        · have hNe : (ResidentNumeric.externalName d == n) = false := by
            rw [beq_eq_false_iff_ne]
            rintro rfl
            exact hNotFlat (hFlat d (by simp))
          simp only [Std.HashMap.get?_eq_getElem?] at hAcc ⊢
          rw [Std.HashMap.getElem?_insert, hNe]
          exact hAcc
        · intro x hx; exact hFlat x (List.mem_cons_of_mem _ hx)
    unfold replacementNames
    rw [← Array.foldl_toList]
    exact hAux _ _ (by simp) (fun d _ => ⟨_, rfl⟩)
  have hPost : Post (fun out => Slots n n m.functions out.functions)
      (ResidentBigNumeric.internalize m false) := by
    unfold ResidentBigNumeric.internalize
    simp only [Bool.false_eq_true, ite_false]
    post
    have hCS := slots_callSite_untouched hNoneCS (Binary.CompiledAbi.mapError_ok (by assumption))
    exact slots_append (slots_append (hCS.trans (slots_of_map
      (φ := rewriteInstruction replacementNames)
      (fun l b => by rw [rewriteInstruction])
      (by rw [rewriteInstruction, hNoneMap]) _)))
  exact hPost out ok'

end BigNumericSpares

section FixedWidthInstalls

open private internalizeSelected rewriteInstruction from Fir.Wasm.Emit.ResidentFixedWidth

private theorem NonAllocNatConv.fixedWidth_in_functions {k : NonAllocNatConv}
    (hFW : k.isFixedWidth = true) :
    k.helperFn ∈ ResidentFixedWidth.functions ∧
      k.helperFn.name = ResidentFixedWidth.externalName k.declName := by
  cases k with
  | usizeOfNat | usizeOfNatLT => simp [NonAllocNatConv.isFixedWidth] at hFW
  | _ => exact ⟨by simp [NonAllocNatConv.helperFn, ResidentFixedWidth.functions], rfl⟩

/-- `.fixedWidthAvailable` installs the resident helper for every one of the 10
`ResidentFixedWidth` `NonAllocNatConv` conversions (`UInt8.{ofBitVec, ofNat, ofNatLT}`,
`UInt16.ofNat`, `UInt32.{ofBitVec, ofNat, ofNatLT}`, `UInt64.{ofBitVec, ofNat, ofNatLT}`),
preserving `Slots` when absent and installing `Rooted` + `bigNumericNatGroup` calls when present! -/
theorem fixedWidth_groupInstalls (k : NonAllocNatConv) (hFW : k.isFixedWidth = true) :
    GroupInstalls BigNumericNamesReady NonAllocNatConv.SingleMakes bigNumericNatGroup
      k.declName .fixedWidthAvailable := by
  intro ss m out hReady ok
  have hHasBN : HasNames m.functions bigNumericNatGroup := bigNumericNamesReady_has_at_fixedWidth hReady
  have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
  have hHasBNOut : HasNames out.functions bigNumericNatGroup :=
    hasNames_of_names hHasBN hTrack.names
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hSingle : k.isSingleCall = true := by
    cases k <;> first | rfl | (simp [NonAllocNatConv.isFixedWidth] at hFW)
  obtain ⟨hInFns, hHelperName⟩ := k.fixedWidth_in_functions hFW
  have hPost : Post (fun out' =>
      Slots k.declName k.declName m.functions out'.functions ∨
      (k.helperFn ∈ out'.functions ∧
        Slots k.declName k.helperFn.name m.functions out'.functions))
      (ResidentFixedWidth.internalizeAvailable m false) := by
    unfold ResidentFixedWidth.internalizeAvailable
    dsimp only
    split
    · intro out' hEq; cases hEq; exact .inl (.refl _ _)
    · unfold internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals
        set ds := ResidentFixedWidth.externalDeclarations.filter fun decl =>
          m.imports.any (·.declaration? == some decl)
        by_cases hPres : ds.contains k.declName = true
        · right
          refine ⟨?_, ?_⟩
          · apply Array.mem_append_right
            refine Array.mem_filter.mpr ⟨hInFns, ?_⟩
            rw [hHelperName]
            have hInDs : k.declName ∈ ds := by
              simpa [Array.contains_iff_mem] using hPres
            exact Array.contains_iff_mem.mpr (Array.mem_map_of_mem hInDs)
          · have hMap := slots_of_map (n := k.declName) (t := k.helperFn.name)
              (φ := rewriteInstruction ds)
              (fun l b => by rw [rewriteInstruction])
              (by rw [rewriteInstruction, hPres, hHelperName]; rfl) m.functions
            exact slots_append hMap
        · left
          have hFalse : ds.contains k.declName = false := Bool.eq_false_iff.mpr hPres
          have hMap := slots_of_map (n := k.declName) (t := k.declName)
            (φ := rewriteInstruction ds)
            (fun l b => by rw [rewriteInstruction])
            (by rw [rewriteInstruction, hFalse]; rfl) m.functions
          exact slots_append hMap
  rcases hPost out ok' with hSame | ⟨hMemOut, hSlots⟩
  · exact .inl hSame
  · refine .inr ⟨k.helperFn, ⟨k, hSingle, rfl, rfl⟩, ?_, k.helperFn_calls_bigNumeric, hSlots⟩
    refine ⟨⟨k.helperFn, hMemOut, .refl _⟩, k.helperFn_settled, ?_,
      k.helperFn_real.2, k.helperFn_real.1⟩
    exact k.helperFn_calls_bigNumeric.imp (fun name ⟨h, hMem, hEq⟩ => by
      obtain ⟨g, hGMem, hGName⟩ := hHasBNOut h hMem
      exact ⟨g, hGMem, hGName.trans hEq⟩) _

/-- `.fixedWidthAvailable` leaves `USize.ofNatLT` (and any declaration not in
`ResidentFixedWidth.externalDeclarations`) untouched! -/
theorem fixedWidth_spares_other {n : Name}
    (hNotIn : ResidentFixedWidth.externalDeclarations.contains n = false)
    {m out : Fir.Wasm.Module} (ok : applyStep false .fixedWidthAvailable m = .ok out) :
    Slots n n m.functions out.functions := by
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hPost : Post (fun out' => Slots n n m.functions out'.functions)
      (ResidentFixedWidth.internalizeAvailable m false) := by
    unfold ResidentFixedWidth.internalizeAvailable
    dsimp only
    split
    · intro out' hEq; cases hEq; exact .refl _ _
    · unfold internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals
        set ds := ResidentFixedWidth.externalDeclarations.filter fun decl =>
          m.imports.any (·.declaration? == some decl)
        have hNotDs : ds.contains n = false := by
          by_contra hC
          have hT : ds.contains n = true := Bool.eq_true_of_not_eq_false hC
          have hMem := (Array.mem_filter.mp (Array.contains_iff_mem.mp hT)).1
          have hIn := Array.contains_iff_mem.mpr hMem
          rw [hNotIn] at hIn; cases hIn
        exact slots_append (slots_of_map (n := n) (t := n) (φ := rewriteInstruction ds)
          (fun l b => by rw [rewriteInstruction])
          (by rw [rewriteInstruction, hNotDs]; rfl) m.functions)
  exact hPost out ok'

/-- `.fixedWidthAvailable` installs `ResidentFixedWidth.uint32ToNatFunction` for
`UInt32.toNat` (leaving its probe slot untouched when not imported). -/
theorem fixedWidth_alloc_installs_uint32ToNat {m out : Fir.Wasm.Module}
    (ok : applyStep false .fixedWidthAvailable m = .ok out) :
    Slots ``UInt32.toNat ``UInt32.toNat m.functions out.functions ∨
    (ResidentFixedWidth.uint32ToNatFunction ∈ out.functions ∧
      Slots ``UInt32.toNat ResidentFixedWidth.uint32ToNatFunction.name
        m.functions out.functions) := by
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hInFns : ResidentFixedWidth.uint32ToNatFunction ∈ ResidentFixedWidth.functions := by
    simp [ResidentFixedWidth.functions]
  have hPost : Post (fun out' =>
      Slots ``UInt32.toNat ``UInt32.toNat m.functions out'.functions ∨
      (ResidentFixedWidth.uint32ToNatFunction ∈ out'.functions ∧
        Slots ``UInt32.toNat ResidentFixedWidth.uint32ToNatFunction.name
          m.functions out'.functions))
      (ResidentFixedWidth.internalizeAvailable m false) := by
    unfold ResidentFixedWidth.internalizeAvailable
    dsimp only
    split
    · intro out' hEq; cases hEq; exact .inl (.refl _ _)
    · unfold internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals
        set ds := ResidentFixedWidth.externalDeclarations.filter fun decl =>
          m.imports.any (·.declaration? == some decl)
        by_cases hPres : ds.contains ``UInt32.toNat = true
        · right
          refine ⟨?_, ?_⟩
          · apply Array.mem_append_right
            refine Array.mem_filter.mpr ⟨hInFns, ?_⟩
            have hInDs : ``UInt32.toNat ∈ ds := Array.contains_iff_mem.mp hPres
            exact Array.contains_iff_mem.mpr (Array.mem_map_of_mem hInDs)
          · exact slots_append (slots_of_map (n := ``UInt32.toNat)
              (t := ResidentFixedWidth.uint32ToNatFunction.name)
              (φ := rewriteInstruction ds)
              (fun l b => by rw [rewriteInstruction])
              (by rw [rewriteInstruction, hPres]; rfl) m.functions)
        · left
          have hFalse : ds.contains ``UInt32.toNat = false := Bool.eq_false_iff.mpr hPres
          exact slots_append (slots_of_map (n := ``UInt32.toNat) (t := ``UInt32.toNat)
            (φ := rewriteInstruction ds)
            (fun l b => by rw [rewriteInstruction])
            (by rw [rewriteInstruction, hFalse]; rfl) m.functions)
  exact hPost out ok'

end FixedWidthInstalls

section USizeInstalls

open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize

private theorem usize_callSiteRewrites_find_none {n : Name}
    (hNe1 : n ≠ `USize.ofNat) (hNe2 : n ≠ `USize.toNat)
    (p : ResidentCallSite.Rewrite → Bool) :
    (ResidentUSize.callSiteRewrites.filter p).find? (·.target == .declaration n) = none := by
  rw [Array.find?_eq_none]
  intro rw_ hMem hEq
  have hIn := (Array.mem_filter.mp hMem).1
  have hT := eq_of_beq hEq
  simp only [ResidentUSize.callSiteRewrites, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hIn
  rcases hIn with rfl | rfl
  · exact hNe1 (by cases hT; rfl)
  · exact hNe2 (by cases hT; rfl)

/-- `.usizeAvailable` installs `ResidentUSize.ofNatLTFunction` for `USize.ofNatLT`! -/
theorem usizeOfNatLT_groupInstalls :
    GroupInstalls BigNumericNamesReady NonAllocNatConv.SingleMakes bigNumericNatGroup
      `USize.ofNatLT .usizeAvailable := by
  intro ss m out hReady ok
  have hHasBN : HasNames m.functions bigNumericNatGroup := bigNumericNamesReady_has_at_usize hReady
  have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
  have hHasBNOut : HasNames out.functions bigNumericNatGroup :=
    hasNames_of_names hHasBN hTrack.names
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hInFns : ResidentUSize.ofNatLTFunction ∈ ResidentUSize.functions := by
    simp [ResidentUSize.functions]
  have hPost : Post (fun out' =>
      Slots `USize.ofNatLT `USize.ofNatLT m.functions out'.functions ∨
      (ResidentUSize.ofNatLTFunction ∈ out'.functions ∧
        Slots `USize.ofNatLT ResidentUSize.ofNatLTFunction.name m.functions out'.functions))
      (ResidentUSize.internalizeAvailable m false) := by
    unfold ResidentUSize.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      set present := ResidentUSize.externalDeclarations.filter fun declaration =>
        m.imports.any (·.declaration? == some declaration)
      have hCS := slots_callSite_untouched
        (usize_callSiteRewrites_find_none (n := `USize.ofNatLT) (by decide) (by decide) _)
        (Binary.CompiledAbi.mapError_ok (by assumption))
      by_cases hPres : present.contains `USize.ofNatLT = true
      · right
        refine ⟨?_, ?_⟩
        · apply Array.mem_append_right
          refine Array.mem_filter.mpr ⟨hInFns, ?_⟩
          have hInP : `USize.ofNatLT ∈ present := Array.contains_iff_mem.mp hPres
          exact Array.contains_iff_mem.mpr (Array.mem_map_of_mem hInP)
        · exact slots_append (hCS.trans (slots_of_map (n := `USize.ofNatLT)
            (t := ResidentUSize.ofNatLTFunction.name)
            (φ := rewriteInstruction present)
            (fun l b => by rw [rewriteInstruction])
            (by rw [rewriteInstruction, hPres]; rfl) _))
      · left
        have hFalse : present.contains `USize.ofNatLT = false := Bool.eq_false_iff.mpr hPres
        exact slots_append (hCS.trans (slots_of_map (n := `USize.ofNatLT) (t := `USize.ofNatLT)
          (φ := rewriteInstruction present)
          (fun l b => by rw [rewriteInstruction])
          (by rw [rewriteInstruction, hFalse]; rfl) _))
  rcases hPost out ok' with hSame | ⟨hMemOut, hSlots⟩
  · exact .inl hSame
  · refine .inr ⟨ResidentUSize.ofNatLTFunction, ⟨.usizeOfNatLT, rfl, rfl, rfl⟩,
      ?_, NonAllocNatConv.usizeOfNatLT.helperFn_calls_bigNumeric, hSlots⟩
    refine ⟨⟨ResidentUSize.ofNatLTFunction, hMemOut, .refl _⟩,
      NonAllocNatConv.usizeOfNatLT.helperFn_settled, ?_,
      NonAllocNatConv.usizeOfNatLT.helperFn_real.2, NonAllocNatConv.usizeOfNatLT.helperFn_real.1⟩
    exact NonAllocNatConv.usizeOfNatLT.helperFn_calls_bigNumeric.imp (fun name ⟨h, hMem, hEq⟩ => by
      obtain ⟨g, hGMem, hGName⟩ := hHasBNOut h hMem
      exact ⟨g, hGMem, hGName.trans hEq⟩) _

/-- `.usizeAvailable` leaves every declaration outside `ResidentUSize.externalDeclarations`
(in particular all 10 `ResidentFixedWidth` `NonAllocNatConv` ops) untouched! -/
theorem usize_spares_other {n : Name}
    (hNotIn : ResidentUSize.externalDeclarations.contains n = false)
    {m out : Fir.Wasm.Module} (ok : applyStep false .usizeAvailable m = .ok out) :
    Slots n n m.functions out.functions := by
  have hNe1 : n ≠ `USize.ofNat := by
    rintro rfl; simp [ResidentUSize.externalDeclarations] at hNotIn
  have hNe2 : n ≠ `USize.toNat := by
    rintro rfl; simp [ResidentUSize.externalDeclarations] at hNotIn
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hPost : Post (fun out' => Slots n n m.functions out'.functions)
      (ResidentUSize.internalizeAvailable m false) := by
    unfold ResidentUSize.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      set present := ResidentUSize.externalDeclarations.filter fun declaration =>
        m.imports.any (·.declaration? == some declaration)
      have hCS := slots_callSite_untouched
        (usize_callSiteRewrites_find_none hNe1 hNe2 _)
        (Binary.CompiledAbi.mapError_ok (by assumption))
      have hNotP : present.contains n = false := by
        by_contra hC
        have hT : present.contains n = true := Bool.eq_true_of_not_eq_false hC
        have hMem := (Array.mem_filter.mp (Array.contains_iff_mem.mp hT)).1
        have hIn := Array.contains_iff_mem.mpr hMem
        rw [hNotIn] at hIn; cases hIn
      exact slots_append (hCS.trans (slots_of_map (n := n) (t := n)
        (φ := rewriteInstruction present)
        (fun l b => by rw [rewriteInstruction])
        (by rw [rewriteInstruction, hNotP]; rfl) _))
  exact hPost out ok'

end USizeInstalls

section FloatAllocInstalls

open private internalizeRuntime internalizeRuntimeOne rewriteRuntimeFunction
  rewriteRuntimeInstruction rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat

private theorem float_runtime_slots (n : Name) (m : Fir.Wasm.Module) :
    Post (fun out => Slots n n m.functions out.functions)
      (internalizeRuntime m) := by
  have hOne : ∀ (mod : Fir.Wasm.Module) (op : RuntimeOp),
      Post (fun out => Slots n n mod.functions out.functions)
        (internalizeRuntimeOne mod op) := by
    intro mod op
    unfold internalizeRuntimeOne
    post
    exact slots_append (c := #[_]) (slots_of_map (n := n) (t := n)
      (φ := rewriteRuntimeInstruction op _)
      (fun l b => by rw [rewriteRuntimeInstruction])
      (by simp [rewriteRuntimeInstruction]) mod.functions)
  have hFold : ∀ (ops : List RuntimeOp) (mod : Fir.Wasm.Module),
      Post (fun out => Slots n n mod.functions out.functions)
        (ops.foldlM internalizeRuntimeOne mod) := by
    intro ops
    induction ops with
    | nil => intro mod out hOk; cases hOk; exact .refl _ _
    | cons op rest ih =>
      intro mod out hOk
      rw [List.foldlM_cons] at hOk
      obtain ⟨mid, h1, h2⟩ := bind_ok hOk
      exact (hOne mod op mid h1).trans (ih mid out h2)
  unfold internalizeRuntime
  dsimp only
  rw [← Array.foldlM_toList]
  exact hFold _ m

private theorem float_uint64ToNat_step (present : Array Name) (m mid : Fir.Wasm.Module)
    (hRT : Slots ``UInt64.toNat ``UInt64.toNat m.functions mid.functions) :
    Slots ``UInt64.toNat ``UInt64.toNat m.functions
      ((mid.functions.map fun f => { f with body := f.body.map (rewriteExternalInstruction present) }) ++
        ResidentFloat.externalFunctions.filter fun f =>
          (present.map ResidentFloat.externalName).contains f.name) ∨
    (ResidentFloat.uint64ToNatFunction ∈
      ((mid.functions.map fun f => { f with body := f.body.map (rewriteExternalInstruction present) }) ++
        ResidentFloat.externalFunctions.filter fun f =>
          (present.map ResidentFloat.externalName).contains f.name) ∧
      Slots ``UInt64.toNat ResidentFloat.uint64ToNatFunction.name m.functions
        ((mid.functions.map fun f => { f with body := f.body.map (rewriteExternalInstruction present) }) ++
          ResidentFloat.externalFunctions.filter fun f =>
            (present.map ResidentFloat.externalName).contains f.name)) := by
  have hInFns : ResidentFloat.uint64ToNatFunction ∈ ResidentFloat.externalFunctions := by
    simp [ResidentFloat.externalFunctions]
  by_cases hPres : present.contains ``UInt64.toNat = true
  · right
    refine ⟨?_, ?_⟩
    · apply Array.mem_append_right
      refine Array.mem_filter.mpr ⟨hInFns, ?_⟩
      have hInP : ``UInt64.toNat ∈ present := Array.contains_iff_mem.mp hPres
      exact Array.contains_iff_mem.mpr (Array.mem_map_of_mem hInP)
    · have hMap := slots_of_map (n := ``UInt64.toNat)
        (t := ResidentFloat.uint64ToNatFunction.name)
        (φ := rewriteExternalInstruction present)
        (fun l b => by rw [rewriteExternalInstruction])
        (by rw [rewriteExternalInstruction, hPres]; rfl) mid.functions
      exact slots_append (hRT.trans hMap)
  · left
    have hFalse : present.contains ``UInt64.toNat = false := Bool.eq_false_iff.mpr hPres
    have hMap := slots_of_map (n := ``UInt64.toNat) (t := ``UInt64.toNat)
      (φ := rewriteExternalInstruction present)
      (fun l b => by rw [rewriteExternalInstruction])
      (by rw [rewriteExternalInstruction, hFalse]; rfl) mid.functions
    exact slots_append (hRT.trans hMap)

/-- `.floatAvailable` installs `ResidentFloat.uint64ToNatFunction` for `UInt64.toNat`
(leaving its probe slot untouched when not imported). -/
theorem float_alloc_installs_uint64ToNat {m out : Fir.Wasm.Module}
    (ok : applyStep false .floatAvailable m = .ok out) :
    Slots ``UInt64.toNat ``UInt64.toNat m.functions out.functions ∨
    (ResidentFloat.uint64ToNatFunction ∈ out.functions ∧
      Slots ``UInt64.toNat ResidentFloat.uint64ToNatFunction.name
        m.functions out.functions) := by
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hPost : Post (fun out' =>
      Slots ``UInt64.toNat ``UInt64.toNat m.functions out'.functions ∨
      (ResidentFloat.uint64ToNatFunction ∈ out'.functions ∧
        Slots ``UInt64.toNat ResidentFloat.uint64ToNatFunction.name
          m.functions out'.functions))
      (ResidentFloat.internalizeAvailable m false) := by
    unfold ResidentFloat.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    refine Post.ite (fun _ => Post.pure (.inl (.refl _ _))) (fun _ => ?_)
    refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
    refine Post.ite (fun _ => Post.ite (fun _ => ?_) (fun _ => Post.throw)) (fun _ => ?_) <;>
    refine Post.ite (fun _ => Post.ite (fun _ => ?_) (fun _ => Post.throw)) (fun _ => ?_) <;>
    exact Post.keep (fun _ _ => Post.keep (fun mid hRT => Post.keep (fun _ _ =>
      Post.pure (float_uint64ToNat_step _ m mid (float_runtime_slots ``UInt64.toNat m mid hRT)))))
  exact hPost out ok'

end FloatAllocInstalls

/-- Combined `GroupInstalls` for ALL 11 single-call `NonAllocNatConv` ops across
`.bigNumeric`, `.fixedWidthAvailable`, `.usizeAvailable`, and any other step `s`
that leaves `k.declName` probe slots untouched! -/
theorem singleCallNatConv_groupInstalls (k : NonAllocNatConv) (hSingle : k.isSingleCall = true)
    (otherSteps : ∀ s, s ≠ .cacheSets → s ≠ .bigNumeric → s ≠ .fixedWidthAvailable →
      s ≠ .usizeAvailable → isTailCallStep s = false →
      ∀ m out, applyStep false s m = .ok out → Slots k.declName k.declName m.functions out.functions) :
    ∀ s, s ≠ .cacheSets → isTailCallStep s = false →
      GroupInstalls BigNumericNamesReady NonAllocNatConv.SingleMakes bigNumericNatGroup k.declName s := by
  intro s hNC hPlain
  by_cases hBN : s = .bigNumeric
  · subst hBN
    intro m out _ ok
    exact .inl (bigNumeric_spares_nonflat k.not_flat ok)
  by_cases hFW : s = .fixedWidthAvailable
  · subst hFW
    cases hIsFW : k.isFixedWidth with
    | true => exact fixedWidth_groupInstalls k hIsFW
    | false =>
      have hK : k = .usizeOfNatLT := by
        cases k <;> simp [NonAllocNatConv.isSingleCall, NonAllocNatConv.isFixedWidth] at hSingle hIsFW ⊢
      subst hK
      intro m out _ ok
      have hNotIn : ResidentFixedWidth.externalDeclarations.contains `USize.ofNatLT = false := by
        rw [Bool.eq_false_iff]; intro hC
        have hM := Array.contains_iff_mem.mp hC
        simp [ResidentFixedWidth.externalDeclarations] at hM
      exact .inl (fixedWidth_spares_other hNotIn ok)
  by_cases hUS : s = .usizeAvailable
  · subst hUS
    cases hIsFW : k.isFixedWidth with
    | true =>
      intro m out _ ok
      have hNotIn : ResidentUSize.externalDeclarations.contains k.declName = false := by
        rw [Bool.eq_false_iff]; intro hC
        have hM := Array.contains_iff_mem.mp hC
        cases k <;> simp [NonAllocNatConv.isFixedWidth, NonAllocNatConv.declName,
          ResidentUSize.externalDeclarations] at hIsFW hM
      exact .inl (usize_spares_other hNotIn ok)
    | false =>
      have hK : k = .usizeOfNatLT := by
        cases k <;> simp [NonAllocNatConv.isSingleCall, NonAllocNatConv.isFixedWidth] at hSingle hIsFW ⊢
      subst hK
      exact usizeOfNatLT_groupInstalls
  · intro m out _ ok
    exact .inl (otherSteps s hNC hBN hFW hUS hPlain m out ok)

/-! ## 5. End-to-end `MixedPlacement` and 3-clause `MeetsContract binaryModel` theorems -/

/-- Static declaration evidence that every `.extern` declaration in `mod` is one
of the 11 single-call non-allocating `Nat → FixedWidth` conversions, with
non-panic metadata and matching physical ABI signature. -/
def SingleCallNatConvDecls (mod : Spec.Module) : Prop :=
  ∀ n d, mod.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    ∃ k : NonAllocNatConv, k.isSingleCall = true ∧ k.declName = n

/-- Every `SingleCallNatConvDecls` external declaration name is hierarchical and
therefore absent from `art.linked.functions`. -/
theorem SingleCallNatConvDecls.absent {mod : Spec.Module} {entries : Array Name}
    {art : BinaryArtifact}
    (typed : SingleCallNatConvDecls mod)
    (compiled : compileBinaryArtifact mod.program entries = .ok art) :
    ∀ n, ExternalDecl mod n → ∀ f ∈ art.linked.functions, f.name ≠ n := by
  rintro n ⟨d, found, attr, ext⟩
  obtain ⟨_, k, _, rfl⟩ := typed n d found attr ext
  exact FirTalos.Binary.ExternalNames.hierarchical_absent (m := mod) compiled
    (FirTalos.Binary.ExternalNames.closed_steps _ _) found ext k.not_flat

private theorem externalImport_isPanicCore_eq {d : Spec.Decl} {attr : ExternAttrData}
    {imp : Fir.Wasm.Import} {types : Fir.Wasm.ExternalTypes}
    (hExtVal : d.value = .extern attr)
    (hImp : Fir.Wasm.externalImport d = .ok imp)
    (hTypes : imp.externalTypes? = some types) :
    types.isPanicCore = Spec.isPanicCore d.name attr := by
  unfold Fir.Wasm.externalImport at hImp
  dsimp only at hImp
  cases hSig : ({ params := d.params.map (·.type), result := d.type } : Fir.Wasm.ExternalTypes).signature with
  | error _ => simp [hSig, Bind.bind, Except.bind] at hImp
  | ok sig =>
    simp only [hSig, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hImp
    cases hImp
    simp only [Option.some.injEq] at hTypes
    cases hTypes
    simp [hExtVal]

/-- End-to-end `MixedPlacement` for the 11 single-call `NonAllocNatConv`
primitives against `canonicalNatTarget`, with ZERO `HelperFacts` hypothesis
(all helper facts are discharged directly from `LinkerFixedWidthNat`)! -/
theorem fixedWidthNat_mixedPlacement
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (typed : SingleCallNatConvDecls mod)
    (sigCheck : ∀ (k : NonAllocNatConv) (l : Nat) (srcImp : Fir.Wasm.Import),
      artifact.artifact.source.imports[l]? = some srcImp →
      srcImp.key = .external k.declName →
      srcImp.signature.params = (if k.hasProof then #[.tobject, .erased] else #[.tobject]) ∧
      srcImp.signature.results.size = 1)
    (unchanged : Unchanged artifact.artifact entries)
    (otherSteps : ∀ s, s ≠ .cacheSets → s ≠ .bigNumeric → s ≠ .fixedWidthAvailable →
      s ≠ .usizeAvailable → isTailCallStep s = false → ∀ n, ExternalDecl mod n →
      ∀ m out, applyStep false s m = .ok out → Slots n n m.functions out.functions) :
    MixedPlacement (ExternalDecl mod) entries artifact.artifact h.artifact
      (canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
        (scalarExternalTarget mod)) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  have hFree : ∀ n f, ExternalDecl mod n → NonAllocNatConv.SingleMakes n f → Free f.name := by
    rintro n f _ ⟨k, _, _, rfl⟩
    exact k.helperFn_free
  have hExt : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, ExternalDecl mod n →
      GroupInstalls BigNumericNamesReady NonAllocNatConv.SingleMakes bigNumericNatGroup n s := by
    intro s hNC hPlain n ext
    obtain ⟨d, found, attr, isExt⟩ := ext
    obtain ⟨_, k, hSingle, rfl⟩ := typed n d found attr isExt
    exact singleCallNatConv_groupInstalls k hSingle
      (fun t hT1 hT2 hT3 hT4 hTP m' out' hOk =>
        otherSteps t hT1 hT2 hT3 hT4 hTP k.declName ⟨d, found, attr, isExt⟩ m' out' hOk)
      s hNC hPlain
  obtain ⟨p, s, d, c, ρ, _, placed, declRes, x, hasBN, ends⟩ :=
    compiled_core_caches_with_bigNumeric_group hFree hExt otherSteps compiled
  have hExtPlaced : ExtPlaced (ExternalDecl mod) artifact.artifact h.artifact c ρ
      (canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
        (scalarExternalTarget mod)) := by
    intro n ext l found
    rcases declRes n ext with same | ⟨f, ⟨k, hSingle, rfl, rfl⟩, call, moved⟩
    · exact .inl ⟨same, typed.absent compiled n ext⟩
    · refine .inr ⟨k.helperFn, call, k.helperFn_still, moved, ?_⟩
      refine k.scalarHelperOperation (mod := mod) hasBN ends fun srcImp hAt hKey => ?_
      have hS := sigCheck k l srcImp hAt hKey
      refine ⟨hS.1, hS.2, fun types hTypes => ?_⟩
      obtain ⟨decl, attr, hDeclFound, hDeclExt, hExtImp⟩ :=
        sourceExternal_of_key accepted compiled (Array.mem_of_getElem? hAt) hKey
      have hDeclName : decl.name = k.declName := by
        simpa [Program.findDecl?] using Array.find?_some hDeclFound
      have hNP := (typed k.declName decl hDeclFound attr hDeclExt).1
      rw [externalImport_isPanicCore_eq hDeclExt hExtImp hTypes, hDeclName]
      exact hNP
  exact ⟨p, d, s, c, ρ, placed.install, placed.front, placed.shape,
    unchanged p d placed.install, placed.non, placed.alloc, hExtPlaced⟩

/-- **End-to-end 3-clause binary contract (`MeetsContract binaryModel`)** for
regular and simple-ground entries whose private externals are drawn from the
11 single-call `NonAllocNatConv` conversions (`UInt8.{ofBitVec, ofNat, ofNatLT}`,
`UInt16.ofNat`, `UInt32.{ofBitVec, ofNat, ofNatLT}`, `UInt64.{ofBitVec, ofNat, ofNatLT}`,
`USize.ofNatLT`) alongside any `NonAllocatingOps ∨ AllocatingOps` core runtime ops.

The intermediate hosted refinement and headroom bounds run against
`canonicalNatTarget` (matching the resident `ResidentBigNumeric.validateNaturalFunction`
contract), discharging ALL helper operation proofs directly from `LinkerFixedWidthNat`
and ALL `.bigNumeric` / `.fixedWidthAvailable` / `.usizeAvailable` linker steps! -/
theorem binaryMeetsContract_regular_or_ground_fixedWidthNat
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : SingleCallNatConvDecls mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      NonAllocatingOps op ∨ AllocatingOps op)
    (sigCheck : ∀ (k : NonAllocNatConv) (l : Nat) (srcImp : Fir.Wasm.Import),
      artifact.artifact.source.imports[l]? = some srcImp →
      srcImp.key = .external k.declName →
      srcImp.signature.params = (if k.hasProof then #[.tobject, .erased] else #[.tobject]) ∧
      srcImp.signature.results.size = 1)
    (unchanged : Unchanged artifact.artifact entries)
    (otherSteps : ∀ s, s ≠ .cacheSets → s ≠ .bigNumeric → s ≠ .fixedWidthAvailable →
      s ≠ .usizeAvailable → isTailCallStep s = false → ∀ n, ExternalDecl mod n →
      ∀ m out, applyStep false s m = .ok out → Slots n n m.functions out.functions)
    (canonicalRel : OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src
      (canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
        (scalarExternalTarget mod)))
    (canonicalFrugal : Frugal mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src
      (canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
        (scalarExternalTarget mod)))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ScalarHandled mod src entry input)
    (transfer : ∀ input init,
      LegalInput mod entry (binarySlots artifact.artifact) src
        (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      RelatedStart (binaryHeapRel artifact.artifact) artifact input init →
      (∃ base : Nat, base + floorBytes < wordModulus ∧
        init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
      ∀ prims other,
        Hosts mod prims (binaryHeapRel artifact.artifact) other
          (canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
            (scalarExternalTarget mod)) →
        Frugal mod (binaryHeapRel artifact.artifact) other
          (canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
            (scalarExternalTarget mod)) →
        SmallRun mod other entry input → SmallRun mod src entry input) :
    MeetsContract binaryModel artifact src
      (canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
        (scalarExternalTarget mod)) := by
  set tgt := canonicalNatTarget mod (ClosureTables.ofModule h.artifact.symbolic)
    (scalarExternalTarget mod)
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  have imports : ExternalImports (ExternalDecl mod) artifact.artifact.source := by
    intro i mem
    cases key : i.key with
    | runtime op => exact .inl ⟨op, rfl, ops i mem op key⟩
    | external n =>
      obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
      exact .inr ⟨n, rfl, d, found, attr, ext⟩
  have fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ artifact.artifact.source.functions,
      n ≠ reference artifact.artifact.source f.name := by
    rintro n ⟨d, found, attr, external⟩
    exact external_fresh (mod := mod) compiled n d attr found external
  have nonallocating : ScalarExternalNoLeaf (ExternalDecl mod) := by
    rintro n ⟨d, found, attr, ext⟩
    obtain ⟨_, k, _, rfl⟩ := typed n d found attr ext
    exact k.noLeaf
  have noPanic : ¬ ExternalDecl mod ResidentPanicReport.panicFunction.name := by
    rintro ⟨d, found, attr, ext⟩
    obtain ⟨_, k, _, hEq⟩ := typed _ d found attr ext
    exact k.not_panic hEq
  have placed := fixedWidthNat_mixedPlacement artifact h accepted typed sigCheck unchanged otherSteps
  obtain ⟨c, ρ, layout, external, runtime⟩ :=
    placed.resolve compiled empty imports noPanic fresh
  obtain ⟨link, _, _⟩ := EntryLink.compiled compiled h empty
  have calls : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ClosedSource.PrivatePureScalarCallsFrom mod (Spec.stickyRcPolicy .bits32) src entry input := by
    intro input legal n st atState f xs call d attr found value _
    exact (handled input legal).invoke privateImports agrees atState call found value accepted
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src tgt := by
    rcases kind with regular | ground
    · exact compiled_meetsContract_of_protocol h src tgt accepted admissible canonicalRel (.inl regular)
    · have unslotted : entry ∉ instanceSlots h.artifact := by
        unfold instanceSlots
        rw [cacheDeclarationNames h.artifact, link.empty]
        simp
      obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry h accepted
      have nullary : d.params = #[] := by
        cases emptyParams : d.params.isEmpty with
        | true => simpa using emptyParams
        | false =>
          have reg := regular_of_nonempty_params accepted found emptyParams
          rw [ground] at reg
          cases reg
      exact compiled_meetsContract_of_simpleGround h src tgt accepted admissible canonicalRel
        (.inr unslotted) found nullary ground code repr
  have supp : SupportedExternalKeys (ExternalDecl mod) artifact.artifact.source := by
    intro i mem
    rcases imports i mem with ⟨op, eq, _⟩ | s
    · exact .inl ⟨op, eq⟩
    · exact .inr s
  refine ⟨binaryArtifactRefines_of_pinned (tgt := tgt) artifact h accepted empty layout ?_ ?_ hosted.1,
    external_headroom (tgt := tgt) artifact h accepted empty supp admissible
      canonicalRel canonicalFrugal
      (canonicalNat_cursorGrow (hostedScalar_cursorGrow (mod := mod) nonallocating))
      layout kind ?_ transfer ?_,
    binaryModel_validCutIsReal artifact src tgt⟩
  · intro same tables hosts resolved rows decoded d input init _ _
    exact (external.operations compiled imports runtime same tables resolved d init).1
  · intro input legal u run
    exact ClosedSource.outcome_privateScalar (accepted_start accepted).2 privateImports
      (calls input legal) run
  · intro input legal
    exact ClosedSource.noDefinedFailAtTime (accepted_start accepted).2 legal.trace privateImports
      (calls input legal)
  · intro same tables hosts resolved rows decoded d input init _ _
    exact (external.operations compiled imports runtime same tables resolved d init).2

end FirTalos.Linking.FixedWidthNat
