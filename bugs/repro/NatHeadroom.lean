import Fir.Compiler.ContractProbes
import Fir.Compiler.PrimitiveHost

/-!
Reproduce the headroom examples from the wide arithmetic bug card.
The dead byte array charges prior allocation to the source heap. It has no
fields, roots or target address. The two live inputs to division and remainder
are lent by the caller, which keeps both shares. The other calls use two tagged values.
-/

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Compiler.Primitives
open Lean.Compiler.LCNF.ImpureType (tobject)
open Fir.Wasm

namespace NatHeadroom

def call (name : Name) (lent : Bool) : Spec.Module :=
  let a : Spec.Param := ⟨⟨.num `x 0⟩, `x, tobject, lent⟩
  let b : Spec.Param := ⟨⟨.num `x 1⟩, `x, tobject, lent⟩
  let op := .fap name #[.fvar a.fvarId, .fvar b.fvarId]
  Spec.Module.ofProgram ⟨#[{ constDecl with
      params := #[a, b]
      value := .code (.let ⟨y, `y, tobject, op⟩ (.return y)) },
    { constDecl with name, params := #[a, b], value := .extern ⟨[]⟩ }]⟩
    (fun _ => {publicIO := false})

theorem private_call (name : Name) (lent : Bool) (imports : List Name) :
    PublicImported (call name lent) imports := by
  intro _ _ _ _ _ isPublic
  cases isPublic

def dead (b : ByteArray) : Spec.HeapCell .bits32 :=
  {object := .byteArray b, live := false, rc := 0}

def powInput (b : ByteArray) (x y : Nat)
    (hx : x ≤ WordSize.bits32.maxTaggedPayload := by decide)
    (hy : y ≤ WordSize.bits32.maxTaggedPayload := by decide) : SourceInput :=
  ⟨#[tag x hx, tag y hy], [], {heap := #[dead b]}⟩

def wideInput (b : ByteArray) (x : Nat) : SourceInput :=
  ⟨#[.object (.heap 1), .object (.heap 2)], [1, 2],
    {heap := #[dead b, {object := .natural x}, {object := .natural (2^64+1)}]}⟩

def bytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def pow := call ``Nat.pow false
def div := call ``Nat.div true
def mod := call ``Nat.mod true

-- The power result costs 52 bytes. The two wide runs do not grow the source heap.
def powStart := powInput (bytes 524238) 2 33
def divStart := wideInput (bytes 524204) (2^65)
def modStart := wideInput (bytes 524204) (2^64+2)

-- Exercise the remaining workspace cases on the same compiled functions.
-- The quotient needs 65 bits, the remainder is still the immediate 1.
def dividend := (2^64 + 1) * 2^64 + 1
def divWide := wideInput (bytes 524176) dividend
-- Exhaust the source budget. An aligned binary start can leave just eight bytes.
def modWide := wideInput (bytes 524204) dividend
def powWide := powInput (bytes 524236) 3 41

def run (m : Spec.Module) (input : SourceInput) :=
  Spec.atTime m pol scalarPrimitives.meaning (Spec.start m `zero input.args input.rt)

private def within (m : Spec.Module) : Spec.Transition .bits32 → Bool
  | .inr s =>
      decide (heapBytes s.rt.heap + traceBytes s.rt.trace ≤ floorBytes ∧
        s.frames.length ≤ floorDepth ∧ reportBytes m s.rt.trace ≤ floorReportBytes)
  | _ => false

private def result : Spec.Transition .bits32 → Option Nat
  | .inl (.terminates _ 0 (.natural v)) | .inl (.terminates _ 0 (.tagged v)) => some v
  | _ => none

def Returns (m : Spec.Module) (input : SourceInput) (answer : Nat) : Prop :=
  ∃ t v, run m input 7 = .inl (.terminates t 0 v) ∧ (v = .natural answer ∨ v = .tagged answer)

private def check (m : Spec.Module) (input : SourceInput) (answer : Nat) :=
  (List.range 7).all (fun n => within m (run m input n)) &&
    (result (run m input 7) == some answer)

/-- Check each live state and use termination to cover every later time. -/
private theorem checked {m : Spec.Module} {input : SourceInput} {answer : Nat}
    (ok : check m input answer = true) :
    SmallRun m scalarPrimitives.meaning `zero input ∧ Returns m input answer := by
  rw [check, Bool.and_eq_true] at ok
  obtain ⟨steps, last⟩ := ok
  have terminal : Returns m input answer := by
    have hr := eq_of_beq last
    unfold result at hr
    split at hr <;> first | contradiction | cases hr; exact ⟨_, _, by assumption, by simp⟩
  refine ⟨?_, terminal⟩
  obtain ⟨t, v, stop, _⟩ := terminal
  have stopped : ∀ n, 7 ≤ n → run m input n = .inl (.terminates t 0 v) := by
    intro n ge
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ge
    clear ge
    induction k with
    | zero => exact stop
    | succ k ih =>
      unfold run at ih ⊢
      rw [← Nat.add_assoc, Spec.atTime, ih]
  constructor
  · intro n t' at_
    change run m input n = _ at at_
    by_cases h : n < 7
    · have h' := List.all_eq_true.mp steps n (List.mem_range.mpr h)
      rw [at_] at h'; contradiction
    · rw [stopped n (by omega)] at at_
      cases at_
  · intro n s at_
    change run m input n = _ at at_
    by_cases h : n < 7
    · have h' := List.all_eq_true.mp steps n (List.mem_range.mpr h)
      rw [at_] at h'
      exact of_decide_eq_true h'
    · rw [stopped n (by omega)] at at_
      cases at_

set_option maxHeartbeats 2000000 in
theorem pow_small : SmallRun pow scalarPrimitives.meaning `zero powStart ∧
    Returns pow powStart (2^33) :=
  checked (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem div_small : SmallRun div scalarPrimitives.meaning `zero divStart ∧
    Returns div divStart 1 :=
  checked (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem mod_small : SmallRun mod scalarPrimitives.meaning `zero modStart ∧
    Returns mod modStart 1 :=
  checked (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem div_wide_small : SmallRun div scalarPrimitives.meaning `zero divWide ∧
    Returns div divWide (2^64) :=
  checked (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem mod_wide_small : SmallRun mod scalarPrimitives.meaning `zero modWide ∧
    Returns mod modWide 1 :=
  checked (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem pow_wide_small : SmallRun pow scalarPrimitives.meaning `zero powWide ∧
    Returns pow powWide (3^41) :=
  checked (by decide +kernel)

-- The negative endpoint has immediate payload 2^30. The shifted result
-- is the first heap natural. Both start with an empty target free list.
def intMul := call ``Int.mul true
def shift := call ``Nat.shiftLeft true
def intStart := powInput (bytes 524264) (2^30) 1
def shiftStart := powInput (bytes 524238) 1 31

set_option maxHeartbeats 2000000 in
theorem int_small : SmallRun intMul scalarPrimitives.meaning `zero intStart ∧
    Returns intMul intStart (2^30) :=
  checked (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem shift_small : SmallRun shift scalarPrimitives.meaning `zero shiftStart ∧
    Returns shift shiftStart (2^31) :=
  checked (by decide +kernel)

section
variable (name : Name) (lent : Bool) (b : ByteArray) (x y : Nat) (hx : x ≤ WordSize.bits32.maxTaggedPayload)
  (hy : y ≤ WordSize.bits32.maxTaggedPayload)

private theorem tagged_roots :
    Spec.Roots.arguments {} (call name lent) `zero (powInput b x y hx hy).args = {} := by
  have valid : 0 < (call name lent).program.decls.size := Nat.zero_lt_succ 1
  have decl : (call name lent).program.findDecl? `zero = some (call name lent).program.decls[0] := rfl
  unfold Spec.Roots.arguments
  rw [decl]
  change ((#[(⟨⟨.num `x 0⟩, `x, tobject, lent⟩ : Spec.Param), ⟨⟨.num `x 1⟩, `x, tobject, lent⟩].zip
    (#[tag x hx, tag y hy] : Array V)).foldl
      (fun r p => Spec.Roots.add r p.2 p.1.borrow) {}) = {}
  rw [← Array.foldl_toList, Array.toList_zip]
  cases lent <;> rfl

private theorem tagged_args :
    Spec.EntryArgs (call name lent) `zero (powInput b x y hx hy).args (powInput b x y hx hy).base := by
  constructor
  · refine ⟨_, rfl, ?_⟩
    refine .cons (t := .tobject) ?_ ?_ (.cons (t := .tobject) ?_ ?_ .nil) <;> rfl
  · intro l h
    change l ∈ (Spec.Roots.arguments {} (call name lent) `zero (powInput b x y hx hy).args).borrowed at h
    rw [tagged_roots] at h
    cases h

private theorem pow_dead {l : Nat} {c : Spec.HeapCell .bits32}
    (at_ : (powInput b x y hx hy).rt.heap[l]? = some c) (live : c.live) : False := by
  cases l with
  | zero =>
    change some (dead _) = some c at at_
    cases at_; cases live
  | succ l =>
    rw [Array.getElem?_eq_none (show (powInput b x y hx hy).rt.heap.size ≤ l+1 from Nat.succ_le_succ (Nat.zero_le _))] at at_
    cases at_

private theorem tagged_owned :
    Spec.Owned (call name lent) (Spec.start (call name lent) `zero
      (powInput b x y hx hy).args (powInput b x y hx hy).rt) [] Spec.noSlots
      (powInput b x y hx hy).base := by
  refine ⟨rfl, ?_⟩
  change Spec.Ownership (call name lent) (powInput b x y hx hy).rt (Spec.Roots.arguments {} (call name lent) `zero (powInput b x y hx hy).args) _
  rw [tagged_roots]
  refine ⟨?_, ?_, ?_, fun _ _ f l => (pow_dead b x y hx hy f l).elim, ?_,
    ⟨fun _ => 0, fun _ _ _ _ _ f l => (pow_dead b x y hx hy f l).elim⟩⟩
  · intro l h; cases h
  · intro l h; cases h
  · intro g h; cases h
  · intro l j h; cases h

end

private def lentRoots : Spec.Roots := {owned := [1, 2], borrowed := [2, 1]}

private theorem wide_roots (name : Name) (b : ByteArray) (x : Nat) :
    Spec.Roots.arguments {owned := [1, 2]} (call name true) `zero (wideInput b x).args = lentRoots := by
  have valid : 0 < (call name true).program.decls.size := Nat.zero_lt_succ 1
  have decl : (call name true).program.findDecl? `zero =
      some (call name true).program.decls[0] := rfl
  unfold Spec.Roots.arguments
  rw [decl]
  change ((#[(⟨⟨.num `x 0⟩, `x, tobject, true⟩ : Spec.Param), ⟨⟨.num `x 1⟩, `x, tobject, true⟩].zip
    (#[.object (.heap 1), .object (.heap 2)] : Array V)).foldl
      (fun r p => Spec.Roots.add r p.2 p.1.borrow) {owned := [1, 2]}) = lentRoots
  rw [← Array.foldl_toList, Array.toList_zip]
  rfl

private theorem wide_args (name : Name) (b : ByteArray) (x : Nat) :
    Spec.EntryArgs (call name true) `zero (wideInput b x).args [1, 2] := by
  constructor
  · refine ⟨_, rfl, ?_⟩
    refine .cons (t := .tobject) ?_ ?_ (.cons (t := .tobject) ?_ ?_ .nil) <;> rfl
  · intro l h
    rw [wide_roots] at h
    simpa [lentRoots, or_comm] using h

private theorem wide_live {b : ByteArray} {x l : Nat} {c : Spec.HeapCell .bits32}
    (at_ : (wideInput b x).rt.heap[l]? = some c) (live : c.live) :
    (l = 1 ∧ c = {object := .natural x}) ∨
    (l = 2 ∧ c = {object := .natural (2^64+1)}) := by
  rcases l with _|_|_|l
  · change some (dead _) = some c at at_
    cases at_; cases live
  · exact .inl ⟨rfl, (Option.some.inj at_).symm⟩
  · exact .inr ⟨rfl, (Option.some.inj at_).symm⟩
  · rw [Array.getElem?_eq_none (show (wideInput b x).rt.heap.size ≤ _ by
      change 3 ≤ _; omega)] at at_
    cases at_

private theorem wide_owned (name : Name) (b : ByteArray) (x : Nat)
    (hx : x > WordSize.bits32.maxTaggedPayload) :
    Spec.Owned (call name true)
      (Spec.start (call name true) `zero (wideInput b x).args (wideInput b x).rt) [] Spec.noSlots [1, 2] := by
  refine ⟨rfl, ?_⟩
  change Spec.Ownership (call name true) (wideInput b x).rt
    (Spec.Roots.arguments {owned := [1, 2]} (call name true) `zero (wideInput b x).args) _
  rw [wide_roots]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨fun _ => 0, ?_⟩⟩
  · intro l h
    have mem : l = 1 ∨ l = 2 := by simp [lentRoots] at h; grind
    rcases mem with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  · intro l h
    simp [lentRoots] at h
    rcases h with rfl | rfl <;> exact ⟨_, rfl, .inl (by decide)⟩
  · intro g h; cases h
  · intro l c at_ live
    rcases wide_live at_ live with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, .inr (.inr ⟨rfl, rfl, Nat.zero_lt_succ 0, (by decide : 1 ≤ Spec.maxExactRC), rfl⟩)⟩
    · exact ⟨show 2^64+1 > WordSize.bits32.maxTaggedPayload by decide,
        .inr (.inr ⟨rfl, rfl, Nat.zero_lt_succ 0, (by decide : 1 ≤ Spec.maxExactRC), rfl⟩)⟩
  · intro l j h; cases h
  · intro l c j v k at_ live field
    rcases wide_live at_ live with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Spec.HeapObject.fields] at field

private theorem bytes_size (n : Nat) : (bytes n).size = n := by simp [ByteArray.size, bytes]

private theorem tagged_bytes (n x y : Nat) (hx : x ≤ WordSize.bits32.maxTaggedPayload)
    (hy : y ≤ WordSize.bits32.maxTaggedPayload) :
    heapBytes (powInput (bytes n) x y hx hy).rt.heap = 32 + 2 * n + 16 := by
  change 0 + (32 + 2 * (bytes n).size + 16) = _
  rw [Nat.zero_add, bytes_size]

private theorem wide_bytes (n x : Nat) : heapBytes (wideInput (bytes n) x).rt.heap =
    32 + 2 * n + 16 + (32 + Nat.log2 x / 8 + 16) + 56 := by
  change 0 + (32 + 2 * (bytes n).size + 16) + (32 + Nat.log2 x / 8 + 16) + 56 = _
  rw [Nat.zero_add, bytes_size]

theorem pow_charge : heapBytes powStart.rt.heap = floorBytes - 52 := by
  rw [powStart, tagged_bytes]; rfl

theorem div_charge : heapBytes divStart.rt.heap = floorBytes - 8 := by
  rw [divStart, wide_bytes]; rfl

theorem mod_charge : heapBytes modStart.rt.heap = floorBytes - 8 := by
  rw [modStart, wide_bytes]; rfl

theorem div_wide_charge : heapBytes divWide.rt.heap = floorBytes - 56 := by
  rw [divWide, wide_bytes]; rfl

theorem mod_wide_charge : heapBytes modWide.rt.heap = floorBytes := by
  rw [modWide, wide_bytes]; rfl

theorem pow_wide_charge : heapBytes powWide.rt.heap = floorBytes - 56 := by
  rw [powWide, tagged_bytes]; rfl

theorem int_charge : heapBytes intStart.rt.heap = floorBytes := by
  rw [intStart, tagged_bytes]; rfl

theorem shift_charge : heapBytes shiftStart.rt.heap = floorBytes - 52 := by
  rw [shiftStart, tagged_bytes]; rfl

/-- Every accepted compilation has a legal source input for this example.
Representability concerns some memory. The near-limit instance is separate. -/
def Legal (m : Spec.Module) (input : SourceInput) : Prop :=
  ∀ {backend : Fir.Compiler.TargetBackend .bits32} (T : TargetModel backend) {entries : Array Name}
    (art : Fir.Compiler.CompiledArtifact backend m.program entries `zero),
    Accepted m `zero → ∀ src, LegalInput m `zero (T.slots art.artifact) src
      (T.HeapRel art.artifact) T.AbiMatches art.abi input

private theorem legal_of {m : Spec.Module} {input : SourceInput}
    (args : Spec.EntryArgs m `zero input.args input.base)
    (owned : Spec.Owned m (Spec.start m `zero input.args input.rt) [] Spec.noSlots input.base)
    (trace : input.rt.trace = #[]) (globals : input.rt.globals = [])
    (bound : heapBytes input.rt.heap ≤ floorBytes)
    (known : ∀ tbl (l : Spec.Location) (c : Spec.HeapCell .bits32), input.rt.heap[l]? = some c → c.live → Known tbl c.object) :
    Legal m input := by
  intro backend T entries art acc src
  have wf : Spec.checkModule .bits32 m := acc.start.1
  exact {
    abi := T.abi art wf, trace, args, owned
    caches := by intro g h; rw [globals] at h; cases h
    entrySlot := .inl (by rw [globals]; rfl)
    representable := T.represents owned.heap bound (known _) }

private theorem tagged_legal {name : Name} {lent : Bool} {n x y : Nat} {hx : x ≤ WordSize.bits32.maxTaggedPayload}
    {hy : y ≤ WordSize.bits32.maxTaggedPayload}
    (size : heapBytes (powInput (bytes n) x y hx hy).rt.heap ≤ floorBytes) :
    Legal (call name lent) (powInput (bytes n) x y hx hy) := by
  refine legal_of (tagged_args name lent _ _ _ _ _) (tagged_owned name lent _ _ _ _ _) rfl rfl size ?_
  exact fun _ _ _ a l => (pow_dead _ _ _ _ _ a l).elim

private theorem wide_legal {name : Name} {n x : Nat} (hx : x > WordSize.bits32.maxTaggedPayload)
    (size : heapBytes (wideInput (bytes n) x).rt.heap ≤ floorBytes) :
    Legal (call name true) (wideInput (bytes n) x) := by
  refine legal_of (wide_args name _ x) (wide_owned name _ x hx) rfl rfl size ?_
  intro tbl l c a live
  rcases wide_live a live with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact True.intro

theorem int_legal : Legal intMul intStart := tagged_legal (by rw [tagged_bytes]; decide)
theorem shift_legal : Legal shift shiftStart := tagged_legal (by rw [tagged_bytes]; decide)
theorem pow_legal : Legal pow powStart := tagged_legal (by rw [tagged_bytes]; decide)
theorem div_legal : Legal div divStart := wide_legal (by decide) (by rw [wide_bytes]; decide)
theorem mod_legal : Legal mod modStart := wide_legal (by decide) (by rw [wide_bytes]; decide)

theorem div_wide_legal : Legal div divWide := wide_legal (by decide) (by rw [wide_bytes]; decide)
theorem mod_wide_legal : Legal mod modWide := wide_legal (by decide) (by rw [wide_bytes]; decide)
theorem pow_wide_legal : Legal pow powWide := tagged_legal (by rw [tagged_bytes]; decide)

/-- Compile exactly the modules exercised above, and one multiplication control. -/
def emit (dir : System.FilePath) (name : Name) (m : Spec.Module) : IO Unit := do
  let .ok () := Spec.checkTier1Ownership .bits32 m `zero
    | throw (IO.userError s!"{name} rejected by Tier 1")
  unless supportedProgram m.program && residentExtern m.program.decls[1]! do
    throw (IO.userError s!"{name} outside the resident fragment")
  let .ok a := compileBinaryArtifact m.program #[`zero]
    | throw (IO.userError s!"{name} did not compile")
  unless a.linked.imports.isEmpty && (validateModule a.linked).isOk do
    throw (IO.userError s!"{name} did not validate as a closed artifact")
  IO.FS.writeBinFile (dir / (name.toString ++ ".wasm")) a.bytes

def sample (m : Spec.Module) (input : SourceInput) : IO String := do
  let name := m.program.decls[1]!.name
  let some #[x, y] := input.args.mapM (Spec.indexOf input.rt.heap)
    | throw (IO.userError s!"{name} expected two natural numbers")
  let some out := result (run m input 7)
    | throw (IO.userError s!"{name} did not return a natural number")
  -- Interpret the immediate payloads of this signed control as 31-bit integers.
  let decode := fun (n : Nat) =>
    if name == ``Int.mul && n ≥ 2^30 then (n : Int) - 2^31 else (n : Int)
  return s!"{name}\t{decode x}\t{decode y}\t{decode out}\t{heapBytes input.rt.heap}\n"

end NatHeadroom

def main : IO Unit := do
  let dir : System.FilePath := ".deps/nat-headroom"
  IO.FS.createDirAll dir
  for m in [NatHeadroom.div, NatHeadroom.mod, NatHeadroom.pow, NatHeadroom.call ``Nat.mul true,
      NatHeadroom.intMul, NatHeadroom.shift] do
    NatHeadroom.emit dir m.program.decls[1]!.name m
  let extra ← NatHeadroom.sample NatHeadroom.intMul NatHeadroom.intStart
  let extra := extra ++ (← NatHeadroom.sample NatHeadroom.shift NatHeadroom.shiftStart)
  IO.FS.writeFile (dir / "extra.tsv") extra
  IO.print extra
  for (file, inputs) in [("samples.tsv", [NatHeadroom.divStart, NatHeadroom.modStart, NatHeadroom.powStart]),
      ("wide.tsv", [NatHeadroom.divWide, NatHeadroom.modWide, NatHeadroom.powWide])] do
    let mut rows := ""
    for m in [NatHeadroom.div, NatHeadroom.mod, NatHeadroom.pow], input in inputs do
      rows := rows ++ (← NatHeadroom.sample m input)
    IO.FS.writeFile (dir / file) rows
    IO.print rows
