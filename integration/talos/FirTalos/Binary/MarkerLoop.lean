module

public import FirTalos.ResidentMark
import all Interpreter.Wasm.Wp.Loop

/-!
# The marker as a loop

The linker turns the call of the marker to itself at the end of a closure into a branch to the start of its body. The
function then runs as a loop: the last capture of a closure is marked by the next round, on the same frame.
`loop_runs` shows that this code does what `Marks` records, as `mark_runs` does for the generated code.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.MarkerLoop
/-! ## A round of a loop -/

section
open Wasm
open private exec_loop_cons_unfold from Interpreter.Wasm.Wp.Loop
/-- One round of a loop. A branch to its start is the loop again. -/
theorem wp_loop_round {α : Type} {m : Module} {env : HostEnv α} {st : Store α} {s : Locals} {ps rs : Nat}
    {body rest : Program} {Q : Assertion α}
    (round : wp m body
      (fun c => match c with
        | .Fallthrough st' s' => wp m rest Q st' { s' with values := s'.values.take rs ++ s.values.drop ps } env
        | .Break 0 st' s' => wp m (.loop ps rs body :: rest) Q st' { s' with values := s'.values.take ps ++ s.values.drop ps } env
        | .Break (k+1) st' s' => Q (.Break k st' s')
        | other => Q other) st s env) :
    wp m (.loop ps rs body :: rest) Q st s env := by
  refine wp_of_body_dispatch round ?_ ?_ ?_ ?_ ?_
  · intro f cont hcont hbody
    cases cont <;> first
      | exact (hcont : False).elim
      | rw [exec_loop_cons_unfold, hbody]
  · intro cont hcont hQ
    cases cont <;> first
      | exact (hcont : False).elim
      | exact hQ
  · intro N st' s' hQ hstable
    refine wp_of_eventually_eq (N := N + 1) ?_ hQ
    intro fuel hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [exec_loop_cons_unfold, hstable f (by omega)]
  · intro N st' s' hQ hstable
    have again : wp m (.loop ps rs body :: rest) Q st' { s' with values := s'.values.take ps ++ s.values.drop ps } env := hQ
    unfold wp at again ⊢
    obtain ⟨M, hM⟩ := again
    refine ⟨max (N + 1) (M + 1), fun fuel hfuel => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [exec_loop_cons_unfold, hstable f (by omega)]
    simp only
    generalize ({ s' with values := s'.values.take ps ++ s.values.drop ps } : Locals) = trimmed at hM ⊢
    by_cases hOf : execOne f m st' trimmed (.loop ps rs body) env = .OutOfFuel
    · rw [hOf]
      have hf_eq : exec f m st' trimmed (.loop ps rs body :: rest) env = .OutOfFuel := by
        simp only [exec, hOf]
      have hres := hM f (by omega)
      rw [hf_eq] at hres
      exact hres
    · have h_mono : execOne (f+1) m st' trimmed (.loop ps rs body) env = execOne f m st' trimmed (.loop ps rs body) env :=
        execOne_fuel_mono (Nat.le_succ _) hOf
      have h_unfold : exec (f+1) m st' trimmed (.loop ps rs body :: rest) env =
            (match execOne (f+1) m st' trimmed (.loop ps rs body) env with
             | .Fallthrough r s => exec (f+1) m r s rest env
             | other => other) := by
        simp only [exec]; rfl
      have h_eq : exec (f+1) m st' trimmed (.loop ps rs body :: rest) env =
            (match execOne f m st' trimmed (.loop ps rs body) env with
             | .Fallthrough r s => exec (f+1) m r s rest env
             | other => other) := by rw [h_unfold, h_mono]
      have key := hM (f+1) (by omega)
      rw [h_eq] at key
      exact key
  · intro N k st' s' hQ hstable
    refine wp_of_eventually_const (N := N + 1) (cont := .Break k st' s') ?_ hQ
    intro fuel hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [exec_loop_cons_unfold, hstable f (by omega)]
end

open Lean (FVarId Name)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.ResidentIncrement (SameTail)
open FirTalos.ResidentMark


variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {st : Wasm.Store host}
  {Q : Wasm.Assertion host} {rest : Wasm.Program}

/-! ## The program -/

/-- What stands in the place of the last call: the new argument, the locals that the analysis resets, and the branch. -/
def restart (inits : Wasm.Program) (d : Nat) : Wasm.Program := .localSet 0 :: (inits ++ [.br d])

/-- The captures of a closure. The last one is left to the next round. -/
def captureTail (self : Nat) (inits : Wasm.Program) (d : Nat) : Nat → List AbiKind → Wasm.Program
  | _, [] => [.ret]
  | i, k :: ks => if k.isObjectField then
      [.localGet 1, .load32 (UInt32.ofNat (headerBytes + captureSlotBytes * i))] ++
        (if ks.any (·.isObjectField) then .call self :: captureTail self inits d (i + 1) ks else restart inits d)
    else captureTail self inits d (i + 1) ks

/-- `shapeProgram` at depth `d` under the loop. -/
def shapeLoop (self : Nat) (inits : Wasm.Program) : Nat → Nat → List (Array AbiKind) → Wasm.Program
  | _, _, [] => [.unreachable]
  | d, i, s :: ds => [.localGet 6, .const (UInt32.ofNat i), .eq,
      .iff 0 0 [.localGet 5, .const (UInt32.ofNat s.size), .eq,
        .iff 0 0 (captureTail self inits (d + 2) 0 s.toList) [.unreachable]] (shapeLoop self inits (d + 1) (i + 1) ds)]

def childrenLoop (self : Nat) (inits : Wasm.Program) (d : Nat) (shapes : List (Array AbiKind)) : Wasm.Program := [
  .localGet 3, .const Fir.Wasm.Concrete.ObjectKind.constructor.code, .eq, .iff 0 0 (slotsProgram self) [
    .localGet 3, .const Fir.Wasm.Concrete.ObjectKind.closure.code, .eq, .iff 0 0 (shapeLoop self inits (d + 2) 0 shapes) [
      .localGet 3, .const Fir.Wasm.Concrete.ObjectKind.opaque.code, .eq, .iff 0 0 [
        .localGet 1, .load32 (UInt32.ofNat (4 * 4)), .const residentArrayMarker, .eq,
        .iff 0 0 (slotsProgram self) [.ret]] [.ret]]]]

def liveLoop (self : Nat) (inits : Wasm.Program) (d : Nat) (shapes : List (Array AbiKind)) : Wasm.Program := [
  .localGet 2, .const persistentFlag, .and, .const persistentFlag, .eq,
  .iff 0 0 [.ret] (updateProgram ++ childrenLoop self inits (d + 1) shapes)]

def heapLoop (self : Nat) (inits : Wasm.Program) (d : Nat) (shapes : List (Array AbiKind)) (dead : Wasm.Program) : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
  .localGet 0, .const 0, .add, .localSet 1,
  .localGet 1, .load32 (UInt32.ofNat (4 * 1)), .localSet 2,
  .localGet 2, .const liveFlag, .and, .const liveFlag, .eq,
  .iff 0 0 (liveLoop self inits (d + 1) shapes) ([.localGet 1, .load32 (UInt32.ofNat (4 * 0)), .localSet 3] ++ dead)]

/-- The body of the loop. -/
def markLoop (self : Nat) (inits : Wasm.Program) (shapes : List (Array AbiKind)) (dead : Wasm.Program) : Wasm.Program := [
  .localGet 0, .const 1, .and, .iff 0 0 [.ret] [
    .localGet 0, .const 0, .eq, .iff 0 0 [.ret] (heapLoop self inits 2 shapes dead)]]

/-! ## Frames -/

/-- A frame at the start of a round: the argument, and locals with what the last round left. The two locals of the code for
a dead object are never written. -/
def junk (w a flags kind count captures shape cursor index : UInt32) : Wasm.Locals :=
  ⟨[.i32 w], [.i32 a, .i32 flags, .i32 kind, .i32 count, .i32 captures, .i32 shape, .i32 0, .i32 0, .i32 cursor, .i32 index], []⟩

def Junk (w : UInt32) (L : Wasm.Locals) : Prop := ∃ a f k c cap sh cur idx, L = junk w a f k c cap sh cur idx

/-- Code that sets some of the locals to zero. -/
inductive Resets : Wasm.Program → Prop
  | nil : Resets []
  | cons (j : Nat) {p : Wasm.Program} : j < 10 → Resets p → Resets (.const 0 :: .localSet (1 + j) :: p)

theorem wp_resets {inits : Wasm.Program} (r : Resets inits) {w : UInt32} {L : Wasm.Locals} {now : Wasm.Store host} (frame : Junk w L)
    (next : ∀ L', Junk w L' → Wasm.wp module rest Q now L' env) : Wasm.wp module (inits ++ rest) Q now L env := by
  induction r generalizing L with
  | nil => exact next L frame
  | cons j lt _ ih =>
    obtain ⟨a, f, k, c, cap, sh, cur, idx, rfl⟩ := frame
    simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons, junk]
    interval_cases j <;> exact ih ⟨_, _, _, _, _, _, _, _, rfl⟩

/-! ## Leaving a round -/

/-- The code may return with `t` marked, or branch out of `d` blocks to the next round. -/
def Exits (Q : Wasm.Assertion host) (d : Nat) (st : Wasm.Store host) (t : MemoryState)
    (B : Wasm.Store host → Wasm.Locals → Prop) : Prop :=
  Done Q st t ∧ ∀ st' L, B st' L → Q (.Break d st' L)

theorem wp_into' {c : UInt32} {vs : List Wasm.Value} {locals : Wasm.Locals} {yes no : Wasm.Program} {now : Wasm.Store host}
    {t : MemoryState} {d : Nat} {B : Wasm.Store host → Wasm.Locals → Prop} (ex : Exits Q d st t B)
    (body : ∀ R : Wasm.Assertion host, Exits R (d + 1) st t B →
      Wasm.wp module (if c ≠ 0 then yes else no) R now { locals with values := vs } env) :
    Wasm.wp module (.iff 0 0 yes no :: rest) Q now { locals with values := .i32 c :: vs } env := by
  apply Wasm.wp_iff_cons rfl
  exact body _ ⟨ex.1, fun st' L b => ex.2 st' L b⟩

/-- The next round starts on the memory `mem`, which represents `s`, with the word `w`. -/
def Last (st : Wasm.Store host) (s : MemoryState) (w : Word32) : Wasm.Store host → Wasm.Locals → Prop :=
  fun st' L => ∃ mem, st' = { st with mem := mem } ∧ Held st s mem ∧ Junk (UInt32.ofNat w.value) L

/-- The round for the last of `n` children. -/
def Tail (st : Wasm.Store host) (n : Nat) (u : Nat → MemoryState) (w : Nat → Word32) : Wasm.Store host → Wasm.Locals → Prop :=
  fun st' L => ∃ k, k + 1 = n ∧ Last st (u k) (w k) st' L

/-- Load a child. -/
theorem wp_child {s : MemoryState} {mem : Wasm.Mem} {w : Word32} {at_ : Nat} {x off : UInt32}
    {locals : Wasm.Locals} {vs : List Wasm.Value} (rel : Held st s mem)
    (read : s.memory.readWord32 at_ = .ok w) (place : x.toNat + off.toNat = at_)
    (next : Wasm.wp module rest Q { st with mem := mem } { locals with values := .i32 (UInt32.ofNat w.value) :: vs } env) :
    Wasm.wp module (.load32 off :: rest) Q { st with mem := mem } { locals with values := .i32 x :: vs } env := by
  have inside := read_inside read
  have size := rel.size_eq
  have most := rel.size_le
  have sum : x + off = UInt32.ofNat at_ := by
    rw [← place, UInt32.ofNat_add, UInt32.ofNat_toNat, UInt32.ofNat_toNat]
  simp only [Wasm.wp_load32_cons]
  rw [ite_eq_right (by unfold wasmPageBytes at size; omega), sum, rel.readWord32_eq_read32 (by omega) read]
  exact next

section
variable {a : Word32} {flags kind count captures shape cursor index : UInt32} {u : Nat → MemoryState}
  {w : Nat → Word32} {self : Nat} {mem : Wasm.Mem} {inits : Wasm.Program}

/-- The captures of a closure. The last one ends the round. -/
theorem wp_captures' (reset : Resets inits) (ks : List AbiKind) {d : Nat} (i n : Nat) (all : i + ks.length = n)
    (object : ∀ k ∈ ks, k.isObjectField = true)
    (reads : ∀ i, i < n → (u i).memory.readWord32 (a.value + (headerBytes + captureSlotBytes * i)) = .ok (w i))
    (visits : ∀ i, i + 1 < n → Visits module env self st (u i) (w i) (u (i + 1)))
    (rel : Held st (u i) mem) (ex : Exits Q d st (u n) (Tail st n u w)) :
    Wasm.wp module (captureTail self inits d i ks) Q { st with mem := mem }
      (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index) env := by
  induction ks generalizing i mem with
  | nil =>
    cases all
    rw [captureTail, Wasm.wp_ret_cons]
    exact ex.1 mem rel
  | cons k ks ih =>
    rw [List.length_cons] at all
    rw [captureTail, ite_eq_left (object k (List.mem_cons_self ..))]
    have read := reads i (by omega)
    have inside := read_inside read
    have most := rel.size_le
    have place : (UInt32.ofNat a.value).toNat + (UInt32.ofNat (headerBytes + captureSlotBytes * i)).toNat =
        a.value + (headerBytes + captureSlotBytes * i) := by
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    let L := frame (UInt32.ofNat a.value) flags kind count captures shape cursor index
    have address (vs : List Wasm.Value) : ({ L with values := vs } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat a.value)) := rfl
    show Wasm.wp module _ Q _ { L with values := [] } env
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, address]
    cases ks with
    | nil =>
      rw [List.any_nil, ite_eq_right (by decide)]
      refine wp_child (locals := L) (vs := []) rel read place ?_
      rw [restart, Wasm.wp_localSet_cons]
      show Wasm.wp module _ Q _ (junk (UInt32.ofNat (w i).value) (UInt32.ofNat a.value) flags kind count captures shape cursor index) env
      refine wp_resets reset ⟨_, _, _, _, _, _, _, _, rfl⟩ fun L' frame => ?_
      rw [Wasm.wp_br_cons]
      exact ex.2 _ _ ⟨i, by simpa using all, mem, rfl, rel, frame⟩
    | cons k' ks' =>
      have more : (k' :: ks').any (·.isObjectField) = true := by
        rw [List.any_cons, object k' (by simp)]; rfl
      rw [ite_eq_left more]
      refine wp_visit (locals := L) (vs := []) rel read place (visits i (by simp at all; omega)) fun mem' rel' => ?_
      exact ih (i + 1) (by omega) (fun k mem => object k (List.mem_cons_of_mem _ mem)) rel'

/-- The chain of shape tests ends in the arm of the closure's shape. -/
theorem wp_shapes' (reset : Resets inits) (ds : List (Array AbiKind)) {kinds : Array AbiKind} {d : Nat} (i : Nat) (le : i ≤ shape.toNat)
    (here : ds[shape.toNat - i]? = some kinds) (size : captures.toNat = kinds.size)
    (object : ∀ k ∈ kinds, k.isObjectField = true)
    (reads : ∀ i, i < kinds.size → (u i).memory.readWord32
      (a.value + (headerBytes + captureSlotBytes * i)) = .ok (w i))
    (visits : ∀ i, i + 1 < kinds.size → Visits module env self st (u i) (w i) (u (i + 1)))
    (rel : Held st (u 0) mem) (ex : Exits Q d st (u kinds.size) (Tail st kinds.size u w)) :
    Wasm.wp module (shapeLoop self inits d i ds) Q { st with mem := mem }
      (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index) env := by
  induction ds generalizing i d Q with
  | nil => simp at here
  | cons s ds ih =>
    have shapeLt := shape.toNat_lt
    have small : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    simp only [shapeLoop, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      show (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index).get 6 =
        some (.i32 shape) from rfl]
    refine wp_into' ex fun R ex => ?_
    by_cases same : shape = UInt32.ofNat i
    · have zero : shape.toNat - i = 0 := by rw [same, small]; omega
      rw [zero, List.getElem?_cons_zero] at here
      obtain rfl := Option.some.inj here
      have sizeEq : captures = UInt32.ofNat s.size := by rw [← size, UInt32.ofNat_toNat]
      rw [ite_eq_left (c := shape = _) same, ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
        show ({ frame (UInt32.ofNat a.value) flags kind count captures shape cursor index with values :=
          (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index).values } : Wasm.Locals).get 5 =
          some (.i32 captures) from rfl]
      refine wp_into' ex fun R ex => ?_
      rw [ite_eq_left (c := captures = _) sizeEq, ite_eq_left (by decide)]
      exact wp_captures' reset s.toList 0 s.size (by simp) (fun k mem => object k (Array.mem_toList_iff.mp mem))
        reads visits rel ex
    · have ne : shape.toNat ≠ i := fun e => same (by rw [← e, UInt32.ofNat_toNat])
      rw [ite_eq_right (c := shape = _) same, ite_eq_right (by decide)]
      refine ih (i + 1) (by omega) ?_ ex
      rw [show shape.toNat - i = (shape.toNat - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at here
      exact here

/-- Which code runs for the children of each kind of object. -/
theorem wp_children' (reset : Resets inits) {tables : ClosureTables} {hdr : Header} {n d : Nat} {at_ : Nat → Nat}
    (slots : ChildSlots tables hdr n at_)
    (reads : ∀ i, i < n → (u i).memory.readWord32 (a.value + at_ i) = .ok (w i))
    (visits : ∀ i, i < n → Visits module env self st (u i) (w i) (u (i + 1)))
    (bound : (UInt32.ofNat a.value).toNat + headerBytes ≤ mem.pages * wasmPageBytes)
    (marker : mem.read32 (UInt32.ofNat a.value + UInt32.ofNat (4 * 4)) = hdr.aux0)
    (rel : Held st (u 0) mem) (ex : Exits Q d st (u n) (Tail st n u w)) :
    Wasm.wp module (childrenLoop self inits d tables.descriptors.toList) Q { st with mem := mem }
      (frame (UInt32.ofNat a.value) flags hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 cursor index) env := by
  have code (k k' : Fir.Wasm.Concrete.ObjectKind) (ne : k ≠ k') : k.code ≠ k'.code := by
    cases k <;> cases k' <;> first | exact absurd rfl ne | decide
  let L := frame (UInt32.ofNat a.value) flags hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 cursor index
  have test (k : Fir.Wasm.Concrete.ObjectKind) {yes no : Wasm.Program} {R : Wasm.Assertion host} {e : Nat}
      (ex : Exits R e st (u n) (Tail st n u w))
      (same : hdr.kind = k → ∀ R, Exits R (e + 1) st (u n) (Tail st n u w) → Wasm.wp module yes R { st with mem := mem } L env)
      (other : hdr.kind ≠ k → ∀ R, Exits R (e + 1) st (u n) (Tail st n u w) → Wasm.wp module no R { st with mem := mem } L env) :
      Wasm.wp module [.localGet 3, .const k.code, .eq, .iff 0 0 yes no] R { st with mem := mem } L env := by
    simp only [Wasm.wp_localGet_cons, show L.get 3 = some (.i32 hdr.kind.code) from rfl, Wasm.wp_const_cons,
      Wasm.wp_eq_cons]
    refine wp_into' ex fun R ex => ?_
    rcases Classical.em (hdr.kind = k) with is | isNot
    · rw [ite_eq_left (c := hdr.kind.code = _) (by rw [is]), ite_eq_left (by decide)]
      exact same is R ex
    · rw [ite_eq_right (c := hdr.kind.code = _) (code _ _ isNot), ite_eq_right (by decide)]
      exact other isNot R ex
  have clash {k k' : Fir.Wasm.Concrete.ObjectKind} {P : Prop} (is : hdr.kind = k) (is' : hdr.kind = k')
      (ne : k.code ≠ k'.code) : P := absurd (by rw [← is, ← is']) ne
  have bodyRuns : ∀ R, Done R st (u n) → (hdr.kind = .constructor ∨ (hdr.kind = .opaque ∧ hdr.aux0 =
      residentArrayMarker)) → Wasm.wp module (slotsProgram self) R { st with mem := mem } L env := by
    intro R done kind
    cases slots with
    | words _ => exact wp_slots reads visits rel done
    | captures _ is => rcases kind with kind | ⟨kind, _⟩ <;> exact clash is kind (by decide)
    | leaf _ no _ no' => rcases kind with kind | ⟨kind, _⟩; exacts [absurd kind no, absurd kind no']
  unfold childrenLoop
  refine test .constructor ex (fun is R ex => bodyRuns R ex.1 (.inl is)) fun noCtor R ex =>
    test .closure ex (fun is R ex => ?_) fun noClosure R ex =>
      test .opaque ex (fun is R ex => ?_) fun noOpaque R ex => ?_
  · cases slots with
    | words kind => rcases kind with kind | ⟨kind, _⟩ <;> exact clash is kind (by decide)
    | captures kinds _ look size object =>
      refine wp_shapes' reset _ 0 (Nat.zero_le _) ?_ size object reads (fun i lt => visits i (by omega)) rel ex
      rw [Nat.sub_zero, Array.getElem?_toList]
      exact look
    | leaf _ _ no => exact absurd is no
  · have mark : hdr.aux0 = residentArrayMarker := by
      cases slots with
      | words kind => rcases kind with kind | ⟨_, mark⟩; exacts [absurd kind noCtor, mark]
      | captures _ kind => exact absurd kind noClosure
      | leaf _ _ _ no => exact absurd is no
    have small : (UInt32.ofNat (4 * 4)).toNat = 16 := rfl
    simp only [Wasm.wp_localGet_cons, show L.get 1 = some (.i32 (UInt32.ofNat a.value)) from rfl,
      Wasm.wp_load32_cons, small]
    rw [ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega), marker, mark]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_into ex.1 fun R done => ?_
    rw [ite_eq_left (by decide)]
    exact bodyRuns R done (.inr ⟨is, mark⟩)
  · rw [Wasm.wp_ret_cons]
    cases slots with
    | words kind => rcases kind with kind | ⟨kind, _⟩; exacts [absurd kind noCtor, absurd kind noOpaque]
    | captures _ kind => exact absurd kind noClosure
    | leaf => exact ex.1 mem rel

end

/-! ## Running it -/

/-- **Every recorded marking is what the loop does.** The function has the body of the loop and nothing that matters behind it. -/
theorem loop_runs {tf : Wasm.Function} {self : Nat} {tables : ClosureTables} {inits dead extra after : Wasm.Program}
    {s t : MemoryState} {a : Word32} (reset : Resets inits)
    (notImport : module.imports[self]? = none) (found : module.funcs[self - module.imports.length]? = some tf)
    (params : tf.params.length = 1) (results : tf.results.length = 0)
    (locals_ : tf.locals.map Wasm.ValueType.zero = List.replicate 10 (.i32 0))
    (body : tf.body = .loop 0 0 (markLoop self inits tables.descriptors.toList dead ++ extra) :: after)
    (marks : Marks tables s a t) : Visits module env self st s a t := by
  let prog : Wasm.Program := .loop 0 0 (markLoop self inits tables.descriptors.toList dead ++ extra) :: after
  -- a run of the loop from any frame
  let Runs (s : MemoryState) (a : Word32) (t : MemoryState) : Prop :=
    ∀ mem L (Q : Wasm.Assertion host), Held st s mem → Junk (UInt32.ofNat a.value) L → Done Q st t →
      Wasm.wp module prog Q { st with mem := mem } L env
  -- a call of the function is a run from a fresh frame
  have call (s : MemoryState) (a : Word32) (t : MemoryState) (runs : Runs s a t) : Visits module env self st s a t := by
    intro mem tail rel
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
    have finish : Done (FirTalos.Correctness.FunctionBodyPost tf (.i32 (UInt32.ofNat a.value) :: tail)
        (fun final values => values = tail ∧ ∃ mem', final = { st with mem := mem' } ∧ Held st t mem'))
        st t := by
      intro mem' rel'
      simp only [FirTalos.Correctness.FunctionBodyPost, results, Wasm.Function.numParams, params, List.take_zero,
        List.nil_append, List.drop_succ_cons, List.drop_zero]
      exact ⟨trivial, mem', rfl, rel'⟩
    rw [body]
    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
    exact runs mem _ _ rel ⟨0, 0, 0, 0, 0, 0, 0, 0, rfl⟩ finish
  -- one round, and the rounds that it leaves to the loop
  have round (s : MemoryState) (a : Word32) (t : MemoryState) (B : Wasm.Store host → Wasm.Locals → Prop)
      (again : ∀ st' L', B st' L' → L'.values = [] ∧ ∀ Q : Wasm.Assertion host, Done Q st t → Wasm.wp module prog Q st' L' env)
      (once : ∀ mem L (R : Wasm.Assertion host), Held st s mem → Junk (UInt32.ofNat a.value) L → Exits R 0 st t B →
        Wasm.wp module (markLoop self inits tables.descriptors.toList dead ++ extra) R { st with mem := mem } L env) :
      Runs s a t := by
    intro mem L Q rel frame done
    have bare : L.values = [] := by obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := frame; rfl
    refine wp_loop_round (once mem L _ rel frame ⟨fun mem' rel' => done mem' rel', fun st' L' b => ?_⟩)
    obtain ⟨empty, runs⟩ := again st' L' b
    have same : ({ L' with values := List.take 0 L'.values ++ List.drop 0 L.values } : Wasm.Locals) = L' := by
      cases L'
      simp only [bare, List.take_zero, List.drop_zero, List.nil_append] at empty ⊢
      rw [empty]
    show Wasm.wp module prog Q st' _ env
    rw [same]
    exact runs Q done
  -- enter the body, and treat the odd and the zero words
  have enter (s : MemoryState) (a : Word32) (t : MemoryState) (B : Wasm.Store host → Wasm.Locals → Prop)
      (small : a.value % 2 = 1 ∨ a.value = 0 → s = t)
      (large : a.value % 2 ≠ 1 → a.value ≠ 0 → ∀ mem L (R : Wasm.Assertion host), Held st s mem →
        Junk (UInt32.ofNat a.value) L → Exits R 2 st t B →
        Wasm.wp module (heapLoop self inits 2 tables.descriptors.toList dead) R { st with mem := mem } L env) :
      ∀ mem L (R : Wasm.Assertion host), Held st s mem → Junk (UInt32.ofNat a.value) L → Exits R 0 st t B →
        Wasm.wp module (markLoop self inits tables.descriptors.toList dead ++ extra) R { st with mem := mem } L env := by
    intro mem L R rel frame ex
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have get (vs : List Wasm.Value) : ({ L with values := vs } : Wasm.Locals).get 0 = some (.i32 (UInt32.ofNat a.value)) := by
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := frame; rfl
    have bare : L = { L with values := [] } := by
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := frame; rfl
    rw [bare]
    simp only [markLoop, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
    have odd : ((1 : UInt32) &&& UInt32.ofNat a.value) = if a.value % 2 = 1 then 1 else 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, word, Nat.and_comm]
      have : a.value &&& (1 : UInt32).toNat = a.value % 2 := Nat.and_two_pow_sub_one_eq_mod a.value 1
      rw [this]
      split <;> simp <;> omega
    rw [odd]
    refine wp_into' (locals := L) ex fun R ex => ?_
    by_cases isOdd : a.value % 2 = 1
    · rw [ite_eq_left (c := a.value % 2 = 1) isOdd, ite_eq_left (by decide), Wasm.wp_ret_cons]
      exact ex.1 mem (small (.inl isOdd) ▸ rel)
    rw [ite_eq_right (c := a.value % 2 = 1) isOdd, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    refine wp_into' (locals := L) ex fun R ex => ?_
    by_cases zero : a.value = 0
    · rw [ite_eq_left (c := _ = _) (by rw [zero]; rfl), ite_eq_left (by decide), Wasm.wp_ret_cons]
      exact ex.1 mem (small (.inr zero) ▸ rel)
    rw [ite_eq_right (c := _ = _) (fun e => zero (by rw [← word, e]; rfl)), ite_eq_right (by decide), ← bare]
    exact large isOdd zero mem L R rel frame ex
  -- a heap object: read its flags
  have object (s : MemoryState) (a : Word32) (t : MemoryState) (B : Wasm.Store host → Wasm.Locals → Prop) (hdr : Header)
      (read : s.readLiveHeader a = .ok hdr) (base : heapBase ≤ a.value) (exact_ : hdr.ExactWords s.memory a)
      (next : ∀ mem (k c cap sh cur idx : UInt32) (R : Wasm.Assertion host), Held st s mem →
        HeaderAt mem (UInt32.ofNat a.value) hdr → Exits R 3 st t B →
        Wasm.wp module (liveLoop self inits 3 tables.descriptors.toList) R { st with mem := mem }
          (frame (UInt32.ofNat a.value) hdr.flags k c cap sh cur idx) env) :
      ∀ mem L (R : Wasm.Assertion host), Held st s mem → Junk (UInt32.ofNat a.value) L → Exits R 0 st t B →
        Wasm.wp module (markLoop self inits tables.descriptors.toList dead ++ extra) R { st with mem := mem } L env := by
    obtain ⟨heap, _, live, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
    have shape := classify_shape a
    rw [heap] at shape
    obtain ⟨nonzero, even, aligned⟩ := shape
    refine enter s a t B (fun no => absurd no (by omega)) fun _ _ mem L Q rel frame ex => ?_
    obtain ⟨a1, f, k, c, cap, sh, cur, idx, rfl⟩ := frame
    have at_ := headerAt rel.toResidentMemoryRel exact_ (by omega)
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have above : ¬ UInt32.ofNat a.value < UInt32.ofNat heapBase := by
      rw [UInt32.lt_iff_toNat_lt, word, show (UInt32.ofNat heapBase).toNat = heapBase from
        UInt32.toNat_ofNat_of_lt' (by decide)]
      exact Nat.not_lt.mpr base
    have low : UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) &&& UInt32.ofNat a.value = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.and_comm, UInt32.toNat_and, word]
      exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans aligned
    have flagsLive : liveFlag &&& hdr.flags = liveFlag := by
      unfold Header.flags; rw [live]; cases hdr.persistent <;> decide
    let L : Wasm.Locals := junk (UInt32.ofNat a.value) a1 f k c cap sh cur idx
    have get (vs : List Wasm.Value) : ({ L with values := vs } : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
    unfold heapLoop
    show Wasm.wp module _ Q _ { L with values := [] } env
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    rw [ite_eq_right (c := _ < _) above]
    refine wp_when (locals := L) ?_
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
    rw [low]
    refine wp_when (locals := L) ?_
    rw [Wasm.wp_localGet_cons, get]
    simp only []
    rw [Wasm.wp_const_cons, Wasm.wp_add_cons]
    simp only [UInt32.zero_add]
    rw [Wasm.wp_localSet_cons]
    show Wasm.wp module _ Q _ { frame (UInt32.ofNat a.value) f k c cap sh cur idx with values := [] } env
    refine wp_field (i := 1) at_ rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ Q _ (frame (UInt32.ofNat a.value) hdr.flags k c cap sh cur idx) env
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) hdr.flags k c cap sh cur idx).get 2 =
      some (.i32 hdr.flags) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, flagsLive, Wasm.wp_eq_cons, ite_true]
    refine wp_into' ex fun R ex => ?_
    rw [ite_eq_left (by decide)]
    exact next mem k c cap sh cur idx R rel at_ ex
  suffices runs : Runs s a t from call s a t runs
  induction marks with
  | @skip s a word =>
    refine round s a s (fun _ _ => False) (fun _ _ b => b.elim) (enter s a s _ (fun _ => rfl) fun even nonzero => ?_)
    have shape := classify_shape a
    rcases word with word | word <;> rw [word] at shape
    · exact absurd shape even
    · exact absurd shape nonzero
  | @done s a hdr read base exact_ per =>
    refine round s a s (fun _ _ => False) (fun _ _ b => b.elim)
      (object s a s _ hdr read base exact_ fun mem k c cap sh cur idx Q rel at_ ex => ?_)
    have live := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.1
    have flagsPer : persistentFlag &&& hdr.flags = persistentFlag := by
      unfold Header.flags; rw [live, per]; decide
    unfold liveLoop
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) hdr.flags k c cap sh cur idx).get 2 =
      some (.i32 hdr.flags) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, flagsPer, Wasm.wp_eq_cons, ite_true]
    refine wp_into ex.1 fun R done => ?_
    rw [ite_eq_left (by decide), Wasm.wp_ret_cons]
    exact done mem rel
  | @mark s a hdr n at_ u w read base exact_ counted written slots reads _ runs =>
    refine round s a (u n) (Tail st n u w) ?_
      (object s a (u n) _ hdr read base exact_ fun mem k c cap sh cur idx Q rel header ex => ?_)
    · rintro st' L' ⟨k, rfl, mem, rfl, rel, frame⟩
      refine ⟨by obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := frame; rfl, fun Q done => ?_⟩
      exact runs k (Nat.lt_succ_self k) mem L' Q rel frame done
    have visits : ∀ i, i < n → Visits module env self st (u i) (w i) (u (i + 1)) := fun i lt => call _ _ _ (runs i lt)
    obtain ⟨_, _, live, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
    have flags : hdr.flags = liveFlag := by unfold Header.flags; rw [live, counted]; decide
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have bound := header.bound
    have fits : (UInt32.ofNat a.value).toNat + headerBytes ≤ UInt32.size := by
      rw [word]; exact Nat.le_trans (by omega) rel.size_le
    have rel' := writeMarked rel.toResidentMemoryRel exact_ live (by omega) written
    have inside (k : Nat) (small : k < 8) : (UInt32.ofNat a.value + UInt32.ofNat (4 * k)).toNat + 4 ≤ mem.pages * wasmPageBytes := by
      unfold headerBytes at fits bound
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (n := 4 * k) (by unfold UInt32.size; omega),
        Nat.mod_eq_of_lt (by unfold UInt32.size at fits; omega)]
      omega
    have rel' : Held st _ _ := ⟨rel', rel.tail.trans ((SameTail.write32 (inside 1 (by decide))).trans
      (SameTail.write32 (by rw [ResidentMemoryRel.write32_pages]; exact inside 2 (by decide))))⟩
    have marker := kept (x := liveFlag + persistentFlag) (y := 0) header fits (k := 4) (by decide) rfl
    rw [flags]
    unfold liveLoop
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) liveFlag k c cap sh cur idx).get 2 =
      some (.i32 liveFlag) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
    rw [ite_eq_right (c := persistentFlag &&& liveFlag = persistentFlag) (by decide)]
    refine wp_into' ex fun R ex => ?_
    rw [ite_eq_right (by decide)]
    unfold updateProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show (frame (UInt32.ofNat a.value) liveFlag k c cap sh cur idx).get 2 = some (.i32 liveFlag) from rfl,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_unless (by decide) (wp_field (i := 0) header rfl rfl ?_)
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code c cap sh cur idx with
      values := [] } env
    refine wp_field (i := 5) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 cap sh cur idx with
      values := [] } env
    refine wp_field (i := 6) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 sh cur idx with
      values := [] } env
    refine wp_field (i := 7) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ (frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 cur idx)
      env
    have one : (UInt32.ofNat (4 * 1)).toNat = 4 := rfl
    have two : (UInt32.ofNat (4 * 2)).toNat = 8 := rfl
    have get (vs : List Wasm.Value) : ({ frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2
      hdr.aux3 cur idx with values := vs } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat a.value)) := rfl
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 cur idx
      with values := [] } env
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_store32_cons, one, two,
      ResidentMemoryRel.write32_pages]
    rw [ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega),
      ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega)]
    exact wp_children' reset slots reads visits bound marker rel' ex

end FirTalos.MarkerLoop
