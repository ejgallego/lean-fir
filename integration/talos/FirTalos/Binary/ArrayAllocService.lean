import FirTalos.Binary.ArrayAllocArguments
import FirTalos.Binary.JointReleased
import FirTalos.HostedEntry
import Fir.Compiler.OwnedHost
import Fir.Compiler.PrimitiveSignatures

/-!
# Serving private empty array allocations

The type parameter is erased, and the capacity is borrowed. Both constructors
therefore follow the same route. A typed private call supplies a readable Nat,
including capacities too large to fit in the target memory.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayAlloc

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.PrimitiveSignatures

variable {m : Spec.Module} {entry : Name} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}

def allocRow (n : Name) (erasedBorrow : Bool) : Row :=
  ⟨n, [(.erased, erasedBorrow), (.tobject, true)], .object⟩

/-- Recover precisely the source declaration for the ABI and the executable
probe, preserving the actual borrow bit of the erased parameter. -/
theorem arrayAllocTyped_iff {n : Name} :
    ArrayAllocTyped m n ↔ ArrayAllocOwn n ∧ ∃ eb, Declared m (allocRow n eb) := by
  constructor
  · rintro ⟨own, d, attr, p0, p1, found, ext, ordinary, ps, t0, t1, b1, result⟩
    have name : d.name = n := by
      simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
    refine ⟨own, p0.borrow, d, attr, found, ext, ordinary, name, ?_, result⟩
    simp [ps, Spec.RC.signature, Row.expected, allocRow, t0, t1, b1]
  · rintro ⟨own, eb, d, attr, found, ext, ordinary, _, checked, result⟩
    rcases eq : d.params with ⟨ps⟩
    rw [eq] at checked
    simp [Spec.RC.signature, Row.expected, allocRow, List.map_eq_cons_iff] at checked
    obtain ⟨p0, p1, rfl, ⟨t0, _⟩, t1, b1⟩ := checked
    exact ⟨own, d, attr, p0, p1, found, ext, ordinary, eq, t0, t1, b1, result⟩

/-- Source totality uses the checked private argument contract directly. -/
theorem alloc_total (w : Nat) (prog : ProgramFacts m entry)
    (sig : ArrayAllocTyped m q.name)
    (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ v h', arrayAllocMeaning q h w = .ok v h' w none := by
  have sig0 := sig
  have wf0 := wf
  obtain ⟨own, d, attr, p0, p1, found, ext, ordinary, ps, _, _, b1, resultTy⟩ := sig
  obtain ⟨_, d', found', _, params, result, publicIO, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have resultEq : q.result = .object := Option.some.inj (result.symm.trans resultTy)
  have owned : q.resultMode = .owned := by
    have checked := (FirTalos.HostedSteps.accepted_start prog.accepted).1
    rw [← mode, (Spec.checkModule_sound checked).mode found]
    rcases own with name | name <;> rw [name] <;> rfl
  have hParams : q.params = #[p0, p1] := params.trans ps
  have size := (Spec.RC.bindParams_typed bound).1
  rw [hParams] at size
  obtain ⟨v0, v1, args⟩ : ∃ v0 v1, q.args = #[v0, v1] := by
    rcases eq : q.args with ⟨ls⟩
    rw [eq] at size
    match ls, size with
    | [v0, v1], _ => exact ⟨v0, v1, rfl⟩
  have privateCall := publicIO.symm.trans (prog.priv _ _ found _ ext ordinary)
  obtain ⟨erased, admitted⟩ := arrayAllocNatArg sig0 wf0 privateCall typed args
  obtain ⟨c, cap, read, nat⟩ := reads_nat admitted (fun l ptr =>
    live l (.root (by simp [args]) ptr))
  have capRead : (sourceWriteReader h).nat p1 v1 = some cap := by
    change (content h v1).bind natContent = _
    rw [read, Option.bind_some]
    exact nat
  have first : (sourceWriteReader h).noHeap p0 v0 = true := erased
  have alloc := isArrayAlloc_iff.mpr own
  have accepts : admitsWrite q.resultMode q.result = true := by
    simp [admitsWrite, owned, resultEq]
  have kind : writeOp q.name = some .mkEmpty ∨ writeOp q.name = some .emptyWithCapacity := by
    rcases own with name | name <;> rw [name]
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨(Spec.alloc h (.array #[])).2, (Spec.alloc h (.array #[])).1, ?_⟩
  unfold arrayAllocMeaning arrayWriteMeaning
  rcases kind with row | row <;>
    simp [alloc, accepts, hParams, args, row, planWrite, first, b1, capRead, execWrite]

/-- The source answer also supplies the evidence selecting the lent route. -/
theorem alloc_lent (w : Nat) (prog : ProgramFacts m entry)
    (sig : ArrayAllocTyped m q.name)
    (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    allLent q.params q.args = true ∧
      ∃ v h', callPrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨v, h', ok⟩ := alloc_total w prog sig wf typed live
  obtain ⟨lent, answer⟩ := callPrimitives_of_alloc ok
  exact ⟨lent, v, h', answer⟩

theorem alloc_same :
    SameOn arrayAllocHostIn callHost
      (fun m t => ∃ n, t = .declaration n ∧ ArrayAllocTyped m n) := by
  rintro m entry tables n args s w prog ⟨_, eq, sig⟩ ⟨q, h, am, name, wf, typed, live, _, mem, vals⟩
  cases eq
  subst n
  exact callHost_alloc m w wf live mem.1 vals
    (alloc_lent w prog sig wf typed live).1 (isArrayAlloc_iff.mpr sig.1)

/-- Successful allocations and exhausted memory retain the bounds of the
owned host for both constructor names. -/
theorem alloc_served : Served callPrimitives arrayAllocHostIn ArrayAllocTyped where
  total w prog sig wf typed live _ _ := (alloc_lent w prog sig wf typed live).2
  related := by
    intro m entry tables q h h' s am args w v prog sig wf typed live paid mem vals ok
    have same := alloc_same w prog ⟨q.name, rfl, sig⟩
      (show TypedCall m tables q.name args s from ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩)
    dsimp only at same
    rw [← same]
    exact callHost_related m wf live mem vals ok

end FirTalos.Linking.Joint.ArrayAlloc
