module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.InstructionLaws
public import Fir.Wasm.Emit.ResidentPanicReport
public import FirTalos.Binary.CompiledAbi
import all FirTalos.HostedAdapterCoverage
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentAllocator

/-! # What the linker knows about the allocator when it reserves the report range -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Function)
open FirTalos.HostedSteps (boundOk)
open FirTalos.Binary.CompiledAbi (output_same mapError_ok)
open private heapStartGlobal boundedRewind validateInput from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (allocatorGlobals? AllocatorGlobals
  AllocatorGlobals.frontier validateOutput)

/-- The allocator of `m` uses the global `k`. Pruning may have removed the two small functions. -/
structure AllocatorAt (m : Fir.Wasm.Module) (k : Nat) : Prop where
  own : ∃ i, i < m.globals.size ∧ k = m.cacheGlobalKinds.size + i
  allocate : m.functions.find? (·.name == ResidentAllocator.allocateName) = some (ResidentAllocator.allocateFunction k)
  frontier : ∀ f, m.functions.find? (·.name == ResidentAllocator.frontierName) = some f → f = ResidentAllocator.frontierFunction k
  setFrontier : ∀ f, m.functions.find? (·.name == ResidentAllocator.setFrontierName) = some f → f = ResidentAllocator.setFrontierFunction k

theorem allocatorGlobals_at {m : Fir.Wasm.Module} {g : AllocatorGlobals} (ok : allocatorGlobals? m = some g) :
    AllocatorAt m (AllocatorGlobals.frontier g) := by
  unfold allocatorGlobals? at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨a, found, k, at_, ⟨⟩, front, ⟨⟩, set, ok⟩ := ok
  have frontier : AllocatorGlobals.frontier g = k := by
    split at ok
    · cases ok; rfl
    · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok; rfl
  rw [frontier]
  have nameF (i : Nat) : (ResidentAllocator.frontierFunction i).name = ResidentAllocator.frontierName := rfl
  have nameS (i : Nat) : (ResidentAllocator.setFrontierFunction i).name = ResidentAllocator.setFrontierName := rfl
  have here := List.find?_some at_
  obtain ⟨i, small, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some at_)
  refine ⟨⟨i, List.mem_range.mp small, rfl⟩, by rw [found, eq_of_beq here], fun f at_ => ?_, fun f at_ => ?_⟩
  · simp only [guard] at front
    split at front
    · next same => rw [nameF, at_] at same; exact eq_of_beq same
    · cases front
  · simp only [guard] at set
    split at set
    · next same => rw [nameS, at_] at same; exact eq_of_beq same
    · cases set

/-- The start of the heap after the report range `d`. -/
def heapStart (d : ResidentPanicReport.Descriptor) : Fir.Wasm.GlobalDecl :=
  { kind := .uint32, init := .i32 (UInt32.ofNat d.finish) }

private theorem set_start {n : Nat} {gs out : Array Fir.Wasm.GlobalDecl} {d : ResidentPanicReport.Descriptor}
    {i : Nat} (at_ : gs[i]? = some (heapStart d)) :
    ∀ {ks : List Nat}, (forIn ks gs fun k (gs : Array Fir.Wasm.GlobalDecl) => (do
      unless gs[k - n]? == some heapStartGlobal do throw ResidentPanicReport.Error.unrecognizedAllocator
      pure (ForInStep.yield (gs.set! (k - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) })) :
        Except ResidentPanicReport.Error _)) = .ok out → out[i]? = some (heapStart d) ∧ out.size = gs.size := by
  intro ks
  induction ks generalizing gs with
  | nil => intro ok; cases ok; exact ⟨at_, rfl⟩
  | cons k ks ih =>
    intro ok
    rw [List.forIn_cons] at ok
    by_cases is : (gs[k - n]? == some heapStartGlobal) = true
    · simp only [is, ↓reduceIte] at ok
      have := ih (gs := gs.set! (k - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) }) (by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        split
        · next eq => subst eq; rw [ite_eq_left (Array.getElem?_eq_some_iff.mp at_).1]; rfl
        · exact at_) ok
      exact ⟨this.1, by simpa using this.2⟩
    · simp only [is] at ok
      cases ok

private theorem all_start {n i : Nat} {gs out : Array Fir.Wasm.GlobalDecl} {d : ResidentPanicReport.Descriptor}
    (small : i < gs.size) {ks : List Nat} (ok : (forIn ((n + i) :: ks) gs fun k (gs : Array Fir.Wasm.GlobalDecl) => (do
      unless gs[k - n]? == some heapStartGlobal do throw ResidentPanicReport.Error.unrecognizedAllocator
      pure (ForInStep.yield (gs.set! (k - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) })) :
        Except ResidentPanicReport.Error _)) = .ok out) :
    out[i]? = some (heapStart d) ∧ out.size = gs.size := by
  rw [List.forIn_cons] at ok
  by_cases is : (gs[n + i - n]? == some heapStartGlobal) = true
  · simp only [is, ↓reduceIte] at ok
    have := set_start (gs := gs.set! (n + i - n) { heapStartGlobal with init := .i32 (UInt32.ofNat d.finish) })
      (d := d) (i := i) (by simp [small]; rfl) ok
    exact ⟨this.1, by simpa using this.2⟩
  · simp only [is] at ok
    cases ok

/-- A linked module with a reserved report range. -/
structure Reserved (d : ResidentPanicReport.Descriptor) (m out : Fir.Wasm.Module) (k : Nat) : Prop where
  allocator : AllocatorAt m k
  start : out.globals[k - m.cacheGlobalKinds.size]? = some (heapStart d)
  globals : out.globals.size = m.globals.size
  rest : { out with functions := m.functions, globals := m.globals, memory := m.memory } = m
  memory : out.memory = some { ResidentRuntime.residentMemory with
    pagesMin := UInt32.ofNat ((d.finish + 65536 - 1) / 65536) }
  functions : ∃ φ : Function → Function, out.functions = m.functions.map φ ∧
    (∀ f, (φ f).name = f.name ∧ (φ f).signature = f.signature) ∧ ∀ f, f.name ≠ ResidentAllocator.rewindName → φ f = f
  valid : Fir.Wasm.validateModule m = .ok () ∧ Fir.Wasm.validateModule out = .ok ()

theorem reserveRange_reserved {d : ResidentPanicReport.Descriptor} {m out : Fir.Wasm.Module}
    (ok : ResidentPanicReport.reserveRange d m = .ok out) : ∃ k, Reserved d m out k := by
  unfold ResidentPanicReport.reserveRange at ok
  peel ok
  rename_i _ checked
  cases ok
  have validOut := mapError_ok checked
  have found := ‹allocatorGlobals? m = some _›
  have alloc := allocatorGlobals_at found
  have validIn := mapError_ok ‹validateInput m = .ok _›
  have loop := ‹forIn (_ ++ _) _ _ = Except.ok _›
  obtain ⟨i, small, at_⟩ := alloc.own
  rw [List.singleton_append, at_] at loop
  have both := all_start small loop
  refine ⟨_, alloc, by rw [at_, Nat.add_sub_cancel_left]; exact both.1, both.2, rfl, rfl, ⟨_, rfl, fun f => ?_, fun f other => ?_⟩, validIn, validOut⟩
  · split
    · unfold boundedRewind; split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · simp [other]
end FirTalos.Linker
