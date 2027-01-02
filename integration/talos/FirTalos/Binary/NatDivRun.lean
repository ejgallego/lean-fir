import FirTalos.Binary.NatDivDispatch
import Interpreter.Wasm.Semantics.Lemmas

/-! # From dispatch through the actual worker call to the host outcome -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Linking.NatDecision FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private divSingleLimbBody divMultiLimbBody from Fir.Wasm.Emit.ResidentNatArithmetic
open private naturalRep_heap_lowBit_and_large from FirTalos.Binary.LinkerNatAddSubAlloc

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {g start : Nat} {q : Bool}
  {host : Store Host} {st : Store Unit} {t : MemoryState} {a b : Word32} {x y : Nat}
  {Q : Assertion Unit} {rest : Program}


open FirTalos.Binary.LinkerNatAddSubAlloc FirTalos.Binary.HelperStays
open FirTalos.Correctness FirTalos.Linking.Joint.NatDiv
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open private instruction_eq_of_same except_bind_ok from FirTalos.Binary.LinkerNatArith
open private run_trap_of_wp_body from FirTalos.Binary.LinkerNatMulDiv

variable {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {id z : Nat} {fn : Wasm.Function}
  {args : List Value}

theorem source {f actual : Fir.Wasm.Function} (same : Same f actual)
    (ad : FirTalos.function sm actual = .ok fn) :
    ∃ code, instructions sm f [] f.body = .ok code ∧
      fn.params = f.params.toList.map (fun b => FirTalos.abiKind b.2) ∧
      fn.locals = f.locals.toList.map (fun b => FirTalos.abiKind b.2) ∧
      fn.results = f.results.toList.map FirTalos.abiKind ∧
      fn.body = code ++ FirTalos.functionTerminal sm actual := by
  have body := ad
  unfold FirTalos.function at body
  obtain ⟨code,h,_⟩ := except_bind_ok body
  rw [same.body,(instruction_eq_of_same same).2] at h
  exact ⟨code,h,FirTalos.Binary.LinkerNatArith.function_decomp_of_same same ad h⟩

def Runs (n : Wasm.Module) (id : Nat) (st : Store Unit) (args : List Value)
    (next : Store Unit) (word : Word32) :=
  TerminatesWith {} n id st args
    (fun s vs => s = next ∧ vs = .i32 (UInt32.ofNat word.value) :: args.drop 2)

def Traps (n : Wasm.Module) (g id : Nat) (st : Store Unit) (args : List Value) :=
  ∃ N, ∀ fuel ≥ N, run fuel n id st args {} =
    .Trap (setFrontierStore st g ResidentAllocator.oomFrontierMark) "unreachable"

theorem of_body (localFn : n.imports[id]? = none)
    (found : n.funcs[id-n.imports.length]? = some fn)
    (params : fn.numParams = 2) (results : fn.results.length = 1)
    (body : wp n fn.body (Returns n R view full g host st z) st
      (fn.toLocals (args.take fn.numParams).reverse) {}) :
    NatOpOutcome n R view full g host st z (Runs n id st args) (Traps n g id st args) := by
  unfold wp at body
  obtain ⟨N,h⟩ := body
  let loc := fn.toLocals (args.take fn.numParams).reverse
  have initial := h N (Nat.le_refl _)
  have no : exec N n st loc fn.body {} ≠ .OutOfFuel := by
    intro fuel
    rw [show exec N n st _ fn.body {} = .OutOfFuel from fuel] at initial
    cases initial
  have stable : ∀ k ≥ N, exec k n st loc fn.body {} = exec N n st loc fn.body {} :=
    fun _ le => exec_fuel_mono le no
  have ok (next : Store Unit) (v : Word32)
      (eq : exec N n st loc fn.body {} = .Return next [.i32 (UInt32.ofNat v.value)]) :
      Runs n id st args next v := by
    apply terminatesWith_of_wp_body_at localFn found
    unfold wp
    refine ⟨N,fun k le => ?_⟩
    rw [(stable k le).trans eq]
    simp [FunctionBodyPost,results,params]
  change Returns n R view full g host st z (exec N n st loc fn.body {}) at initial
  generalize eq : exec N n st loc fn.body {} = c at initial
  cases initial with
  | immediate fits => exact .immediate fits (ok _ _ eq)
  | allocated large heap rest addr t placed rel =>
    exact .allocated large heap rest addr t placed rel (ok _ _ eq)
  | exhausted large miss lack mark same =>
    have align : align8 (headerBytes + naturalLimbBytes * (naturalLimbs z).length) = bytes z := by
      unfold bytes align8 headerBytes naturalLimbBytes; omega
    refine .oom large (.inr ?_) mark same ?_
    · rw [align]; exact ⟨miss,lack⟩
    · apply run_trap_of_wp_body localFn found
      unfold wp
      exact ⟨N,fun k le => (stable k le).trans eq⟩

def pair (a b : Word32) (tail : List Value) := index b.value :: index a.value :: tail

theorem worker_runs {actual : Fir.Wasm.Function} {tail : List Value}
    (H : Core sm n g) (alloc : Allocating n R view full ends start g) (rel : R host st)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (liveL : LiveNaturalBlock host.host.runtime.heap a x)
    (liveR : LiveNaturalBlock host.host.runtime.heap b y)
    (separate : WideFrame t a b x y) (pos : q = true → 0 < y)
    (same : Same (worker q) actual)
    (ad : FirTalos.function sm actual = .ok fn)
    (localFn : n.imports[id]? = none) (found : n.funcs[id-n.imports.length]? = some fn)
    (single : ∀ body P, 0 < y → y < x → y < 2^64 →
      instructions sm (worker q) [none] (divSingleLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {})
    (short : ∀ body P, 2^64 ≤ y → y < x → x.log2-y.log2 < 32 →
      instructions sm (worker q) [none] (divMultiLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {}) :
    NatOpOutcome n R view full g host st (result q x y)
      (Runs n id st (pair a b tail)) (Traps n g id st (pair a b tail)) := by
  obtain ⟨code,h,params,locals,results,body⟩ := source same ad
  have two : fn.numParams = 2 := by unfold Wasm.Function.numParams; rw [params]; cases q <;> rfl
  have one : fn.results.length = 1 := by rw [results]; cases q <;> rfl
  apply of_body localFn found two one
  have init : fn.toLocals ((pair a b tail).take fn.numParams).reverse = entry q a b := by
    rw [two]
    unfold Wasm.Function.toLocals
    rw [locals]
    cases q <;> rfl
  rw [init,body]
  exact worker_wp H (alloc.store rel) (alloc.startBase.trans (alloc.startLe rel))
    mem left right separate pos h (returns H.toAllocators alloc rel liveL liveR) single short

/-- On the repaired domain there are no outstanding execution premises. -/
theorem wide_runs {actual : Fir.Wasm.Function} {tail : List Value}
    (H : Core sm n g) (alloc : Allocating n R view full ends start g) (rel : R host st)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (liveL : LiveNaturalBlock host.host.runtime.heap a x)
    (liveR : LiveNaturalBlock host.host.runtime.heap b y)
    (separate : WideFrame t a b x y) (large : 2^64 ≤ y) (dist : 32 ≤ x.log2-y.log2)
    (same : Same (worker q) actual)
    (ad : FirTalos.function sm actual = .ok fn)
    (localFn : n.imports[id]? = none) (found : n.funcs[id-n.imports.length]? = some fn) :
    NatOpOutcome n R view full g host st (result q x y)
      (Runs n id st (pair a b tail)) (Traps n g id st (pair a b tail)) :=
  worker_runs H alloc rel mem left right liveL liveR separate (by intro; omega)
    same ad localFn found (by intros; omega) (by intros; omega)

end FirTalos.Binary.NatDivGeneric
