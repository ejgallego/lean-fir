module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.RuntimeOpLaws
public import Fir.Wasm.ValidateLaws
public import Fir.Wasm.Emit.ResidentPanicReport
public import FirTalos.Binary.CompiledAbi
public import FirTalos.Binary.LinkerPlan
public import FirTalos.Binary.CoreHelperStays
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.CoreHelperStays

/-!
# Shape and operation preservation for panic-report installation

Installing report helpers extends the function list and retains the module's
initializers. If panicCore is imported, its replacement only recollects
operations from source functions and the panic body, which contains no cache
setter.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.Wasm Fir.Wasm.Emit
open private installPanic_facts buildPanicFunction_facts validateInput from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic panicStubFor)
open FirTalos.Binary.CoreHelperStays (CallsRuntime CallsRuntimeOne)
open private validateModule_runtimeOps_cover
  collectRuntimeOps_of_callsRuntime callsRuntime_of_collectRuntimeOps
  from FirTalos.Binary.CoreHelperStays

private theorem collectRuntimeOpsFrom_mem_elim {op : RuntimeOp} {init : Array RuntimeOp}
    {fns : Array Function} (hMem : op ∈ collectRuntimeOpsFrom init fns) :
    op ∈ init ∨ ∃ f ∈ fns, CallsRuntime op f.body := by
  have hStep : ∀ (n : Nat) (x : Instruction), sizeOf x ≤ n →
      ∀ s : Array RuntimeOp × Std.HashSet RuntimeOp,
      op ∈ (collectRuntimeOpsFrom.collectInstruction s x).1 →
      op ∈ s.1 ∨ CallsRuntimeOne op x := by
    intro n
    induction n with
    | zero => intro x hSz; cases x <;> simp at hSz
    | succ k ihk =>
      intro x hSz s hs
      rw [collectRuntimeOpsFrom.collectInstruction.eq_def] at hs
      cases x with
      | call t =>
        cases t with
        | runtime rop =>
          dsimp only at hs
          split at hs
          · exact .inl hs
          · rcases Array.mem_push.mp hs with hOld | hEq
            · exact .inl hOld
            · exact .inr (by simp [CallsRuntimeOne, hEq])
        | declaration _ => exact .inl hs
      | block _ b | loop _ b =>
        dsimp only at hs
        have hL : ∀ (ys : List Instruction), (∀ y ∈ ys, sizeOf y ≤ k) →
            ∀ s' : Array RuntimeOp × Std.HashSet RuntimeOp,
            op ∈ (ys.foldl collectRuntimeOpsFrom.collectInstruction s').1 →
            op ∈ s'.1 ∨ CallsRuntime op ys := by
          intro ys
          induction ys with
          | nil => intro _ s' hs'; exact .inl hs'
          | cons y ys ihy =>
            intro hB s' hs'
            rcases ihy (fun z hz => hB z (List.mem_cons_of_mem _ hz)) _ hs' with h1 | hRest
            · rcases ihk y (hB y List.mem_cons_self) s' h1 with hOld | hY
              · exact .inl hOld
              · exact .inr (by simp [CallsRuntime, hY])
            · exact .inr (by simp [CallsRuntime, hRest])
        rcases hL b (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp_all; omega) s hs with hOld | hB
        · exact .inl hOld
        · exact .inr (by simp [CallsRuntimeOne, hB])
      | ifElse t e =>
        dsimp only at hs
        have hL : ∀ (ys : List Instruction), (∀ y ∈ ys, sizeOf y ≤ k) →
            ∀ s' : Array RuntimeOp × Std.HashSet RuntimeOp,
            op ∈ (ys.foldl collectRuntimeOpsFrom.collectInstruction s').1 →
            op ∈ s'.1 ∨ CallsRuntime op ys := by
          intro ys
          induction ys with
          | nil => intro _ s' hs'; exact .inl hs'
          | cons y ys ihy =>
            intro hB s' hs'
            rcases ihy (fun z hz => hB z (List.mem_cons_of_mem _ hz)) _ hs' with h1 | hRest
            · rcases ihk y (hB y List.mem_cons_self) s' h1 with hOld | hY
              · exact .inl hOld
              · exact .inr (by simp [CallsRuntime, hY])
            · exact .inr (by simp [CallsRuntime, hRest])
        rcases hL e (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp_all; omega) _ hs with h1 | hE
        · rcases hL t (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp_all; omega) s h1 with hOld | hT
          · exact .inl hOld
          · exact .inr (by simp [CallsRuntimeOne, hT])
        · exact .inr (by simp [CallsRuntimeOne, hE])
      | _ => exact .inl hs
  have hList : ∀ (ys : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ (ys.foldl collectRuntimeOpsFrom.collectInstruction s).1 →
      op ∈ s.1 ∨ CallsRuntime op ys := by
    intro ys
    induction ys with
    | nil => intro s hs; exact .inl hs
    | cons y ys ih =>
      intro s hs
      rcases ih _ hs with h1 | hRest
      · rcases hStep (sizeOf y) y (Nat.le_refl _) s h1 with hOld | hY
        · exact .inl hOld
        · exact .inr (by simp [CallsRuntime, hY])
      · exact .inr (by simp [CallsRuntime, hRest])
  have hFns : ∀ (fs : List Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ (fs.foldl (fun acc fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc) s).1 →
      op ∈ s.1 ∨ ∃ f ∈ fs, CallsRuntime op f.body := by
    intro fs
    induction fs with
    | nil => intro s hs; exact .inl hs
    | cons f rest ih =>
      intro s hs
      rcases ih _ hs with h1 | ⟨g, hg, hG⟩
      · rcases hList f.body s h1 with hOld | hF
        · exact .inl hOld
        · exact .inr ⟨f, List.mem_cons_self, hF⟩
      · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hG⟩
  unfold collectRuntimeOpsFrom at hMem
  dsimp only at hMem
  rw [← Array.foldl_toList] at hMem
  rcases hFns fns.toList _ hMem with hOld | ⟨f, hf, hC⟩
  · exact .inl hOld
  · exact .inr ⟨f, Array.mem_toList_iff.mp hf, hC⟩

private theorem installPanic_shape {module out : Fir.Wasm.Module}
    (_valid : validateModule module = .ok ())
    (installed : installPanic module = .ok out) :
    out.initializers = module.initializers ∧
    (∃ extra : List Function, out.functions.toList = module.functions.toList ++ extra) ∧
    (∀ name kind, RuntimeOp.cacheSet name kind ∈ out.runtimeOperations →
      RuntimeOp.cacheSet name kind ∈ module.runtimeOperations) := by
  obtain ⟨_, hInit, _, _, _, _, _, added, hFns, hOps, hAdded⟩ := installPanic_facts installed
  refine ⟨hInit, ⟨added.toList, by rw [hFns, Array.toList_append]⟩, ?_⟩
  intro name kind member
  rcases hOps with hSame | hColl
  · rw [hSame] at member; exact member
  · rw [hColl] at member
    rcases collectRuntimeOpsFrom_mem_elim member with hOld | ⟨function, hNew, calls⟩
    · exact hOld
    · obtain ⟨_, _, _, hBuild⟩ := hAdded function hNew
      obtain ⟨_, _, _, _, _, hCases⟩ := buildPanicFunction_facts hBuild
      rcases hCases with ⟨rfl, _, _⟩ | ⟨dk, mk, rfl, _, _⟩ | ⟨rfl, _⟩
      · simp [CallsRuntime, CallsRuntimeOne, ResidentPanicReport.panicFunction,
          ResidentPanicReport.panicFunctionFor] at calls
      · simp [CallsRuntime, CallsRuntimeOne, ResidentPanicReport.panicFunctionFor] at calls
      · simp [CallsRuntime, CallsRuntimeOne, panicStubFor] at calls

theorem installed_shape {m p : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config}
    (valid : validateModule m = .ok ())
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    p.initializers = m.initializers ∧
    (∃ extra : List Function, p.functions.toList = m.functions.toList ++ extra) ∧
    (∀ name kind, RuntimeOp.cacheSet name kind ∈ p.runtimeOperations →
      RuntimeOp.cacheSet name kind ∈ m.runtimeOperations) := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same (by assumption)
  have panicFacts := installPanic_shape valid (by assumption)
  rcases panicFacts with ⟨init, ⟨extra, operations⟩⟩
  rcases extra with ⟨extra, functions⟩
  exact ⟨init, ⟨⟨extra ++ [ResidentPanicReport.appendFunction d,
    ResidentPanicReport.resetFunction d], by simp [functions, Array.toList_append]⟩, operations⟩⟩

end FirTalos.RoutedOps
