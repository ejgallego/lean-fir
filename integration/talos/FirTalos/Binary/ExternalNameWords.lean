module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.LinkerClosureTables
public import FirTalos.Binary.HelperExports
public import FirTalos.Binary.ExternalNameCallSite
import all Fir.Wasm.Emit.ResidentPlatform
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentFixedWidth
import all Fir.Wasm.Emit.ResidentUSize

/-! # Function-name growth for scalar linker families -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Helper Post)

open Fir.Wasm.Emit.ResidentFixedWidth (internalizeSelected)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
open private rewriteRuntimeFunction rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat
open Fir.Wasm.Emit.ResidentFloat (runtimeName? runtimeFunction internalizeRuntimeOne
  internalizeRuntime)

private theorem fixedWidth_functions_helper :
    ∀ f ∈ ResidentFixedWidth.functions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 63 := by simpa [ResidentFixedWidth.functions] using hi
  interval_cases i <;> helper

private theorem fixedWidth_functions_flat :
    ∀ f ∈ ResidentFixedWidth.functions, Flat f.name := by
  intro f member
  exact flat_of_helper (fixedWidth_functions_helper f member)

private theorem fixedWidth_selected (m : Module) (ds : Array Name) :
    Post (fun out => Growth m.functions out.functions)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine Growth.append ((Growth.refl _).map _ (by intro; rfl)) ?_
    intro f member
    exact fixedWidth_functions_flat f (Array.mem_filter.mp member).1

private theorem mapError_ok {ε δ α : Type} {f : ε → δ} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok value => simpa [Except.mapError] using h

private theorem uSize_functions_helper :
    ∀ f ∈ ResidentUSize.functions, Helper f.name := by
  intro f member
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have hi' : i < 14 := by simpa [ResidentUSize.functions] using hi
  interval_cases i <;> helper

private theorem uSize_functions_flat :
    ∀ f ∈ ResidentUSize.functions, Flat f.name := by
  intro f member
  exact flat_of_helper (uSize_functions_helper f member)

theorem usizeAvailable : Grows (ResidentUSize.internalizeAvailable · false) := by
  intro m
  unfold ResidentUSize.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    have rewriteOk := mapError_ok (by assumption)
    refine Growth.append ?_ ?_
    · exact (callSiteRewrite_grows rewriteOk).map _ (by intro; rfl)
    · intro f member
      exact uSize_functions_flat f (Array.mem_filter.mp member).1

private theorem platform_helper_flat : Flat ResidentPlatform.helperName := by
  unfold Flat ResidentPlatform.helperName
  exact ⟨"fir_ext_System_Platform_getNumBits", rfl⟩

private theorem platform_internalize (m : Module) :
    Post (fun out => Growth m.functions out.functions)
      (ResidentPlatform.internalize m false) := by
  unfold ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  exact (Growth.refl _).map _ (by intro; rfl) |>.push platform_helper_flat

private theorem float_external_functions_helper :
    ∀ f ∈ ResidentFloat.externalFunctions, Helper f.name := by
  intro f member
  have every (op : Fir.LeanIR.FloatPrimitives.Op) : Helper (ResidentFloat.helper op).name := by
    cases op <;> helper
  rcases Array.mem_push.mp member with mem | rfl
  · obtain ⟨op, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
    exact every _
  · helper

private theorem float_external_functions_flat :
    ∀ f ∈ ResidentFloat.externalFunctions, Flat f.name := by
  intro f member
  exact flat_of_helper (float_external_functions_helper f member)

private theorem float_runtimeFunction_name {op : RuntimeOp} {name : Name} {f : Function}
    (nameRun : runtimeName? op = some name)
    (functionRun : runtimeFunction op = .ok f) : f.name = name := by
  cases op with
  | box scalar result =>
      cases scalar <;> cases result <;>
        simp [runtimeName?, runtimeFunction] at nameRun functionRun
      all_goals
        cases functionRun
        simp_all [ResidentFloat.float32BoxFunction, ResidentFloat.float32BoxName,
          ResidentFloat.boxFunction, ResidentFloat.boxName]
  | unbox scalar =>
      cases scalar <;> simp [runtimeName?, runtimeFunction] at nameRun functionRun
      all_goals
        cases functionRun
        simp_all [ResidentFloat.float32UnboxFunction, ResidentFloat.float32UnboxName,
          ResidentFloat.unboxFunction, ResidentFloat.unboxName]
  | scalarProj width offset result =>
      cases result <;> simp [runtimeName?, runtimeFunction] at nameRun functionRun
      simp [ResidentFloat.scalarProjectionFunction] at functionRun
      split at functionRun
      · cases functionRun
        simp_all [ResidentFloat.scalarProjectionName]
      · simp at functionRun
  | _ => simp [runtimeName?] at nameRun functionRun

private theorem float_runtime_one (m : Module) (op : RuntimeOp) :
    Post (fun out => Growth m.functions out.functions) (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne
  post
  rename_i _ name nameRun _ function functionRun
  have functionFlat : Flat function.name := by
    rw [float_runtimeFunction_name nameRun functionRun]
    exact flat_of_helper (HelperExports.float_helper nameRun)
  exact (Growth.refl _).map _ (by intro; rfl) |>.push functionFlat

private theorem float_foldGrowth {ε α : Type}
    {step : Module → α → Except ε Module}
    (stepGrows : ∀ m a, Post (fun out => Growth m.functions out.functions) (step m a)) :
    ∀ (xs : List α) (m : Module),
      Post (fun out => Growth m.functions out.functions) (xs.foldlM step m)
  | [], m => Post.pure (Growth.refl _)
  | x :: xs, m => by
      rw [List.foldlM_cons]
      refine Post.bind _ (stepGrows m x) fun mid firstGrowth => ?_
      intro out run
      exact firstGrowth.trans (float_foldGrowth stepGrows xs mid out run)

private theorem float_runtime (m : Module) :
    Post (fun out => Growth m.functions out.functions) (internalizeRuntime m) := by
  unfold internalizeRuntime
  dsimp only
  rw [← Array.foldlM_toList]
  exact float_foldGrowth float_runtime_one _ _

private theorem float_available_finish (m : Module) (present : Array Name) (mid : Module)
    (runtime : internalizeRuntime m = .ok mid) :
    Growth m.functions
      ((mid.functions.map fun function =>
        { function with body := function.body.map (rewriteExternalInstruction present) }) ++
        ResidentFloat.externalFunctions.filter fun function =>
          (present.map ResidentFloat.externalName).contains function.name) := by
  have base : Growth m.functions mid.functions := (float_runtime m) mid runtime
  apply Growth.append
  · exact base.map _ (by intro; rfl)
  · intro f member
    exact float_external_functions_flat f (Array.mem_filter.mp member).1

theorem floatAvailable : Grows (ResidentFloat.internalizeAvailable · false) := by
  intro m
  unfold ResidentFloat.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact Growth.refl _
    | exact float_available_finish _ _ _ (by assumption)

theorem platformAvailable : Grows (ResidentPlatform.internalizeAvailable · false) := by
  intro m
  unfold ResidentPlatform.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact Growth.refl _
    | exact platform_internalize _

theorem fixedWidthAvailable : Grows (ResidentFixedWidth.internalizeAvailable · false) := by
  intro m
  unfold ResidentFixedWidth.internalizeAvailable
  post
  all_goals first
    | exact Growth.refl _
    | exact fixedWidth_selected _ _

end FirTalos.Binary.ExternalNames
