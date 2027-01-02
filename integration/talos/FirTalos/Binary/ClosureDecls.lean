module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.CacheFloor
public import FirTalos.Binary.FrontierSlots
public import FirTalos.Binary.OperationCode
import all Fir.Wasm.Emit.ResidentCache
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.Binary.HostedClosureStart
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentRuntime

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FirTalos.Binary.HelperStays

open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (bind_ok)
open FirTalos.Linking (closureObjDecl closureRemDecl)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps)
open private reserveRange_preserves_non_heapStart from FirTalos.Binary.HostedClosureStart
open private closureMatches_step_globals internalizeOperationsUnchecked_preserves_globals_init
  from FirTalos.Binary.HostedClosureStart
open Fir.Wasm.Emit.ResidentRuntime (internalizeOperationsUnchecked)
open private installClosureApplicationGlobals closureApplicationGlobalDecls
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (isClosureApplicationOperation)
open Fir.Wasm.Emit.ResidentRuntime (validateOutput)
open Fir.Wasm.Emit.ResidentCache (installCacheAwareRewind)
open private step_preserves_data_and_init from FirTalos.Binary.BinaryPureBridge

/-- The two module-owned globals used by resident closure application. -/
def ClosureDecls (m : Fir.Wasm.Module) : Prop :=
  m.globals[1]? = some closureObjDecl ∧ m.globals[2]? = some closureRemDecl

private theorem closureDecls_push {m : Fir.Wasm.Module} (d : Fir.Wasm.GlobalDecl)
    (decls : ClosureDecls m) : ClosureDecls { m with globals := m.globals.push d } := by
  have h1 := (Array.getElem?_eq_some_iff.mp decls.1).1
  have h2 := (Array.getElem?_eq_some_iff.mp decls.2).1
  unfold ClosureDecls at *
  constructor
  · rw [Array.getElem?_push, ite_eq_right (by omega)]
    exact decls.1
  · rw [Array.getElem?_push, ite_eq_right (by omega)]
    exact decls.2

private theorem closureProjections_step {m out : Fir.Wasm.Module}
    (decls : ClosureDecls m)
    (ok : applyStep false .closureProjections m = .ok out) : ClosureDecls out := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentRuntime.internalizeClosureProjections at ok
  cases has : m.runtimeOperations.any isClosureApplicationOperation with
  | true =>
      dsimp only at ok
      rw [has] at ok
      simp only [↓reduceIte] at ok
      peel ok
      unfold validateOutput at ok
      cases ok
      have hInt := ‹internalizeOperationsUnchecked _ _ = Except.ok out›
      have hGlobals := (internalizeOperationsUnchecked_preserves_globals_init hInt).1
      unfold ClosureDecls at *
      constructor
      · rw [hGlobals]
        rw [installClosureApplicationGlobals, Array.getElem?_append_left
          (Array.getElem?_eq_some_iff.mp decls.1).1]
        exact decls.1
      · rw [hGlobals]
        rw [installClosureApplicationGlobals, Array.getElem?_append_left
          (Array.getElem?_eq_some_iff.mp decls.2).1]
        exact decls.2
  | false =>
      dsimp only at ok
      rw [has] at ok
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      peel ok
      unfold validateOutput at ok
      cases ok
      have hInt := ‹internalizeOperationsUnchecked _ _ = Except.ok out›
      have hGlobals := (internalizeOperationsUnchecked_preserves_globals_init hInt).1
      unfold ClosureDecls at *
      simpa [hGlobals] using decls

private theorem cacheSets_step {m out : Fir.Wasm.Module}
    (decls : ClosureDecls m)
    (ok : applyStep false .cacheSets m = .ok out) : ClosureDecls out := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  revert out
  show FirTalos.Binary.HelperExports.Post ClosureDecls
    (ResidentCache.internalizeCacheSets m false)
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    first
    | exact decls
    | (unfold ClosureDecls
       rw [rewind_globals (by assumption)]
       exact closureDecls_push (m := m) _ decls)
    | simp_all

private theorem closureMatches_step {m out : Fir.Wasm.Module}
    (decls : ClosureDecls m)
    (ok : applyStep false .closureMatches m = .ok out) : ClosureDecls out := by
  have hGlobals := (closureMatches_step_globals ok).1
  unfold ClosureDecls at *
  rw [hGlobals]
  exact decls

private theorem closureDecls_step {s : ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (decls : ClosureDecls m) (notAllocator : s ≠ .allocator)
    (ok : applyStep false s m = .ok out) : ClosureDecls out := by
  by_cases hProj : s = .closureProjections
  · subst s
    exact closureProjections_step decls ok
  by_cases hMatch : s = .closureMatches
  · subst s
    exact closureMatches_step decls ok
  by_cases hCache : s = .cacheSets
  · subst s
    exact cacheSets_step decls ok
  have globalsEq := (step_preserves_data_and_init s m out ok).2.2
    notAllocator hProj hMatch hCache
  unfold ClosureDecls at *
  rw [globalsEq]
  exact decls

/-- The two closure globals survive every successful suffix that omits the allocator. -/
theorem ClosureDecls.steps {xs : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (decls : ClosureDecls m) (notAllocator : .allocator ∉ xs)
    (ok : applySteps false xs m = .ok out) : ClosureDecls out := by
  induction xs generalizing m out with
  | nil =>
      rw [applySteps] at ok
      cases ok
      exact decls
  | cons s xs ih =>
      rw [applySteps] at ok
      obtain ⟨mid, first, later⟩ := FirTalos.Linker.bind_ok ok
      have notHead : s ≠ .allocator := by
        intro eq
        subst s
        exact notAllocator (by simp)
      have notTail : .allocator ∉ xs := by
        intro mem
        exact notAllocator (by simp [mem])
      exact ih (closureDecls_step decls notHead first) notTail later

theorem ClosureDecls.ends {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {ρ : Nat → Nat} (decls : ClosureDecls m) (ends : Ends m out d ρ) : ClosureDecls out := by
  obtain ⟨l, hRange, _, _, places⟩ := ends
  have hBound : (ResidentPanicReport.installBounds d l).globals = m.globals := by
    rw [(bounds_rest d l).2, places.globals]
  have hAtObj : (ResidentPanicReport.installBounds d l).globals[1]? = some closureObjDecl := by
    rw [hBound]
    exact decls.1
  have hAtRem : (ResidentPanicReport.installBounds d l).globals[2]? = some closureRemDecl := by
    rw [hBound]
    exact decls.2
  have outObj : out.globals[1]? = some closureObjDecl := by
    have hOk := hRange
    unfold ResidentPanicReport.reserveRange at hOk
    peel hOk
    rename_i _ checked
    cases hOk
    have loop := ‹forIn (_ ++ _) _ _ = Except.ok _›
    exact reserveRange_preserves_non_heapStart hAtObj (by decide) loop
  have outRem : out.globals[2]? = some closureRemDecl := by
    have hOk := hRange
    unfold ResidentPanicReport.reserveRange at hOk
    peel hOk
    rename_i _ checked
    cases hOk
    have loop := ‹forIn (_ ++ _) _ _ = Except.ok _›
    exact reserveRange_preserves_non_heapStart hAtRem (by decide) loop
  exact ⟨outObj, outRem⟩

end FirTalos.Binary.HelperStays
