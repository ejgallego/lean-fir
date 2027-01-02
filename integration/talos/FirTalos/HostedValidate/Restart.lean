module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.TailCall
public import FirTalos.HostedValidate.Arguments
import all Fir.Wasm.Emit.TailCall
import all FirTalos.HostedEntry
import all FirTalos.HostedValidate.Stack
import all FirTalos.HostedValidate.StackLaws

@[expose] public section

set_option autoImplicit false

open Fir.Wasm.Emit.TailCall (zeroValue)
private abbrev tailZeroValue := zeroValue

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open private StrictFlow.push_flat from FirTalos.HostedValidate.Stack
open private strictFlow_congr list_filterMapM_mem_source lower_functions_and_imports
  from FirTalos.HostedValidate.StackLaws
open Fir.Wasm.Emit.TailCall (AssignmentFlow AssignmentFlow.fallthrough
  AssignmentFlow.needsInitialization parameterAssignments localInitializations
  localsNeedingInitialization analyzeInstructions analyzeInstruction)
open Fir.Wasm.Emit.TailCall (sameFVar)
open Fir.Wasm.Emit.TailCall (freshLoopLabel rewriteInstructions rewriteInstruction
  containsDirectSelfTailCall functionBodyFallsThrough)
open Fir.Wasm.Emit.TailCall (restartInstructions)

private theorem tailZeroValue_def (k : AbiKind) :
    tailZeroValue k = match k with
      | .object => [.i32Const .object 0]
      | .tagged => [.i32Const .tagged 0]
      | .tobject => [.i32Const .tobject 0]
      | .erased => [.i32Const .erased 0]
      | .reuseToken => [.i32Const .reuseToken 0]
      | .uint8 => [.i32Const .uint8 0]
      | .uint16 => [.i32Const .uint16 0]
      | .uint32 => [.i32Const .uint32 0]
      | .uint64 => [.i64Const .uint64 0]
      | .usize => [.i32Const .usize 0]
      | .float32 => [.i32Const .uint32 0, .f32ReinterpretI32 .float32]
      | .float => [.f64Const 0] := by
  cases k <;> rfl

private theorem strictFlow_zeroValue {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} (k : AbiKind) (pre : List Wasm.ValueType) :
    StrictFlow m fn ls pre (tailZeroValue k) (pre ++ [abiKind k]) := by
  cases k <;> simp only [tailZeroValue_def]
  case float32 =>
    have hFirst : StrictFlow m fn ls pre [.i32Const .uint32 0] (pre ++ [.i32]) :=
      StrictFlow.push_flat rfl
    have hSecond : StrictFlow m fn ls (pre ++ [.i32])
        [.f32ReinterpretI32 .float32] (pre ++ [.f32]) := by
      exact StrictFlow.singleton_flat (by simp [physSig?])
    simpa [abiKind, valueType, AbiKind.valueType] using hFirst.append hSecond
  all_goals
    exact StrictFlow.push_flat rfl

theorem strictFlow_restart {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {loopLabel : FVarId}
    (hNd : ((fn.params ++ fn.locals).map Prod.fst).toList.Nodup)
    (hLoop : (findLabel? ls loopLabel).isSome = true)
    (pre : List Wasm.ValueType) :
    StrictFlow m fn ls (pre ++ fn.params.toList.map (abiKind ∘ Prod.snd))
      (restartInstructions fn loopLabel) [] := by
  have hLookupOfMem : ∀ (x : FVarId) (k : AbiKind),
      (x, k) ∈ fn.params.toList ++ fn.locals.toList →
      findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some k := by
    have hAux : ∀ (xs : LocalKinds) (x : FVarId) (k : AbiKind),
        (xs.map Prod.fst).Nodup → (x, k) ∈ xs → findLocalKind? xs x = some k := by
      intro xs x k hN hM
      induction xs with
      | nil => cases hM
      | cons r rs ih =>
          simp only [List.map_cons, List.nodup_cons] at hN
          rcases List.mem_cons.mp hM with rfl | hTl
          · simp [findLocalKind?]
          · have hNe : r.1.name ≠ x.name := fun hEq => by
              rcases r with ⟨⟨rn⟩, rk⟩
              rcases x with ⟨xn⟩
              simp only at hEq; subst hEq
              exact hN.1 (List.mem_map.mpr ⟨(⟨rn⟩, k), hTl, rfl⟩)
            have hB : (r.1.name == x.name) = false := beq_eq_false_iff_ne.mpr hNe
            simp [findLocalKind?, hB, ih hN.2 hTl]
    intro x k hMem
    apply hAux _ x k _ hMem
    simpa [Array.toList_append, List.map_append] using hNd
  -- 1. parameterAssignments pops fn.params
  have hPopParams : ∀ (ps : List (FVarId × AbiKind)),
      (∀ p ∈ ps, p ∈ fn.params.toList ++ fn.locals.toList) →
      StrictFlow m fn ls (pre ++ ps.map (abiKind ∘ Prod.snd))
        (ps.reverse.map fun (x, _) => .localSet x) pre := by
    intro ps
    induction ps using List.reverseRecOn with
    | nil => intro _; simpa using StrictFlow.nil
    | append_singleton ps' p ih =>
        intro hSub
        rcases p with ⟨x, k⟩
        have hFX := hLookupOfMem x k (hSub (x, k) (by simp))
        simp only [List.map_append, Function.comp_def,
          List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
          ← List.append_assoc]
        refine .flat (pre := pre ++ ps'.map (abiKind ∘ Prod.snd))
          (ins := [abiKind k]) (outs := []) (out := pre) (by simp [physSig?, hFX]) ?_
        simpa using ih (fun q hq => hSub q (List.mem_append_left _ hq))
  have hPFlow : StrictFlow m fn ls (pre ++ fn.params.toList.map (abiKind ∘ Prod.snd))
      (parameterAssignments fn) pre :=
    hPopParams fn.params.toList (fun p hp => List.mem_append_left _ hp)
  -- 2. localInitializations preserves pre
  have hLocInit : ∀ (locs : List (FVarId × AbiKind)),
      (∀ r ∈ locs, r ∈ fn.params.toList ++ fn.locals.toList) →
      StrictFlow m fn ls pre
        (locs.flatMap fun (x, k) =>
          if (localsNeedingInitialization fn).contains x.name then
            tailZeroValue k ++ [.localSet x]
          else []) pre := by
    intro locs
    induction locs with
    | nil => intro _; exact .nil
    | cons r rs ih =>
        intro hSub
        rcases r with ⟨x, k⟩
        rw [List.flatMap_cons]
        have hTail := ih (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
        by_cases hInit : (localsNeedingInitialization fn).contains x.name = true
        · have hFX := hLookupOfMem x k (hSub (x, k) (List.mem_cons_self ..))
          have hZ := strictFlow_zeroValue (m := m) (fn := fn) (ls := ls) k pre
          have hS : StrictFlow m fn ls (pre ++ [abiKind k]) [.localSet x] pre := by
            simpa using StrictFlow.singleton_flat (m := m) (fn := fn) (ls := ls) (pre := pre)
              (inst := .localSet x) (ins := [abiKind k]) (outs := [])
              (by simp [physSig?, hFX])
          simpa [hInit] using (hZ.append hS).append hTail
        · simpa [hInit] using hTail
  have hLFlow : StrictFlow m fn ls pre (localInitializations fn) pre :=
    hLocInit fn.locals.toList (fun r hr => List.mem_append_right _ hr)
  -- 3. br loopLabel transitions pre to []
  have hBrFlow : StrictFlow m fn ls pre [.br loopLabel] [] := .br hLoop .nil
  unfold restartInstructions
  exact (hPFlow.append hLFlow).append hBrFlow

end FirTalos.HostedValidate
