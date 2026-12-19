import FirBlueprint.Targets.UnifiedArrayExtension
import FirBlueprint.Targets.NumericBodyDepth
import FirBlueprint.Targets.BinaryNaturalRequest

/-! The two captured list functions share the same two tag tests and one
recursive call. The length function projects only the tail, while sum
projects both head and tail. The code after recursion uses imports only. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

def nilCode : Wasm.Program :=
  [.call 1, .localSet 1, .localGet 1, .ret]

def afterCall (summing : Bool) : Wasm.Program :=
  if summing then
    [.localSet 4, .localGet 2, .localGet 4, .call 5, .localSet 5, .localGet 4,
     .call 4, .localGet 5, .ret]
  else
    [.localSet 3, .call 3, .localSet 4, .localGet 3, .localGet 4, .call 5,
     .localSet 5, .localGet 3, .call 4, .localGet 5, .ret]

def consCode (summing : Bool) : Wasm.Program :=
  [.localGet 0, .call 2, .localSet 2] ++
    (if summing then [.localGet 0, .call 3, .localSet 3, .localGet 3] else [.localGet 2]) ++
    [.call 6] ++ afterCall summing

def branch (index : UInt64) (yes no : Wasm.Program) : Wasm.Program :=
  [.localGet 0, .call 0, .constI64 index, .eqI64, .iff 0 0 yes no [] []]

def listFn (summing : Bool) : Wasm.Function :=
  { params := [.i32]
    locals := [.i32, .i32, .i32, .i32, .i32]
    body := branch 0 nilCode (branch 1 (consCode summing) [.unreachable]) ++ [.unreachable]
    results := [.i32] }

def ImportAt (m : Wasm.Module) (env : Wasm.HostEnv Host) (idx : Nat) (fn : Wasm.HostFn Host)
    (arguments results : Nat) : Prop :=
  (∃ imp, m.imports[idx]? = some imp ∧ imp.params.length = arguments ∧
    imp.results.length = results) ∧ env.funcs[idx]? = some fn

abbrev Unary (m : Wasm.Module) (env : Wasm.HostEnv Host) (idx : Nat) (fn : Wasm.HostFn Host) :=
  ImportAt m env idx fn 1 1

structure SumImports (m : Wasm.Module) (env : Wasm.HostEnv Host) : Prop where
  zero : ImportAt m env 1 (naturalLiteralFn 0) 0 1
  release : ImportAt m env 4 (decrementFn 1 true none) 1 0
  add : ImportAt m env 5 (externalFn natAddExternalOperation .tobject) 2 1

structure Layout (summing : Bool) (m : Wasm.Module) (env : Wasm.HostEnv Host) : Prop where
  localFn : m.imports[6]? = none
  body : m.funcs[6 - m.imports.length]? = some (listFn summing)
  tag : Unary m env 0 getTagFn
  first : Unary m env 2 (objectProjFn (if summing then 0 else 1))
  second : summing = true → Unary m env 3 (objectProjFn 1)
  base : NumericBody.singleDepth m nilCode = true
  finish : NumericBody.singleDepth m (afterCall summing) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def lengthIR : {sym // lowerSupported capturedRecursiveLength = .ok sym} :=
  ⟨_, by conv_lhs => cbv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lengthLayout {sym target hosts} (compiled : Compiles capturedRecursiveLength sym target hosts) :
    target.wasmModule.findExport (``sourceRecursiveLength).toString = some 6 ∧
    Layout false target.wasmModule hosts.env := by
  obtain ⟨lowered, valid, adapted, resolved⟩ := compiled
  cases Except.ok.inj (lowered.symm.trans lengthIR.2)
  simp only [FirTalos.adapt, resolveHosts, valid, pure, Except.pure, Bind.bind, Except.bind]
    at adapted resolved
  have shape := Except.ok.inj (adapted.symm.trans (by conv_lhs => cbv))
  have links := Except.ok.inj (resolved.symm.trans (by rfl))
  subst target hosts
  refine ⟨by cbv, rfl, rfl, ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩, ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩, ?_, rfl, rfl⟩
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def sumIR : {sym // lowerSupported capturedListSum = .ok sym} :=
  ⟨_, by conv_lhs => cbv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sumLayout {sym target hosts} (compiled : Compiles capturedListSum sym target hosts) :
    target.wasmModule.findExport (``sourceListSum).toString = some 6 ∧
    Layout true target.wasmModule hosts.env ∧ SumImports target.wasmModule hosts.env := by
  obtain ⟨lowered, valid, adapted, resolved⟩ := compiled
  cases Except.ok.inj (lowered.symm.trans sumIR.2)
  simp only [FirTalos.adapt, resolveHosts, valid, pure, Except.pure, Bind.bind, Except.bind]
    at adapted resolved
  have shape := Except.ok.inj (adapted.symm.trans (by conv_lhs => cbv))
  have links := Except.ok.inj (resolved.symm.trans (by rfl))
  subst target hosts
  refine ⟨by cbv, ⟨rfl, rfl, ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩,
    ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩, ?_, rfl, rfl⟩, ?_⟩
  · intro _
    exact ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨⟨_, rfl, rfl, rfl⟩, rfl⟩, ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩,
      ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩⟩

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
