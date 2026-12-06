import FirBlueprint.Targets.UnifiedFragmentPreservation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment FirBlueprint.Targets.UnifiedFragment

/-! A pure return can observe the effect of an outstanding host failure on the
export postcondition. The same source and physical argument execute successfully
with zero allocation. -/

namespace FirBlueprint.Targets.UnifiedFragment.InitialFailure

private def input : LCNF.Param .impure :=
  { fvarId := ⟨.num .anonymous 1⟩, binderName := .anonymous, type := LCNF.ImpureType.uint64, borrow := false }

private def entry : Name := .num .anonymous 2

private def body : LCNF.Code .impure := .return input.fvarId

private def decl : LCNF.Decl .impure :=
  { name := entry, params := #[input], type := input.type, value := .code body,
    levelParams := [], recursive := false, inlineAttr? := none }

private def program : Fir.LeanIR.ImpureProgram := ⟨#[decl]⟩

private def fn : Fir.Wasm.Function :=
  { name := entry, params := #[(input.fvarId, .uint64)], locals := #[],
    results := #[.uint64], body := [.localGet input.fvarId, .ret] }

private def symbolic : Fir.Wasm.Module :=
  { functions := #[fn], imports := #[], exports := #[entry], initializers := #[], runtimeOperations := #[] }

private def wasm : Wasm.Module :=
  { funcs := [{ params := [.i64], results := [.i64], body := [.localGet 0, .ret] }],
    exports := [{ name := entry.toString, funcIdx := 0 }] }

private def target : FirTalos.AdaptedModule := { wasmModule := wasm, sourceMap := { functionOrigins := #[.definition entry] } }

private def hosts : ResolvedHosts := ⟨[]⟩

private def start : Wasm.Store Host := { initialStore symbolic wasm unifiedProvider with
  host := { initialHost symbolic unifiedProvider with failure? := some (.arityMismatch 1 0)} }

set_option maxHeartbeats 1000000
private theorem admitted : UnifiedProgram program entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

attribute [local cbv_eval] compileCodeCore.eq_def
private theorem lowered : lowerSupported program = .ok symbolic := by cbv

private theorem valid : validateModule symbolic = .ok () := by cbv
private theorem adapted : FirTalos.adapt symbolic = .ok target := by cbv
private theorem resolved : resolveHosts symbolic = .ok hosts := by cbv

private def sourceValue : Value := .scalar (.uint64 7)
private theorem entryBound :
    program.findDecl? entry = some decl ∧ decl.value = .code body ∧
    effectiveDeclarationResultKind? decl = some .uint64 ∧
    bindParams decl.params #[sourceValue] = .ok [(input.fvarId, sourceValue)] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem prerequisites :
    start.host.externals = unifiedProvider ∧
    ConcreteRuntimeRel start.host.runtime (initialWitness #[] #[]) {} ∧
    FirBlueprint.Targets.CoreFragment.AllObjectFields {} ∧
    ClosureTablesAgree start (initialWitness #[] #[]) ∧
    start.host.runtime.heap.AddressSpaceBudget 0 ∧
    PhysicalValueRel (initialWitness #[] #[]) .uint64 (.i64 7) sourceValue ∧
    UnifiedExecutionBudget program [] {} [(input.fvarId, sourceValue)] body {} (.returned sourceValue) 0 := by
  refine ⟨rfl, ConcreteRuntimeRel.moduleInitial #[] #[] [], ?_, ⟨rfl, rfl⟩, ?_, .word64 .uint64, .ret rfl⟩
  · simp [FirBlueprint.Targets.CoreFragment.AllObjectFields]
  · constructor <;> decide +kernel

private theorem identityRun (s : Wasm.Store Host) (x : UInt64) :
    Wasm.TerminatesWith hosts.env wasm 0 s [.i64 x] (fun t vs => t = s ∧ vs = [.i64 x]) := by
  let f : Wasm.Function := { params := [.i64], results := [.i64], body := [.localGet 0, .ret] }
  apply terminatesWith_of_wp_body_at (function := f) rfl rfl
  change Wasm.wp _ (.localGet 0 :: .ret :: []) _ s {params := [.i64 x]} _
  rw [Wasm.wp_localGet_cons]
  change Wasm.wp _ [.ret] _ s {params := [.i64 x], values := [.i64 x]} _
  rw [Wasm.wp_ret_cons]
  exact ⟨rfl, rfl⟩

private theorem impossible : ¬ ConcreteExportTerminatesWith hosts.env wasm entry.toString start [.i64 7]
    (RefinedReturnPost {} sourceValue .uint64 []) := by
  rintro ⟨i, exported, N, runs⟩
  have idx : i = 0 := Option.some.inj (exported.symm.trans (show wasm.findExport entry.toString = some 0 from rfl))
  subst i
  obtain ⟨M, identity⟩ := identityRun start 7
  obtain ⟨vs, st, ran, _, _, _, clear, _, _⟩ := runs (max N M) (Nat.le_max_left ..)
  obtain ⟨_, _, exactRun, rfl, rfl⟩ := identity (max N M) (Nat.le_max_right ..)
  rw [exactRun] at ran
  cases ran
  contradiction

/-- Source admission, successful compilation, and the complete zero-byte
execution budget coexist with a violation of the failure-clear return postcondition. -/
theorem identityCounterexample :
    ∃ (program : Fir.LeanIR.ImpureProgram) (entry : Name) (decl : LCNF.Decl .impure)
      (body : LCNF.Code .impure) (env : Env) (symbolic : Fir.Wasm.Module)
      (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (start : Wasm.Store Host),
      UnifiedProgram program entry ∧
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      program.findDecl? entry = some decl ∧ decl.value = .code body ∧
      effectiveDeclarationResultKind? decl = some .uint64 ∧
      bindParams decl.params #[.scalar (.uint64 7)] = .ok env ∧
      start.host.externals = unifiedProvider ∧
      ConcreteRuntimeRel start.host.runtime (initialWitness #[] #[]) {} ∧
      FirBlueprint.Targets.CoreFragment.AllObjectFields {} ∧
      ClosureTablesAgree start (initialWitness #[] #[]) ∧
      start.host.runtime.heap.AddressSpaceBudget 0 ∧
      PhysicalValueRel (initialWitness #[] #[]) .uint64 (.i64 7) (.scalar (.uint64 7)) ∧
      UnifiedExecutionBudget program [] {} env body {} (.returned (.scalar (.uint64 7))) 0 ∧
      ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString start [.i64 7]
        (RefinedReturnPost {} (.scalar (.uint64 7)) .uint64 []) := by
  obtain ⟨lookup, code, result, bound⟩ := entryBound
  obtain ⟨provider, related, fields, tables, budget, argument, execution⟩ := prerequisites
  exact ⟨program, entry, decl, body, _, symbolic, target, hosts, start, admitted,
    lowered, valid, adapted, resolved, lookup, code, result, bound, provider, related,
    fields, tables, budget, argument, execution, impossible⟩

end FirBlueprint.Targets.UnifiedFragment.InitialFailure
