import FirTalos.HostedClosureSelection
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-!
# From the caller to static rows of the hosted dispatcher

All matcher indices, host contracts and candidate bodies are recovered
from successful adaptation and host resolution at the current call site.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}
  {site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before}
  {kinds : Array AbiKind}


open private compilerClosureCandidate_static from FirTalos.ConcreteReuseCapacityCacheCorrectness

variable {spell : Name → String} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

abbrev StaticCandidate (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels : LabelContext) (target : AdaptedModule)
    (hosts : FirTalos.Concrete.ResolvedHosts) (x : FVarId) :=
  ClosureCandidateAdapterCase source fn labels target.wasmModule hosts.spec x

private theorem adaptedRows
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    {actual : LabelContext} {final : List Fir.Wasm.Instruction} {rows : List ClosureBranch}
    (generated : ∀ b ∈ rows, ∃ f arity fixed,
      b.1 = [.localGet x,.call (.runtime (.closureMatches f arity fixed))] ∧
      programLabelIndependent b.2 = true)
    (emitted : instructions source fn actual (compileClosureCandidateChainFrom final rows) = .ok program) :
    ∃ candidates : List (StaticCandidate source fn labels target hosts x),
      rows = candidates.map (·.source) := by
  induction rows generalizing actual program with
  | nil => exact ⟨[],rfl⟩
  | cons b rows ih =>
    obtain ⟨f,arity,fixed,matcher,flat⟩ := generated b (by simp)
    change instructions source fn actual
      (b.1 ++ [.ifElse b.2 (compileClosureCandidateChainFrom final rows)]) = .ok program at emitted
    obtain ⟨test,_,testRow,branch,_⟩ := instructions_append_eq_ok emitted
    rw [matcher] at testRow
    change instructions source fn actual
      ([.localGet x] ++ [.call (.runtime (.closureMatches f arity fixed))]) = .ok test at testRow
    obtain ⟨_,id,_,index,_⟩ := instructions_append_call_eq testRow
    obtain ⟨imp,imported,_,params,results⟩ :=
      resolved_call adapted resolved index (hf := closureMatchesFn f arity fixed) rfl
    have bound := (List.getElem?_eq_some_iff.mp imported).1
    have resolvedMatcher : hosts.spec.contracts[id]? = some (closureMatchesContract f arity fixed) := by
      obtain ⟨si,found,key⟩ := runtimeImport_at_of_callIndex index
      obtain ⟨host,placed,picked,_⟩ := resolveHosts_runtime_at resolved found key
      have call : closureMatchesFn f arity fixed = host.function := Option.some.inj picked
      change (hosts.hosts.map (·.contract))[id]? = some (closureMatchesContract f arity fixed)
      rw [List.getElem?_map,placed,Option.map_some]
      unfold FirTalos.Concrete.ResolvedHost.contract
      rw [← call]
      rfl
    cases body : instructions source fn (none :: actual) b.2 with
    | error => simp [instructions,instruction,body,Bind.bind,Except.bind] at branch
    | ok code =>
      cases rest : instructions source fn (none :: actual) (compileClosureCandidateChainFrom final rows) with
      | error => simp [instructions,instruction,body,rest,Bind.bind,Except.bind] at branch
      | ok suffix =>
        obtain ⟨cs,eq⟩ := ih (fun c h => generated c (by simp [h])) rest
        have codeAt : instructions source fn labels b.2 = .ok code :=
          (instructions_eq_of_labelIndependent flat labels (none :: actual)).trans body
        refine ⟨⟨b,code,f,arity,fixed,id,imp,matcher,codeAt,flat,index,imported,bound,
          resolvedMatcher,params,results⟩ :: cs,?_⟩
        simp only [List.map_cons,← eq]

theorem ClosureSite.argCode_flat (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) : programLabelIndependent site.argCode = true := by
  rw [(compileArgs_shape site.compiled).1]
  simp only [programLabelIndependent,Array.toList_map,List.all_eq_true]
  intro i h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  cases a <;> first | contradiction | rfl

/-- The fallback of the site has the same target code at every label depth. -/
theorem ClosureSite.adaptedFallback (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) :
    ∃ fallback, ∀ labels, instructions source fn labels site.fallback = .ok fallback :=
  closureFallback_adapted (compileClosureFallback_labelIndependent site.argCode_flat _ _ _ _ _)
    site.adaptedBranches

theorem ClosureSite.staticRows (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts) :
    ∃ candidates : List (StaticCandidate source fn labels target hosts x),
      site.branches = candidates.map (·.source) := by
  exact adaptedRows adapted resolved
    (fun _ h => compilerClosureCandidate_static (targets :=
      ctx.closureCandidates?.getD ctx.program.decls) (program := ctx.program)
      (declId := d.fvarId) (argumentKinds := site.argKinds) (resultKind := site.resultKind) site.argCode_flat h)
    site.adaptedBranches

/-- Match the first source hit against the corresponding physical row.
Every preceding matcher has a distinct key, even when its arity agrees. -/
theorem ClosureTransfer.selectedRows (t : ClosureTransfer site mod next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    {body : List Fir.Wasm.Instruction}
    (chosen : ∃ pre post, site.branches = pre ++
      ([.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))],body) :: post ∧
      ∀ b ∈ pre, b.1 ≠ [.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))]) :
    ∃ (pre : List (StaticCandidate source fn labels target hosts x))
      (row : StaticCandidate source fn labels target hosts x) (post : List _),
      site.branches = (pre ++ row :: post).map (·.source) ∧
      (∀ c ∈ pre, ¬ (t.f = c.function ∧ t.arity = c.arity ∧ t.fixed.size = c.fixed)) ∧
      t.f = row.function ∧ t.arity = row.arity ∧ t.fixed.size = row.fixed ∧
      instructions source fn labels body = .ok row.targetBody := by
  obtain ⟨ps,qs,layout,miss⟩ := chosen
  obtain ⟨cs,eq⟩ := site.staticRows adapted resolved
  obtain ⟨pre,rest,rfl,first,restEq⟩ := List.map_eq_append_iff.mp (eq.symm.trans layout)
  obtain ⟨row,post,rfl,head,_⟩ := List.map_eq_cons_iff.mp restEq
  have same := (congrArg Prod.fst head).symm.trans row.sourceMatcher
  simp only [List.cons.injEq,Fir.Wasm.Instruction.call.injEq,
    CallTarget.runtime.injEq,RuntimeOp.closureMatches.injEq,true_and,and_true] at same
  refine ⟨pre,row,post,eq,?_,same.1,same.2.1,same.2.2,?_⟩
  · rintro c mem ⟨f,a,k⟩
    have earlier : c.source ∈ ps := first ▸ List.mem_map_of_mem mem
    exact miss _ earlier (by rw [c.sourceMatcher,f,a,k])
  · have emitted := row.bodyAdapted
    rw [head] at emitted
    exact emitted

end FirTalos.HostedSteps
