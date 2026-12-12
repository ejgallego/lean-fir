import FirBlueprint.Targets.NumericFaultScan

/-! Lift the first unpaid binding to a physical trap at every positive nesting depth. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.Rooted

namespace FirBlueprint.Targets.NumericFault

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {after : RuntimeState}
  {st last : Wasm.Store Host} {w : RefinementWitness} {ls : Wasm.Locals}
  {m : Wasm.Module} {host : Wasm.HostEnv Host} {msg : String}
  {p q : StructuredWasmState Host} {reserve : Nat}

variable {label : String} {params : List Wasm.Value} {facts : ReuseCapacityFacts}
  {result : NumericBody.Result}

theorem traps (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject)
    (entry : LCNFEntryCondition spec source facts reserve rt env st w params)
    (uses : st.host.externals = provider)
    (pred : predict? program rt env code = some result)
    (short : wordModulus < st.host.runtime.heap.heapCursor + result.bytes) :
    ∃ stop before msg,
      first? program rt env st.host.runtime.heap.heapCursor code = some stop ∧
      before.host.runtime.heap.heapCursor = stop.cursor ∧
      before.host.runtime.trace.size = stop.completed ∧
      wordModulus < stop.cursor + stop.bytes ∧
      ∀ k, Wasm.run (k+1) target.wasmModule spec.targetFunctionIndex st params hosts.env =
        .Trap (failed before stop.error) msg := by
  have old := entry.2.cacheFrame.budget.2
  let slack := wordModulus - st.host.runtime.heap.heapCursor
  have full : st.host.runtime.heap.heapCursor + slack = wordModulus := by unfold slack; omega
  have ready := (reprice spec entry).mpr full.le
  have aligned := focus (spec.validatedCodeRoot caches ready.2)
    (spec.validatedCodeRoot_rootResult caches ready.2)
  have path := body.paid spec root agrees entry pred
  have flat := generatedDepth spec.toConcreteSupportedFunction path body.priced
  obtain ⟨stop,found,overflow,_,q,msg,prefixPath,atEnd,completed,trap⟩ :=
    reach path body.priced aligned uses full (by omega)
  rw [spec.contextProgram] at found
  refine ⟨stop,q.store,msg,found,atEnd,completed,overflow,?_⟩
  have initial := through prefixPath ⟨rfl,(Bool.and_eq_true_iff.mp flat).2⟩ trap
  intro k
  rw [Wasm.run_eq spec.notImport,spec.targetFunctionFound]
  have run : Wasm.exec (k+1) target.wasmModule st
      (spec.targetFunction.toLocals (params.take spec.targetFunction.numParams).reverse)
      spec.targetFunction.body hosts.env = .Trap (failed q.store stop.error) msg := by
    rw [← entry.1,List.take_length]
    exact initial k
  simp only [run]

/-! The predictor determines the exact success set and identifies the failing prefix on every returning source input. -/

def Boundary (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (rt : RuntimeState) (env : Env) (st : Wasm.Store Host)
    (params : List Wasm.Value) (result : NumericBody.Result) : Prop :=
  let run := fun k => Wasm.run k target.wasmModule spec.targetFunctionIndex st params hosts.env
  let cursor := st.host.runtime.heap.heapCursor
  let scan := first? program rt env cursor code
  run 0 = .OutOfFuel ∧
  (∀ k, (∃ vs last, run k = .Success vs last) ↔ 0 < k ∧ cursor + result.bytes ≤ wordModulus) ∧
  (scan = none ↔ cursor + result.bytes ≤ wordModulus) ∧
  (∀ k vs last, run k = .Success vs last → result.post spec.sourceResultKind st last vs) ∧
  (∀ stop, scan = some stop →
    wordModulus < stop.cursor + stop.bytes ∧
    ∃ before msg, before.host.runtime.heap.heapCursor = stop.cursor ∧
      before.host.runtime.trace.size = stop.completed ∧
      ∀ k, run (k+1) = .Trap (failed before stop.error) msg)

theorem boundary (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject)
    (entry : LCNFEntryCondition spec source facts reserve rt env st w params)
    (uses : st.host.externals = provider)
    (pred : predict? program rt env code = some result) :
    Boundary spec rt env st params result := by
  have path := body.paid spec root agrees entry pred
  have flat := generatedDepth spec.toConcreteSupportedFunction path body.priced
  have gas := singleDepth_run spec.notImport spec.targetFunctionFound flat st params hosts.env
  have zero := (gas 0).2
  simp only [Boundary]
  refine ⟨zero,?_⟩
  by_cases fits : st.host.runtime.heap.heapCursor + result.bytes ≤ wordModulus
  · have scan := clear body _ pred fits
    obtain ⟨idx,found,n,run⟩ := body.preserves spec caches root agrees entry pred fits
    cases Option.some.inj (spec.exported.symm.trans found)
    obtain ⟨vs,last,success,post⟩ := run (n+1) (by omega)
    rw [(gas n).1] at success
    refine ⟨?_,iff_of_true scan fits,?_,by intro stop h; rw [scan] at h; contradiction⟩
    · intro k
      cases k with
      | zero => simp [zero]
      | succ k => exact iff_of_true ⟨_,_,(gas k).1.trans success⟩ ⟨by omega,fits⟩
    · intro k values final done
      cases k with
      | zero => rw [zero] at done; contradiction
      | succ k =>
        rw [(gas k).1,success] at done
        cases done
        exact post
  · obtain ⟨stop,before,msg,scan,atEnd,completed,overflow,run⟩ :=
      traps body spec caches root entry uses pred (Nat.lt_of_not_ge fits)
    refine ⟨?_,by simp [scan,fits],?_,?_⟩
    · intro k
      cases k <;> simp [zero,run,fits]
    · intro k vs last h
      cases k <;> simp [zero,run] at h
    · intro actual h
      cases Option.some.inj (scan.symm.trans h)
      exact ⟨overflow,_,_,atEnd,completed,run⟩

theorem fromValidation (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject)
    (entry : LCNFEntryCondition spec source facts reserve rt env st w params)
    (uses : st.host.externals = provider)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    {fuel : Nat} (done : runProgram fuel validationExternals program spec.sourceDeclaration.name args rt =
      .done obs) (returned : obs.outcome = .returned v) :
    ∃ result, named? program spec.sourceDeclaration.name args rt = some result ∧
      NatFragment.advances code + 2 ≤ fuel ∧ obs = ReturnedObservation result.runtime result.value ∧
      Boundary spec rt env st params result := by
  obtain ⟨result,pred,steps,last⟩ := (body.named spec.toConcreteSupportedFunction root
    (impl := validationExternals) (fun _ _ _ => rfl) nonempty bound fuel obs).mp ⟨done,_,returned⟩
  exact ⟨_,(readEntry spec.toConcreteSupportedFunction bound).trans pred,steps,last,
    boundary body spec caches root entry uses pred⟩

end FirBlueprint.Targets.NumericFault
