import FirBlueprint.Targets.NumericBodyStep

/-! Any actual return determines all successful primitive reads, including those of discarded results. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

theorem Producer.complete (valid : Valid ctx (.let decl tail))
    (head : Producer ctx.program decl) (h : Agrees impl)
    (run : ExecEvaluates impl (sourceCodeState ctx rt env (.let decl tail)) obs)
    (returned : obs.outcome = .returned v) :
    (one? ctx.program rt env decl).isSome := by
  cases head with
  | lit op => simp [one?,op]
  | @call name xs callee params op num nonempty found ext sig kinds =>
    let s := sourceCodeState ctx rt env (.let decl tail)
    obtain ⟨r⟩ := reconstruct valid op found ext (by simp [nonempty])
    obtain ⟨vs,res,read,called⟩ := r.returning (s := s) rfl rfl nonempty run returned
    have named : Numeric (declarationExternalRequest callee vs).name := by
      change Numeric callee.name
      rw [r.named]
      exact num
    rw [h _ _ named] at called
    have steps := (r.advances_iff (s := s) (impl := validationExternals) (tail := tail) rfl rfl
      nonempty).mpr ⟨_,_,read,called⟩
    obtain ⟨answer,measured⟩ := Option.isSome_iff_exists.mp
      ((r.checked num (s := s) (tail := tail) rfl rfl nonempty).1.mp steps)
    change evalArgs env xs = _ at read
    simp [measure?,s,sourceCodeState,op,found,read,Except.toOption] at measured
    simp [one?,op,found,read,Except.toOption,measured]

theorem suffix (path : ExecSteps impl n s t) (run : ExecEvaluates impl s obs) :
    ExecEvaluates impl t obs := by
  induction path with
  | refl => exact run
  | step h _ ih =>
    obtain ⟨_,_,steps,done⟩ := run
    cases steps with
    | refl => rw [h] at done; contradiction
    | step k rest =>
      cases ExecResult.next.inj (h.symm.trans k)
      exact ih ⟨_,_,rest,done⟩

theorem Body.complete (body : Body ctx.program code) (valid : Valid ctx code)
    (h : Agrees impl) (run : ExecEvaluates impl (sourceCodeState ctx rt env code) obs)
    (returned : obs.outcome = .returned v) :
    (predict? ctx.program rt env code).isSome := by
  induction body generalizing rt env with
  | @ret id =>
    cases read : lookup env id with
    | some => simp [predict?,read]
    | none =>
      let s := sourceCodeState ctx rt env (.return id)
      have bad : executeStep impl s = .done (observe s (.fault (.unknownVar id))) := by
        simp [executeStep,coreStep,s,sourceCodeState,lookupValue,read,fail]
      obtain ⟨_,_,steps,done⟩ := run
      cases steps with
      | refl => cases ExecResult.done.inj (done.symm.trans bad); contradiction
      | step k => rw [bad] at k; contradiction
  | cons head _ ih =>
    obtain ⟨first,eq⟩ := Option.isSome_iff_exists.mp (head.complete valid h run returned)
    obtain ⟨later,_,⟨_,_,path⟩,_⟩ := head.ready valid h eq
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (ih later (suffix path run))
    simp [predict?,eq,ok]

end FirBlueprint.Targets.NumericBody

/-! Every prediction gives the exact raw run and, at a typed environment, the complete paid derivation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

open private executeStep_source_return from FirTalos.Correctness.Program

theorem append {last : MachineState} {k : Nat}
    (xs : ExecSteps impl n s t) (ys : ExecSteps impl k t last) :
    ExecSteps impl (k+n) s last := by
  induction xs with
  | refl => exact ys
  | step h _ ih => exact .step h (ih ys)

theorem Body.sound (body : Body ctx.program code) (valid : Valid ctx code)
    (h : Agrees impl) {result : Result} (success : predict? ctx.program rt env code = some result) :
    (∃ last, ExecSteps impl (NatFragment.advances code) (sourceCodeState ctx rt env code) last ∧
        executeStep impl last = .done (ReturnedObservation result.runtime result.value)) ∧
    (Typed ctx env → Rooted.PaidBody ctx impl .tobject rt env code
      result.runtime result.value (NatFragment.advances code) result.bytes) := by
  induction body generalizing rt env result with
  | @ret id =>
    cases read : lookup env id with
    | none => simp [predict?,read] at success
    | some val =>
      simp [predict?,read] at success
      subst result
      obtain ⟨_,_,_,_,focus,agrees,_⟩ := valid
      obtain ⟨actual,found,compatible⟩ := focus.return_eq
      have compiled := agrees found
      have refined := directional (kind := .tobject) rfl compatible
      refine ⟨⟨_,.step (executeStep_source_return impl ctx rt env id val read) (.refl _),rfl⟩,?_⟩
      intro typed
      exact .ret read compiled compatible ((typed compiled read).ofRefines refined)
  | @cons decl tail head _ ih =>
    cases eq : one? ctx.program rt env decl with
    | none => simp [predict?,eq] at success
    | some first =>
      cases ok : predict? ctx.program first.runtime (bind env decl.fvarId first.value) tail with
      | none => simp [predict?,eq,ok] at success
      | some rest =>
        simp [predict?,eq,ok] at success
        subst result
        obtain ⟨later,extend,⟨_,count,path⟩,paid⟩ := head.ready valid h eq
        obtain ⟨⟨last,steps,done⟩,derivation⟩ := ih later ok
        exact ⟨⟨last,by rw [count]; exact append path steps,done⟩,
          fun ty => paid _ _ _ (derivation (extend ty))⟩

theorem Body.raw_iff (body : Body ctx.program code) (valid : Valid ctx code)
    (h : Agrees impl) (fuel : Nat) (obs : Observation) :
    (run fuel impl (sourceCodeState ctx rt env code) = .done obs ∧ ∃ val, obs.outcome = .returned val) ↔
      ∃ result, predict? ctx.program rt env code = some result ∧
        NatFragment.advances code + 1 ≤ fuel ∧ obs = ReturnedObservation result.runtime result.value := by
  constructor
  · rintro ⟨done,val,returned⟩
    obtain ⟨result,eq⟩ := Option.isSome_iff_exists.mp
      (body.complete valid h (run_done_sound _ _ _ _ done) returned)
    obtain ⟨last,steps,terminal⟩ := (body.sound valid h eq).1
    exact ⟨result,eq,(SourceFuel.result_iff steps terminal).mp done⟩
  · rintro ⟨result,eq,count,rfl⟩
    obtain ⟨last,steps,terminal⟩ := (body.sound valid h eq).1
    exact ⟨(SourceFuel.result_iff steps terminal).mpr ⟨count,rfl⟩,result.value,rfl⟩

end FirBlueprint.Targets.NumericBody
