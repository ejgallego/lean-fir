import FirBlueprint.Targets.ExternalSiteRows

/-! Two advancing source transitions determine a response. Staging alone need not do so. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

def Responds (impl : ExternalImpl) (s : MachineState) (xs : Array (LCNF.Arg .impure))
    (callee : LCNF.Decl .impure) : Prop :=
  ∃ vs response, evalArgs s.env xs = .ok vs ∧
    impl.call (declarationExternalRequest callee vs) s.runtime = .ok response

def Advances (impl : ExternalImpl) (s : MachineState) : Prop :=
  ∃ stage resumed, executeStep impl s = .next stage ∧ executeStep impl stage = .next resumed

def staged (s : MachineState) (decl : LCNF.LetDecl .impure)
    (tail : LCNF.Code .impure) (name : Name) (vs : Array Value) : MachineState :=
  { pushBindFrame s decl tail with control := .invokeName name vs }

theorem stage (control : s.control = .code (.let decl tail))
    (fap : decl.value = .fap name xs) {vs : Array Value}
    (read : evalArgs s.env xs = .ok vs) :
    executeStep impl s = .next (staged s decl tail name vs) := by
  simp [executeStep,coreStep,control,evalLetValue,fap,read,staged,pushBindFrame]

theorem request {vs : Array Value}
    (control : s.control = .invokeName name vs)
    (found : s.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : vs.isEmpty = false)
    (arity : vs.size = callee.params.size) :
    ∃ waiting, coreStep s = .external (declarationExternalRequest callee vs) waiting ∧
      waiting.runtime = s.runtime := by
  have named : callee.name = name := by
    simpa [Fir.LeanIR.Program.findDecl?] using (Array.find?_eq_some_iff_getElem.mp found).1
  obtain ⟨env,bind⟩ := bindParams_exists_of_size_eq _ _ arity.symm
  obtain ⟨_,external⟩ := ext
  simp [coreStep,control,nonempty,invokeDecl,found,← arity,bind,external,
    declarationExternalRequest,named]

theorem Rows.request (r : Rows ctx decl name xs callee)
    (p : s.program = ctx.program) (nonempty : xs.isEmpty = false) {vs : Array Value}
    (read : evalArgs s.env xs = .ok vs) (tail : LCNF.Code .impure) :
    ∃ waiting, coreStep (staged s decl tail name vs) =
      .external (declarationExternalRequest callee vs) waiting ∧ waiting.runtime = s.runtime := by
  have size := evalArgs_size_of_ok read
  apply ExternalSite.request (s := staged s decl tail name vs) rfl _ r.ext _
    (size.trans r.arity)
  · change s.program.findDecl? name = _
    rw [p, r.found]
  · simpa [Array.isEmpty,size] using nonempty

theorem Rows.advances_iff (r : Rows ctx decl name xs callee)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false) :
    Advances impl s ↔ Responds impl s xs callee := by
  constructor
  · rintro ⟨mid,last,h,k⟩
    cases read : evalArgs s.env xs with
    | error err => simp [executeStep,coreStep,control,evalLetValue,r.fap,read,fail] at h
    | ok vs =>
      cases ExecResult.next.inj (h.symm.trans (stage control r.fap read))
      obtain ⟨waiting,reached,runtime⟩ := r.request p nonempty read tail
      cases called : impl.call (declarationExternalRequest callee vs) s.runtime with
      | error => simp [executeStep,reached,runtime,called] at k
      | ok response => exact ⟨_,_,read,called⟩
  · rintro ⟨vs,response,read,called⟩
    obtain ⟨waiting,reached,runtime⟩ := r.request p nonempty read tail
    exact ⟨_,_,stage control r.fap read, show executeStep impl _ =
      .next (resumeExternal (declarationExternalRequest callee vs) waiting response)
      by simp [executeStep,reached,runtime,called]⟩

theorem Rows.returning (r : Rows ctx decl name xs callee)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false)
    (run : ExecEvaluates impl s obs) (returned : obs.outcome = .returned v) :
    Responds impl s xs callee := by
  obtain ⟨_,_,steps,done⟩ := run
  cases read : evalArgs s.env xs with
  | error e =>
    have bad : executeStep impl s = .done (observe s (.fault e)) := by
      simp [executeStep,coreStep,control,evalLetValue,r.fap,read,fail]
    cases steps with
    | refl => cases ExecResult.done.inj (done.symm.trans bad); contradiction
    | step h => rw [bad] at h; contradiction
  | ok vs =>
    have first := stage (impl := impl) control r.fap read
    cases steps with
    | refl => rw [first] at done; contradiction
    | step h rest =>
      cases ExecResult.next.inj (h.symm.trans first)
      obtain ⟨waiting,reached,runtime⟩ := r.request p nonempty read tail
      cases called : impl.call (declarationExternalRequest callee vs) s.runtime with
      | ok response => exact ⟨_,_,read,called⟩
      | error e =>
        have bad : executeStep impl (staged s decl tail name vs) = .done (observe waiting (.fault e)) := by
          simp [executeStep,reached,runtime,called]
        cases rest with
        | refl => cases ExecResult.done.inj (done.symm.trans bad); contradiction
        | step k => rw [bad] at k; contradiction

end FirBlueprint.Targets.ExternalSite

/-! Compute the remaining ABI tests directly from the source program and production context. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

structure Profile where
  raw : Array AbiKind
  emitted : Array AbiKind
  params : Array AbiKind
  declared : AbiKind
  result : AbiKind

def Profile.directional (p : Profile) : Bool :=
  p.raw == p.emitted && kindsRefine p.raw p.params && p.declared == p.result

def Profile.exactObject (p : Profile) : Bool :=
  p.directional && p.params == p.raw && p.result == .tobject

def profile? (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) : Option Profile := do
  let .fap name xs := decl.value | none
  let callee ← ctx.program.findDecl? name
  let .extern _ := callee.value | none
  let (_,raw) ← (compileArgs ctx xs).toOption
  let (_,emitted) ← (compileDeclarationArguments ctx callee xs).toOption
  let sig ← (ExternalTypes.signature {params := callee.params.map (·.type), result := callee.type}).toOption
  let declared ← (letValueKind decl).toOption
  let result ← sig.results[0]?
  return {raw, emitted, params := sig.params, declared, result}

def Rows.profile (r : Rows ctx decl name xs callee) : Profile :=
  ⟨r.raw,r.emitted,r.params,r.declared,r.result⟩

theorem Rows.computed (r : Rows ctx decl name xs callee) :
    profile? ctx decl = some r.profile := by
  obtain ⟨_,ext⟩ := r.ext
  simp [profile?,r.fap,r.found,ext,r.rawCompiled,r.emittedCompiled,r.sig,r.annotation,Rows.profile,Except.toOption]

def Shaped (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
    (impl : ExternalImpl) (s : MachineState) : Prop :=
  ∃ after v, Nonempty (ExternalCallShape ctx impl s.runtime s.env decl after v)

theorem Rows.unique (r : Rows ctx decl name xs callee)
    {rt after : RuntimeState} {env : Env} {val : Value}
    (call : ExternalCallShape ctx impl rt env decl after val) :
    call.name = name ∧ call.args = xs ∧ call.declaration = callee ∧
    r.raw = call.argumentKinds ∧ r.emitted = call.argumentKinds ∧
    r.params = call.parameterKinds ∧ r.declared = call.resultKind ∧ r.result = call.resultKind := by
  obtain ⟨named,args⟩ := LCNF.LetValue.fap.inj (call.valueEq.symm.trans r.fap)
  have read := call.declarationFound
  rw [named] at read
  have same := Option.some.inj (read.symm.trans r.found)
  have raw := call.argumentsCompiled
  have emitted := call.declarationArgumentsCompiled
  have sig := call.parameterSignature
  rw [args] at raw
  rw [args,same] at emitted
  rw [same] at sig
  have signatures := Except.ok.inj (r.sig.symm.trans sig)
  exact ⟨named,args,same,congrArg Prod.snd (Except.ok.inj (r.rawCompiled.symm.trans raw)),
    congrArg Prod.snd (Except.ok.inj (r.emittedCompiled.symm.trans emitted)),
    congrArg Signature.params signatures,Except.ok.inj (r.annotation.symm.trans call.valueKind),
    congrArg Prod.snd (Except.ok.inj (r.written.symm.trans call.resultCompiled))⟩

theorem Rows.shape (r : Rows ctx decl name xs callee)
    (nonempty : xs.isEmpty = false) (response : Responds impl s xs callee)
    (ok : r.profile.directional = true) :
    Shaped ctx decl impl s := by
  obtain ⟨values,res,read,called⟩ := response
  simp only [Profile.directional,Rows.profile,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨same,ref⟩,result⟩ := ok
  have emitted := r.emittedCompiled
  rw [← same] at emitted
  have ann := r.annotation
  rw [result] at ann
  exact ⟨_,_,⟨⟨name,xs,_,_,_,_,ref,values,callee,_,res,r.fap,nonempty,r.found,r.ext,ann,
    r.rawCompiled,emitted,read,r.sig,r.written,called,rfl,rfl⟩⟩⟩

theorem Rows.shape_iff (r : Rows ctx decl name xs callee)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false) :
    Shaped ctx decl impl s ↔ Advances impl s ∧ r.profile.directional = true := by
  rw [r.advances_iff p control nonempty]
  refine ⟨?_,fun h => r.shape nonempty h.1 h.2⟩
  rintro ⟨_,_,⟨call⟩⟩
  obtain ⟨_,args,foreign,raw,emitted,params,ann,result⟩ := r.unique call
  refine ⟨⟨call.semanticArgs,call.response,args ▸ call.argumentsEvaluated,?_⟩,?_⟩
  · rw [← foreign]
    exact call.semanticCalled
  · simp [Rows.profile,Profile.directional,raw,emitted,params,ann,result,call.argumentsRefine]

end FirBlueprint.Targets.ExternalSite

/-! At a wide external signature ordinary compiler compatibility is already directional. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

def wide (kind : AbiKind) : Bool :=
  kind != .object && kind != .tagged && kind != .erased

theorem directional {kind actual : AbiKind} (h : wide kind = true)
    (compatible : actual.leanCompatible kind = true) : actual.refines kind = true := by
  cases kind <;> cases actual <;> first | rfl | contradiction

theorem agree {locals : LocalKinds} {ps : List (LCNF.Param .impure)}
    {args : List (LCNF.Arg .impure)} {expected raw emitted : List AbiKind}
    (lanes : DeclarationArgumentsSupported program locals callee ps args expected raw emitted)
    (ok : expected.all wide = true) :
    raw = emitted ∧
    (raw.zip expected).all (fun pair => pair.fst.refines pair.snd) = true := by
  induction lanes with
  | nil => exact ⟨rfl,rfl⟩
  | erased _ _ erased _ _ _ =>
    rw [erased, List.all_cons] at ok
    contradiction
  | value _ _ _ compat _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. ▸ ok)
    obtain ⟨same,ref⟩ := ih tail
    exact ⟨by rw [same],by simp [directional head compat,ref]⟩

theorem Rows.ofWide (r : Rows ctx decl name xs callee)
    (ok : r.params.toList.all wide = true) (result : r.result = .tobject) :
    r.profile.directional = true := by
  obtain ⟨same,ref⟩ := agree r.lanes ok
  have eq : r.raw = r.emitted := by simpa using congrArg List.toArray same
  have len : r.raw.size = r.params.size := by simpa [← eq] using r.lanes.normalizedLength
  have ty := r.refines
  rw [result] at ty
  have ann : r.declared = .tobject := by
    cases h : r.declared <;> rw [h] at ty <;> contradiction
  simp only [Profile.directional,Rows.profile,kindsRefine,← Array.all_toList,Array.toList_zip,
    len,ref,ann,result,beq_iff_eq,Bool.and_eq_true]
  simp [eq]

theorem Rows.canonical (r : Rows ctx decl name xs callee) {params : Array AbiKind}
    (sig : ExternalTypes.signature {params := callee.params.map (·.type), result := callee.type} =
      .ok {params, results := #[.tobject]})
    (ok : params.toList.all wide = true) :
    r.params = params ∧ r.result = .tobject ∧ r.profile.directional = true := by
  have same := Except.ok.inj (r.sig.symm.trans sig)
  have ps := congrArg Signature.params same
  have result : r.result = .tobject := by simpa using congrArg Signature.results same
  exact ⟨ps,result,r.ofWide (by rw [show r.params = params from ps]; exact ok) result⟩

end FirBlueprint.Targets.ExternalSite
