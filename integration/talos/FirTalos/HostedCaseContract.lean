import FirTalos.HostedCaseDefault
import FirTalos.HostedCaseParameter
import FirTalos.HostedCaseLowering
import FirTalos.HostedReadContract
import Fir.LeanIR.InterpreterExamples

/-!
# A scalar case with a default arm at a regular hosted entry

Every UInt8 argument reaches one of the two returns. The single comparison
and both returns preserve the entire caller state. Neither successful host
replies nor a bound on the heap cursor are needed.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace Fir.Compiler.Primitives

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {cs : LCNF.Cases .impure} {info : LCNF.CtorInfo} {x y : FVarId}
  {t : ScalarType} {entries : Array Name} {decl : Spec.Decl}
  {p : LCNF.Param .impure} {ps : List (LCNF.Param .impure)} {init : TargetInit}

private theorem contract_of_scalar_termination
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (services : HostServices) (tgt : TargetOracle)
    (term : ∀ {input init},
      LegalInput mod entry (instanceSlots art.artifact) oracle
        (HeapRel (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input →
      RelatedStart (HeapRel (ClosureTables.ofModule art.artifact.symbolic)) art input init →
      ∃ n v c am, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v, [], input.rt⟩ ∧
        v.loc? = none ∧ SpecValueRel am c v ∧
        StateRel (HeapRel (ClosureTables.ofModule art.artifact.symbolic)) am
          input.rt init.state input.base init.hostAddrs ∧
        ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
          out = .terminates #[] input.rt.world ⟨⟨init.state,c⟩,init.hostAddrs⟩) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (meets_contract_iff (H := HeapRel tables) (hostedModel services) art rfl oracle tgt).mpr
  refine ⟨⟨?_, ?_, ?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b,runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_,b,runs,rfl⟩
  · intro src dst legal start out run
    obtain ⟨_,v,c,am,final,immediate,val,related,runs⟩ := term legal start
    obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
      accepted.1 legal.args legal.owned admissible
    have owned := owned_scalar_return evidence final rfl immediate
    rw [(runs out).mp run]
    refine ⟨_, source_of_owned_return legal.trace final owned, ?_, rfl, ?_⟩
    · simp [publicObservedTrace, legal.trace, Spec.publicTrace, TraceRel]
    · exact ResultRel.of_owned_return (init := dst) (out := dst.state) related.host
        (fun _ _ _ a => a) related.heap related.caches legal.caches owned val
  · intro src dst legal start _ tr w e exhausted
    obtain ⟨_,_,_,_,_,_,_,_,runs⟩ := term legal start
    cases (runs _).mp exhausted
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut

/-- From the actual export and any related start, the source and target
both terminate without calling the host. The result may come from either
branch and the address map is unchanged. -/
theorem caseDefault_behavior
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code (.cases cs))
    (alts : cs.alts.toList = [.ctorAlt info (.return x), .default (.return y)])
    (fit : constructorTagFitsUInt8 info = true) (tag : info.isRef = false)
    (params : decl.params.toList = p :: ps) (which : cs.discr = p.fvarId)
    (type : ImpureType.ofExpr? p.type = some (.scalar .uint8))
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (services : HostServices) (tgt : TargetOracle)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle (HeapRel tables)
      HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init) :
    ∃ v c am, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 4 = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .terminates #[] input.rt.world ⟨⟨init.state,c⟩,init.hostAddrs⟩ := by
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.1 legal.args legal.owned admissible
  obtain ⟨world,am,related,args⟩ := start
  obtain ⟨d,lookup,inputs⟩ := legal.args.params
  rw [found] at lookup
  cases lookup
  obtain ⟨ty,result,entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [repr] at result
  cases result
  have unique := checkedModule_declarationParams_nodup accepted.start.1 found
  have lower := caseDefault_lowered alts art accepted found regular isCode fit
    (fun row => caseDefault_mode (mod := mod) params which type unique row)
  obtain ⟨⟨value,discr⟩,mode⟩ := caseDefault_discriminator (t := t) (mod := mod)
    (input := input) params which type unique inputs lower
  obtain ⟨order,compiled⟩ := regular_lower unique isCode lower
  obtain ⟨image⟩ := entry_locals (ty := .scalar t) order unique inputs args translated
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
    simp [prog, bind, Except.bind, pure, Except.pure] at translated
    subst f
    obtain ⟨v,c,final,immediate,val,terminal⟩ := caseDefault_run (time := 0) (t := t)
      (target := art.artifact.adapted) (hosts := hosts)
      (initial := entryFrame (entryStore art.artifact init (services.externals tgt)) _ init)
      (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
      (store := entryStore art.artifact init (services.externals tgt))
      (cache := fun _ => init.state.caches) (trap := services.trap tgt)
      alts fit tag mode discr evidence entered rfl compiled prog image rfl rfl
    refine ⟨v,c,am,final,immediate,val,related,?_⟩
    intro out
    rw [hostedModel.behaves_empty services tgt art resolved empty,
      localBehaves_iff_terminal resolved selected terminal]
    have fresh : (entryStore art.artifact init (services.externals tgt)).host.runtime.trace = #[] := rfl
    simp [filterMapEvents, keepHost, fresh]
    simp [entryStore, world]

/-- All legal inputs to the accepted regular scalar entry satisfy the
hosted contract. The first parameter can be any UInt8. The default arm
handles every value other than the explicit constructor tag. -/
theorem caseDefault_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code (.cases cs))
    (alts : cs.alts.toList = [.ctorAlt info (.return x), .default (.return y)])
    (fit : constructorTagFitsUInt8 info = true) (tag : info.isRef = false)
    (params : decl.params.toList = p :: ps) (which : cs.discr = p.fvarId)
    (type : ImpureType.ofExpr? p.type = some (.scalar .uint8))
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  apply contract_of_scalar_termination art accepted admissible services tgt
  intro input init legal start
  exact ⟨4, caseDefault_behavior art accepted admissible found regular isCode alts fit tag
    params which type repr resolved empty services tgt legal start⟩

/-- Modules can mix literal chains and scalar branches. Both case bodies
are direct returns. The first parameter is the UInt8 discriminator. -/
inductive ScalarCaseDecl (d : Spec.Decl) : Prop where
  | chain {body n} (nonempty : d.params.isEmpty = false) (code : d.value = .code body) (chain : ScalarBody body n)
  | branch {cs : LCNF.Cases .impure} {info : LCNF.CtorInfo} {x y : FVarId}
      {p : LCNF.Param .impure} {ps : List (LCNF.Param .impure)}
      (code : d.value = .code (.cases cs))
      (alts : cs.alts.toList = [.ctorAlt info (.return x), .default (.return y)])
      (fit : constructorTagFitsUInt8 info = true) (tag : info.isRef = false)
      (params : d.params.toList = p :: ps) (which : cs.discr = p.fvarId)
      (type : ImpureType.ofExpr? p.type = some (.scalar .uint8))

def ScalarCaseProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls, ScalarCaseDecl d

theorem ScalarCaseProgram.importFree {program : ImpureProgram}
    (fragment : ScalarCaseProgram program) : ImportFreeProgram program := by
  intro d mem
  cases fragment d mem with
  | chain nonempty code chain => exact chain.importFree nonempty code
  | @branch cs info x y p ps code alts fit tag params which type =>
    refine ⟨by cases h : d.params with | mk xs => simp [h] at params; simp [params], _, code, ?_, ?_⟩
    · have eq : cs.alts = #[.ctorAlt info (.return x), .default (.return y)] :=
        Array.toList_inj.mp alts
      rw [collectCachedCallsCode, eq]
      change collectCachedCallsAlt (collectCachedCallsAlt #[] (.ctorAlt info (.return x)))
        (.default (.return y)) = #[]
      simp only [collectCachedCallsAlt, collectCachedCallsCode_return]
    · intro m fn unique lowered
      have mode := caseDefault_mode (mod := m) params which type unique lowered
      obtain ⟨_, compiled⟩ := regular_lower (mod := m) unique code lowered
      rw [caseDefault_compiled alts mode fit compiled]
      constructor
      · intro acc
        simp [collectRuntimeOpsFrom.collectInstruction]
      · simp [Instruction.applyCountCode, Instruction.applyCount]

/-- The whole-module grammar supplies the empty initializers and host
resolution, including for modules that mix both kinds of declaration. -/
theorem ScalarCaseProgram.meetsContract (fragment : ScalarCaseProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (repr : ImpureType.ofExpr? decl.type = some (.scalar t))
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  obtain ⟨_,empty,resolved⟩ := fragment.importFree.compiled art accepted
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  cases fragment decl mem with
  | branch code alts fit tag params which type =>
    exact caseDefault_meetsContract art accepted admissible found regular code alts fit tag
      params which type repr resolved empty services tgt
  | @chain body n _ code chain =>
    apply contract_of_scalar_termination art accepted admissible services tgt
    intro input init legal start
    obtain ⟨v,c,am,final,immediate,val,related,runs⟩ :=
      direct_behavior art accepted admissible found regular code chain repr resolved
        (services.externals tgt) (services.trap tgt) (services.observe tgt) legal start
    refine ⟨_,v,c,am,final,immediate,val,related,?_⟩
    intro out
    exact (hostedModel.behaves_empty services tgt art resolved empty init out).trans (runs out)

end FirTalos.HostedSteps

namespace FirTalos.ScalarCaseProbe

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.InterpreterExamples
open FirTalos.Concrete

private def program : ImpureProgram :=
  { decls := #[
      decl `choose #[param c u8Type, param x u64Type, param y u64Type] u64Type
        (.code (.cases (.mk ``Bool u64Type c #[
          .ctorAlt falseInfo (.return x), .default (.return y)]))),
      decl `identity #[param z u64Type] u64Type (.code (.return z))] }

private def sourceMatches (u : UInt8) (expected : UInt64) : Bool :=
  let m := Spec.Module.ofProgram program
  let args : Array (Spec.Value .bits32) :=
    #[.scalar (.uint8 u), .scalar (.uint64 37), .scalar (.uint64 91)]
  match Spec.atTime m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "no calls")
      (Spec.start m `choose args) 4 with
  | .inr ⟨.ret (.scalar (.uint64 result)), [], rt⟩ =>
    result == expected && rt.trace.isEmpty && rt.world == 0
  | _ => false

private def targetMatches (a : HostedArtifact) (u : UInt8) (expected : UInt64) : Bool :=
  let wm := a.adapted.wasmModule
  match wm.findExport (Fir.Wasm.Symbol.spelling `choose), FirTalos.Concrete.resolveHosts a.symbolic with
  | some i, .ok hosts =>
    let store := initialStore a.symbolic wm rejectExternalImpl
    -- Wasm.run takes the operand stack with the final argument on top.
    let params : List Wasm.Value := [.i32 u.toUInt32, .i64 37, .i64 91]
    match Wasm.run 50 wm i store params.reverse hosts.env with
    | .Success [.i64 result] final =>
      result == expected && final.host.runtime.trace.isEmpty && final.host.runtime.world == 0
    | _ => false
  | _, _ => false

#guard (Spec.checkTier1Ownership .bits32 (Spec.Module.ofProgram program) `choose).isOk
#guard Fir.Wasm.supportedProgram program
#guard match hostedBackend.compile program #[`choose, `identity] with
  | .error _ => false
  | .ok a => a.symbolic.imports.isEmpty && a.symbolic.initializers.isEmpty &&
    (List.range 256).all fun n =>
      let expected := if n == 0 then 37 else 91
      sourceMatches n.toUInt8 expected && targetMatches a n.toUInt8 expected

end FirTalos.ScalarCaseProbe
