import Batteries.Tactic.OpenPrivate
import Fir.Compiler.CacheArity
import FirTalos.HostedProtocolColdFits
import FirTalos.HostedNullaryContract

/-!
# Regular public entries through export routing and tail elimination

An uncached entry retains its own body when other exports acquire lazy
guards. Run the general simulation at that original row in the routed
module. Calls from it can still enter the guarded rows, so the proof
uses the routed call and return cases. The protocol transfer restores
the actual public execution after direct self calls become loops.
-/

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

open private routed_artN_facts routed_artN_protocolBehaves_iff routed_artN_cacheRows
  routed_artN_instanceImage routed_openStepObligations lowered_function_in_m
  from FirTalos.HostedProtocolCold
open private lowerWithClosureTargetFilter_fields from FirTalos.HostedGeneralInternalFallback

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
  {reuse : FirTalos.Concrete.Hosting}

/-- Locate the exact lowered row and its translation at the public index
prior to tail elimination. No other export is required to be uncached. -/
private theorem regular_row
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result} {mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (order : Reordered art m n r)
    (adapted : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry)
    (uncached : entry ∉ cachedDeclarationNames mod.program)
    (found : mod.program.findDecl? entry = some decl)
    (code : decl.value = .code body) :
    ∃ sym ∈ n.functions, ∃ f,
      lowerDeclWithClosureCandidates mod.program (cachedDeclarationNames mod.program)
        none decl = .ok (some sym) ∧
      FirTalos.function n sym = .ok f ∧
      mid.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f := by
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have name : decl.name = entry := by
    simpa [Program.findDecl?] using Array.find?_some found
  obtain ⟨i, sym, atM, index, named, lowered⟩ :=
    lowered_function_in_m (accepted_start accepted).1 order.lowered order.valid mem code
  rw [name, order.found] at index
  cases Option.some.inj index
  have bound := (Array.getElem?_eq_some_iff.mp atM).1
  have eq := Option.some.inj
    ((Array.getElem?_eq_some_getElem! _ _ bound).symm.trans atM)
  have slots := (lowerWithClosureTargetFilter_fields
    (closureTargets? := none) order.lowered).2
  have orig : (plan m entries).row art.exportSymbol.sourceIndex =
      .original art.exportSymbol.sourceIndex :=
    plan_unchanged bound (.inl (by rwa [eq, named, name, slots]))
  have img := (route_image order.valid order.routed).1
  have boundN := Nat.lt_of_lt_of_le bound img.stable.size
  have same : n.functions[art.exportSymbol.sourceIndex]! = sym := by
    have h := img.row _ boundN
    rw [orig] at h
    have nname : n.functions[art.exportSymbol.sourceIndex]!.name = sym.name := by
      rw [img.stable.names _ bound, eq]
    rw [h]
    dsimp only [Row.symbolic]
    rw [eq]
    cases sym
    simpa using nname
  obtain ⟨f, selected, translated⟩ := (Tables.of_adapt adapted).atIndex boundN
  rw [same] at translated
  exact ⟨sym, Array.mem_of_getElem? ((Array.getElem?_eq_some_getElem! _ _ boundN).trans
    (congrArg some same)), f, lowered, translated, selected⟩

/-- Prepare the row and the restored instance once for both runs. The
source oracle in the headroom argument may differ from the oracle that
describes the input caches. Both use the same target execution. -/
private theorem regular_protocol
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .void)
    (adaptable : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (m : Fir.Wasm.Module) (pre : AdaptedModule)
    (lower : Fir.Wasm.lower mod.program = .ok m)
    (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (input : SourceInput) (init : TargetInit)
    (legal : LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
      ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input)
    (start : RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init) :
    (∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (fun _ _ _ => True) b s) ∧
    ((hostedModelIn reuse hostedServices).FitsHeadroom art.artifact tgt mod entry input init →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init
        (.exhausted tr w ev)) := by
  obtain ⟨n, r, order⟩ := reordered_of_compile_eq art lower
  obtain ⟨mid, adapted⟩ := adaptable m n lower order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  have uncached := CacheArity.regular_not_cached mod entry (accepted_start accepted).1 found regular
  obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
    regular_row art order adapted accepted uncached found code
  let exp : HostedExport := { art.exportSymbol with symbolicFunction := sym }
  obtain ⟨_, tables, _, slots, resolveEq, _⟩ :=
    routed_artN_facts (reuse := reuse) art order layout adapted init (hostedServices.externals tgt)
  obtain ⟨hosts, resolvedM⟩ := resolveHostsIn_of_lowerProgram reuse
    (Spec.checkModule_sound (accepted_start accepted).1).typed lower valid
  have resolved : FirTalos.Concrete.resolveHostsIn reuse before.symbolic = .ok hosts :=
    resolveEq.trans resolvedM
  obtain ⟨world, am, rel, args⟩ := start
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have cache := rowsN.withSlotPolicy noGround
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel reuse (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  have runs (b : TargetBehavior) :=
    (routed_artN_protocolBehaves_iff (reuse := reuse) art order layout adapted
      hostedServices tgt init exp rfl b).mp
  let frame := GeneralFrameV2 mod before (cachedDeclarationNames mod.program) none
  have ready (oracle : Spec.ExternalOracle .bits32) (guard : Prop) :=
    mkInitialSimState_of_row (art := before) (hosts := hosts) (services := hostedServices)
      (oracle := oracle) (tgt := tgt) (CustomFrame := frame) (budgetGuard := guard)
      accepted found regular code repr kept mem lowered translated rfl
      legal.trace legal.args legal.owned world relN args cache imageN
  constructor
  · intro b run
    have hostN : OracleRel mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
      simpa [tables] using relatedHost
    have legalN : LegalInput mod entry (instanceSlots before) src
        (MemRel reuse (ClosureTables.ofModule before.symbolic)) HostedAbiMatches art.abi input := by
      rw [slots, tables]
      exact legal
    obtain ⟨st⟩ := ready src False
    let steps := routed_openStepObligations (reuse := reuse) (budgetGuard := False)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted admissible resolved legal.args legal.owned hostN (fun h => h.elim)
    obtain ⟨s, source, refines⟩ := general_refines_artifact before exp art.abi
      accepted admissible resolved selected hostedServices tgt
      (hostedServices_ordinaryTraps tgt) (hostedServices_trapPreservesTrace tgt)
      legalN relN imageN.initialReady st steps (runs b run)
    refine ⟨s, source, ?_⟩
    rw [tables] at refines
    -- The public transfer obtains the final cut from the retimed execution.
    cases b <;> cases s <;> first | exact refines | exact ⟨trivial, refines.2⟩
  · rintro ⟨within, _, oracle, host, frugal, small⟩ tr w ev run
    have hostN : OracleRel mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt := by
      simpa [tables] using host.related
    have budgetN : Frugal mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt := by
      simpa [tables] using frugal
    obtain ⟨st⟩ := ready oracle True
    let steps := routed_openStepObligations (reuse := reuse) (budgetGuard := True)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted host.admissible resolved legal.args legal.owned hostN (fun _ => budgetN)
    exact general_noExhaustion before exp accepted host.admissible resolved selected
      hostedServices tgt legal.trace legal.args legal.owned trivial within small
      imageN.initialReady st steps (runs _ run)

/-- Regular, non-void hosted exports after both compiler transformations.
Only names requiring a slot must be free of simple ground initializers.
The only intermediate compilation condition
is successful adaptation of the routed module before tail elimination. -/
theorem compiled_meetsContract_of_regular_protocol
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .void)
    (adaptable : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid) :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  have both := regular_protocol art src tgt accepted noGround admissible relatedHost
    found regular code repr kept adaptable
  exact compiled_meetsContract_of_protocol art src tgt (fun _ _ _ _ => True)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).1)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).2)

open private checkedParamRows from FirTalos.HostedBackend

/-- The lookup ABI, whether hosted or decoded, rules out void. The same
compiled row rules out an external declaration. -/
theorem compiled_nonvoid_entry
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    {abi : HostedAbi} (source : sourceEntryAbi? mod.program entry = some abi)
    (result : abi.results ≠ []) :
    ∃ d b t, mod.program.findDecl? entry = some d ∧ d.value = .code b ∧
      ImpureType.ofExpr? d.type = some t ∧ t ≠ .void := by
  have checked := (accepted_start accepted).1
  obtain ⟨_, d, raw, found, made, _⟩ := hostedCompiled_origin h checked
  have member : d ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨t, _, repr, _⟩ := (Spec.checkModule_sound checked).typed.declarations d member
  cases code : d.value with
  | extern _ =>
    simp only [lowerDecl, lowerDeclWithClosureCandidates, code, pure, Except.pure,
      Except.ok.injEq] at made
    cases made
  | code body =>
    refine ⟨d, body, t, found, code, repr, ?_⟩
    intro void
    subst t
    have none : Fir.Wasm.abiKind? d.type = .ok none := by
      simpa [Fir.Wasm.impureTypeToAbiKind?] using
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .void repr
    unfold sourceEntryAbi? at source
    rw [found] at source
    cases rows : checkedParamRows mod.program d d.params.toList with
    | error => simp [rows, Except.toOption] at source
    | ok ps =>
      simp [rows, Except.toOption, Fir.Wasm.effectiveDeclarationResultKind?, none,
        Fir.Wasm.resultKinds, bind, Except.bind, pure, Except.pure] at source
      exact result (congrArg Wasm.FuncType.results source.symm)

/-- A regular export or a requested export with a slot, for both hosting
modes. The checked module and the public ABI determine the declaration,
its parameters, its result representation and the correct entry path. -/
theorem compiled_meetsContract_of_nonvoid_protocol
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (covered : (mod.metaOf entry).initClass = .regular ∨
      (entry ∈ entries ∧ entry ∈ instanceSlots art.artifact))
    (result : (art.abi : HostedAbi).results ≠ [])
    (adaptable : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid) :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  obtain ⟨d, body, t, found, code, repr, kept⟩ := compiled_nonvoid_entry art accepted
    (hostedBackend_abi art (accepted_start accepted).1) result
  cases empty : d.params.isEmpty with
  | false =>
    exact compiled_meetsContract_of_regular_protocol art src tgt accepted noGround admissible
      relatedHost found (regular_of_nonempty_params accepted found empty) code repr kept adaptable
  | true =>
    have nullary : d.params = #[] := by simpa using empty
    obtain ⟨_, kind, _⟩ := accepted_nullary_entry_facts accepted found nullary
    obtain ⟨request, slotted⟩ := covered.resolve_left (by
      intro eq
      rw [eq] at kind
      simp at kind)
    have mem : entry ∈ cachedDeclarationNames mod.program := by
      unfold instanceSlots at slotted
      rwa [cacheDeclarationNames art.artifact, hostedArtifact_initializers_eq art.compiled,
        Array.mem_toList_iff] at slotted
    have lazy := (kind.resolve_left (noGround _ mem)).1
    exact compiled_meetsContract_of_closedLazy_cold_closed art src tgt request accepted
      noGround admissible relatedHost slotted found nullary repr lazy code kept adaptable

end FirTalos.HostedSteps
