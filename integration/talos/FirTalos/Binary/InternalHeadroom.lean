import FirTalos.Binary.InternalCode
import FirTalos.HostedProtocolRegular

/-!
# Resource safety of internal calls on decoded binaries

The entry, its callees and their saved continuations only change operands,
locals and control. The frontier and report header stay in their initial
states. This excludes both finite traps marked as exhaustion and report
overflow along infinite paths, even in the presence of recursion.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Internal

open Wasm Fir.Compiler Fir.Compiler.Contract FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.ExecSteps FirTalos.Binary.Endless FirTalos.Binary.BinaryModel

variable {live : Nat → Prop} {n : Wasm.Module} {b : Store Unit}
  {s : StructuredWasmState Unit} {o : Observer Observed RawTargetResult}
  {x : Sum RawTargetBehavior (StructuredWasmState Unit)} {i : Nat}

def Saved (live : Nat → Prop) : List StructuredWasmFrame → Prop
  | [] => True
  | .label _ _ rest :: fs | .call _ _ _ rest :: fs => Static live rest ∧ Saved live fs
  | .loop _ _ _ body rest :: fs => Static live body ∧ Static live rest ∧ Saved live fs

def Ready (live : Nat → Prop) (b : Store Unit) (s : StructuredWasmState Unit) : Prop :=
  s.store = b ∧ Saved live s.frames ∧ match s.control with
    | .running _ p => Static live p
    | _ => True

def Preserved (live : Nat → Prop) (b : Store Unit) :
    Sum RawTargetBehavior (StructuredWasmState Unit) → Prop
  | .inl out => ∀ t w e, out ≠ .exhausted t w e
  | .inr next => Ready live b next

structure Clear (o : Observer Observed RawTargetResult) (b : Store Unit) : Prop where
  openReport : ¬ o.full b
  returned : ∀ vs t w e, o.returned b vs ≠ .exhausted t w e
  trapped : ∀ i t w e, o.trapped i b ≠ .exhausted t w e

theorem preserve_step (closed : n.imports = []) (calls : ClosedCalls live n)
    (clear : Clear o b) (ready : Ready live b s) :
    Preserved live b (o.step n i s) := by
  obtain ⟨st, control, frames⟩ := s
  obtain ⟨rfl, stack, active⟩ := ready
  dsimp only at stack active
  cases control with
  | halted vs =>
    cases frames
    · exact clear.returned vs
    · exact fun _ _ _ => nofun
  | returning vs =>
    cases frames with
    | nil => exact ⟨rfl, trivial, trivial⟩
    | cons f fs =>
      cases f <;> first
        | exact ⟨rfl, stack.2, stack.1⟩
        | exact ⟨rfl, stack.2, trivial⟩
        | exact ⟨rfl, stack.2.2, trivial⟩
  | breaking k l =>
    cases frames with
    | nil => cases k <;> exact fun _ _ _ => nofun
    | cons f fs =>
      cases f with
      | call => cases k <;> exact fun _ _ _ => nofun
      | label =>
        cases k
        · exact ⟨rfl, stack.2, stack.1⟩
        · exact ⟨rfl, stack.2, trivial⟩
      | loop =>
        cases k
        · exact ⟨rfl, stack, stack.1⟩
        · exact ⟨rfl, stack.2.2, trivial⟩
  | running l p =>
    change Static live p at active
    cases active with
    | nil =>
      cases frames with
      | nil => exact ⟨rfl, trivial, trivial⟩
      | cons f fs =>
        cases f <;> first | exact ⟨rfl, stack.2, stack.1⟩ | exact ⟨rfl, stack.2.2, stack.2.1⟩
    | br | ret => exact ⟨rfl, stack, trivial⟩
    | block body rest => exact ⟨rfl, ⟨rest, stack⟩, body⟩
    | loop body rest => exact ⟨rfl, ⟨body, rest, stack⟩, body⟩
    | iff yes no rest =>
      simp only [Observer.step, targetStepWithTerminal]
      repeat' split
      all_goals first
        | exact ⟨rfl, ⟨rest, stack⟩, yes⟩
        | exact ⟨rfl, ⟨rest, stack⟩, no⟩
        | exact fun _ _ _ => nofun
    | @call k p used rest =>
      simp only [Observer.step, targetStepWithTerminal, closed, List.getElem?_nil,
        List.length_nil, Nat.sub_zero]
      split
      · next f found => exact ⟨rfl, ⟨rest, stack⟩, calls k used f found⟩
      · exact fun _ _ _ => nofun
    | @plain inst p read rest =>
      have ord : ordinary inst = true := by cases read <;> rfl
      rw [step_ordinary ord]
      split
      · next st' l' h =>
        rw [read.unchanged (msg := "") (.inl h)]
        exact ⟨rfl, stack, rest⟩
      · next st' msg h =>
        rw [read.unchanged (b := l) (.inr h)]
        exact clear.trapped i
      · exact fun _ _ _ => nofun

theorem preserve_atTime (closed : n.imports = []) (calls : ClosedCalls live n)
    (clear : Clear o b) (ready : Ready live b s) (i : Nat) :
    Preserved live b (atTime (o.step n) s i) := by
  induction i with
  | zero => exact ready
  | succ i ih =>
    rw [atTime_succ]
    cases eq : atTime (o.step n) s i with
    | inl out => rw [eq] at ih; exact ih
    | inr next => rw [eq] at ih; exact preserve_step closed calls clear ih

theorem not_exhausted {exp : Nat} {args : List Wasm.Value}
    (closed : n.imports = []) (calls : ClosedCalls live n)
    (clear : Clear o b) (entry : live exp) (tr : Array Observed) (w : Nat) (ev : ExhaustionWitness) :
    ¬ o.Runs n (Observer.start exp b args) (.exhausted tr w ev) := by
  have ready : Ready live b (Observer.start exp b args) :=
    ⟨rfl, trivial, Static.call entry .nil⟩
  intro run
  cases run with
  | @finite i _ hit =>
    have safe := preserve_atTime closed calls clear ready i
    rw [hit] at safe
    exact safe tr w ev rfl
  | @infinite states _ path outcome =>
    have kept (j : Nat) : Ready live b (states j) := by
      induction j with
      | zero => rw [path.start]; exact ready
      | succ j ih =>
        have safe := preserve_step (i := j) closed calls clear ih
        rw [path.follows] at safe
        exact safe
    obtain ⟨_, k, _, full, _⟩ := outcome
    change o.full (states k).store at full
    rw [(kept k).1] at full
    exact clear.openReport full

open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.LeanIR FirTalos.Linker
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open private resetReportHeader_facts from FirTalos.Binary.BinaryPureBridge
open private initialStore_mem_eq_empty2 reportDescriptor_translated_eq binaryInitialStore_eq_of_blocks
  from FirTalos.Binary.HostedStoreStart
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns

variable {art : BinaryArtifact} {program : ImpureProgram} {entries : Array Lean.Name}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {init : TargetInit}
  {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32} {am : AddrMap}

theorem clear_of_header (report : readPanicReports b.mem (reportDescriptor n) = .ok (#[], false))
    (unmarked : readFrontier n b 0 ≠ exhaustedFrontier) : Clear (observer n init) b where
  openReport := by simp [observer, report]
  returned := by
    intro vs t w e
    change returnedBehavior n init b vs ≠ _
    simp only [returnedBehavior, report]
    repeat' split
    all_goals nofun
  trapped := by
    intro i t w e
    change trappedBehavior n init i b ≠ _
    simp [trappedBehavior, report, beq_eq_false_iff_ne.mpr unmarked, trapBehavior]

/-- The initial report has room, and the concrete frontier getter reads
the caller's aligned cursor. In particular it cannot read the all-ones
out-of-memory marker. -/
theorem compiled_clear (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks heap init.state.mem am) :
    let m := translated art.linked rows
    Clear (observer m init) (binaryInitialStore m init) := by
  intro m
  obtain ⟨g, setter, start⟩ := compiled_frontierSetter compiled d
  have fits : linkedReportFinish art.linked + floorBytes < wordModulus := by rw [start.finish]; decide
  obtain ⟨low, high, size, _⟩ := related.2 fits
  apply clear_of_header
  · obtain ⟨at_, len, _⟩ := reportDescriptor_translated_eq d start.data
    have pages : (m.initialStore : Wasm.Store Unit).mem.pages = 2 := by
      unfold m
      rw [initialStore_mem_eq_empty2 start.data start.memory]
    have reset := resetReportHeader_facts _ init.state.mem _ pages at_ len size
    unfold m
    rw [binaryInitialStore_eq_of_blocks d setter start.data related]
    exact reset.2.2.2.2.2.1
  · have ready := (Binary.BinaryPureBridge.binaryInitialStore_ready d setter fits related).2
    rw [(FrontierExport.compiled compiled d start).read ready.global, UInt32.toNat_ofNat_of_lt' high]
    have align := ready.aligned
    intro eq
    rw [eq] at align
    exact (by decide : exhaustedFrontier % 8 ≠ 0) align

open Lean Lean.Compiler FirTalos.HostedSteps
open Fir.Wasm.Emit.BinaryNames (prepare)

/-- A decoded run of an internal program cannot exhaust on *any* related
start. This argument is independent of the metering hypothesis and of
source safety. -/
theorem compiled_not_exhausted
    {entry : Name} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (empty : artifact.artifact.source.initializers = #[])
    (bare : artifact.artifact.source.imports = #[])
    (rel : BinaryBlocks artifact.artifact blocks heap init.state.mem am)
    (tr : Array Observed) (w : Nat) (ev : ExhaustionWitness) :
    ¬ binaryRuns tgt artifact.artifact artifact.exportSymbol init (.exhausted tr w ev) := by
  obtain ⟨ok, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨link, same, _⟩ := EntryLink.compiled ok h empty
  obtain ⟨c, ρ, layout⟩ := compiled_importless_layout ok link.rows empty bare
  obtain ⟨rs, decoded, d⟩ := compileBinaryArtifact_decodes ok
  have selected := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨live, eq, _⟩ := requested_entry (code := c) (ρ := ρ) ok d selected link artifact.exported
  obtain ⟨_, globals, _, _, imports, _, initializers, _⟩ :=
    Binary.BinaryPureBridge.prepare_preserves_metadata artifact.artifact.source
  have none : (prepare artifact.artifact.source).globalKinds = #[] := by
    have noGlobals := link.globals
    rw [same] at noGlobals
    simp [Fir.Wasm.Module.globalKinds, Fir.Wasm.Module.cacheGlobalKinds,
      initializers empty, globals, noGlobals]
  have calls := closedCalls layout link.rows (rows_of_decoded d) (imports bare) none
  have closed : (translated artifact.artifact.linked rs).imports = [] := by
    simp [translated, d.closed]
  intro run
  exact not_exhausted closed calls (compiled_clear ok d rel) ⟨_, live, eq⟩ tr w ev
    ((binaryRuns_eq_translated d tgt artifact.exportSymbol init _).mp run)

theorem internal_headroom
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (empty : artifact.artifact.source.initializers = #[])
    (bare : artifact.artifact.source.imports = #[])
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    let art := artifact.artifact
    NoExhaustionWithinHeadroom artifact
      (LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches)
      (RelatedStart (binaryHeapRel art)) (binaryModel.FitsHeadroom art tgt mod entry)
      (binaryModel.Behaves tgt) := by
  intro art input initial _ start _ tr w ev behavior
  obtain ⟨_, am, state, _⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  obtain ⟨raw, run, out⟩ := behavior
  cases raw <;> cases out
  exact compiled_not_exhausted (tgt := tgt) (init := initial) artifact h empty bare related tr w ev run

/-- Whole binary contract for regular, non-void, import-free entries
with unchanged direct lowering.
All three contract clauses refer to the same compiled artifact. -/
theorem binaryMeetsContract_internal_regular
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (bare : artifact.artifact.source.imports = #[])
    (lower : Fir.Wasm.lower mod.program = .ok artifact.artifact.source)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .void) :
    MeetsContract binaryModel artifact src tgt := by
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have empty := no_slots_of_compilation accepted ok bare
  exact ⟨binaryArtifactRefines_internal_regular artifact h accepted bare
    lower noGround admissible found regular isCode repr kept,
    internal_headroom artifact h empty bare src tgt,
    binaryModel_validCutIsReal artifact src tgt⟩

open private checkedParamRows from FirTalos.HostedBackend

/-- A nonempty decoded result list selects a non-void source declaration.
The source function is recovered from actual export lookup, and the
typed binary lookup checks the signature of that very row. -/
theorem internal_entry {mod : Spec.Module} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (same : h.artifact.symbolic = artifact.artifact.source)
    (result : (artifact.abi : HostedAbi).results ≠ []) :
    ∃ d b t, mod.program.findDecl? entry = some d ∧ d.value = .code b ∧
      ImpureType.ofExpr? d.type = some t ∧ t ≠ .void := by
  obtain ⟨ok, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have requested := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  have checked := (accepted_start accepted).1
  obtain ⟨⟨i, f, row, name, _, _, source⟩, d, raw, found, made, _⟩ :=
    hostedCompiled_origin h checked
  rw [same] at row
  obtain ⟨_, lookup⟩ := Binary.CompiledAbi.entry_type (compileBinaryArtifact_source ok)
    bytes (Array.mem_of_getElem? row) (name.symm ▸ requested)
  have exported : typedExportLookup artifact.artifact.bytes (Fir.Wasm.Symbol.binaryName entry) =
      some (artifact.exportSymbol, artifact.abi) := artifact.exported
  rw [name, exported] at lookup
  have abi : (artifact.abi : HostedAbi) = symbolicFunctionAbi f :=
    congrArg Prod.snd (Option.some.inj lookup)
  rw [← abi] at source
  have member : d ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨t, _, repr, _⟩ := (Spec.checkModule_sound checked).typed.declarations d member
  rcases FirTalos.Renaming.function_row made with ⟨_, _, no⟩ | ⟨body, _, code, _⟩
  · cases no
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
    exact result (congrArg Wasm.FuncType.results (Option.some.inj source).symm)

/-- The binary contract also applies when the first tail pass changes
the code. It suffices to adapt the intermediate module. The compiler
ensures that the second pass preserves the prepared functions. -/
theorem binaryMeetsContract_internal_protocol
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (bare : artifact.artifact.source.imports = #[])
    (adaptable : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      Fir.Wasm.Emit.CachedExport.route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ []) :
    MeetsContract binaryModel artifact src tgt := by
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have empty := no_slots_of_compilation accepted ok bare
  obtain ⟨_, same, _⟩ := EntryLink.compiled ok h empty
  obtain ⟨_, _, _, found, isCode, repr, kept⟩ := internal_entry artifact h accepted same result
  have slots : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq h.compiled, same, empty]
  have noGround : ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program,
      (mod.metaOf n).initClass ≠ .simpleGround := by simp [slots]
  refine ⟨binaryArtifactRefines_internal artifact h accepted bare
    (hosted_regular_result h accepted found regular isCode repr kept) ?_,
    internal_headroom artifact h empty bare src tgt,
    binaryModel_validCutIsReal artifact src tgt⟩
  exact (compiled_meetsContract_of_regular_protocol (reuse := .lists FirTalos.Concrete.CallGuard.strict)
    h src tgt accepted noGround admissible
    (fun req _ _ _ _ _ wf => (no_request_internal h (same ▸ bare) req wf).elim)
    found regular isCode repr kept adaptable).1

end FirTalos.Linking.Internal
