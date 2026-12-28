import FirTalos.Binary.JointState
import FirTalos.Binary.ExternalWarmHeadroom
import FirTalos.Binary.ExternalWordSource
import FirTalos.HostedValidate.Artifact

/-!
# The clauses of the joint contract

`JointContract` follows from three statements about the table:

* `JointRefines`: the binary refines the source run.
* `JointPlaced`: one run of the linker places every operation of a program that the table covers, for the run
  that observes and for the run within the headroom bound.
* `JointNoFailure`: the source run of a certificate ends in no defined failure.

`jointNoFailure` in `JointFailure` proves the third. `JointPlaced` covers closures too, but the derivations here
are for programs without closures (`ClosureEntry.none`). There `jointRefines_of` in `JointRefinement` derives the
first statement from the second. `jointPlaced` in `JointPlacement` proves the second for every table, and
`jointContract` puts the parts together. With closures the runs also need `HostedIdle`, and
`jointContract_all` in `JointApplication` takes it as a premise.

`jointHeadroom_of` derives the clause on headroom from the last two. It uses the source host of the
certificate for the whole proof. No theorem has to compare the runs of two source hosts.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (FloorLinked)
open FirTalos.Binary.ExternalWords (sourceExternal_of_key)
open FirTalos.HostedValidate
open Fir.Wasm.Emit.BinaryNames (prepare)
open Headroom

/-! ## 1. The guarded host -/

section Guard
variable {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle} {src : Spec.ExternalOracle .bits32}

/-- The guard changes no call that the laws of the host ask about. -/
theorem typedTarget_same {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    {args : Array ConcreteValue} (w : Nat) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args) :
    typedTarget m tables tgt q.name args s w = tgt q.name args s w := by
  have here : TypedCall m tables q.name args s := ⟨q, h, am, rfl, wf, typed, live, mem, vals⟩
  simp only [typedTarget, here, ↓reduceIte]

theorem typedTarget_related (all : OracleRel m (MemRel true tables) src tgt) :
    OracleRel m (MemRel true tables) src (typedTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have := all q h s am args w wf typed live mem vals
  rwa [← typedTarget_same (tgt := tgt) w wf typed live mem vals] at this

theorem typedTarget_frugal (all : Frugal m (MemRel true tables) src tgt) :
    Frugal m (MemRel true tables) src (typedTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have := all q h s am args w wf typed live mem vals
  rwa [← typedTarget_same (tgt := tgt) w wf typed live mem vals] at this

open private decrementReferenceOnce_cursor from FirTalos.Binary.RuntimeHeadroomRelease

/-- No external call moves the frontier back, also not the one for a panic report. -/
theorem externals_cursorGrow {Ext : Name → Prop}
    (grows : ∀ {n args s w x t w' e}, tgt n args s w = .ok x t w' e → s.heapCursor ≤ t.heapCursor) :
    ExternalCallCursorGrow Ext (hostedServices.externals tgt) := by
  intro request runtime response member called
  cases panic : request.isPanicCore with
  | false =>
    simp only [hostedServices, panic, Bool.false_eq_true, ↓reduceIte] at called
    change (match tgt request.name (request.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world with
      | .ok value heap world _ => Except.ok ({ value := value.toLaneValue, heap, world } : ConcreteExternalResponse)
      | .refuse reason => Except.error (ConcreteError.source (.externalFailure request.name reason))
      | .panic message => Except.error (ConcreteError.source (.malformed message))
      | .exhausted witness => Except.error (ConcreteError.hostExhausted witness)) = Except.ok response at called
    cases reply : tgt request.name (request.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world with
    | ok => rw [reply] at called; cases called; exact grows reply
    | _ => rw [reply] at called; cases called
  | true =>
    simp only [hostedServices, panic, ↓reduceIte] at called
    split at called
    · obtain ⟨mid, inc, next⟩ := Linker.bind_ok called
      obtain ⟨⟨last, blocks⟩, release, done⟩ := Linker.bind_ok next
      cases done
      rename_i _ _ ptr _
      have mapped := releaseOnce_state (mid, mid.released) ptr true #[]
      rw [release] at mapped
      have dec := decrementReferenceOnce_cursor
        (state := mid) (state' := last) mapped.symm
      exact (dec.trans (incrementReference_cursor_eq inc)).symm.le
    · cases called
end Guard

/-! ## 2. The clauses -/

variable (prims : Primitives) (host : Spec.Module → TargetOracle)

/-- The first clause of `JointContract`: the binary refines the source run. `jointRefines_of` derives it from
`JointPlaced`, for a table without closure operations. -/
def JointRefines (E : HelperEntry prims host) (K : ClosureEntry host) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry),
    Accepted mod entry →
    PrivateScalarImports mod →
    Spec.ExternalOracle.Admissible mod src →
    Interprets mod prims src →
    CoversExternals (fun m n => E.covers m (.declaration n)) mod →
    ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod artifact.artifact.source →
    WarmUnchanged artifact.artifact entries →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel artifact.artifact))
      (binaryModel.ValidCut (host mod) artifact.artifact artifact.exportSymbol)
      (fun abi input => LegalInput mod entry (binarySlots artifact.artifact) src
        (binaryHeapRel artifact.artifact) HostedAbiMatches abi input)
      (RelatedStart (binaryHeapRel artifact.artifact))
      (SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry) (binaryModel.Behaves (host mod))

/-- The second clause. `source` is the source host of the headroom certificate, and it has its own table of
primitives. The host `src` of the contract occurs only in the legal input: nothing is asked of it. -/
def JointHeadroom (E : HelperEntry prims host) (K : ClosureEntry host) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name} {src source : Spec.ExternalOracle .bits32}
    {prims' : Primitives} (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry),
    Accepted mod entry →
    PrivateScalarImports mod →
    CoversExternals (fun m n => E.covers m (.declaration n)) mod →
    ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod artifact.artifact.source →
    WarmUnchanged artifact.artifact entries →
    ∀ {input : SourceInput} {init : TargetInit},
    LegalInput mod entry (binarySlots artifact.artifact) src (binaryHeapRel artifact.artifact)
      HostedAbiMatches artifact.abi input →
    RelatedStart (binaryHeapRel artifact.artifact) artifact input init →
    (∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
    Hosts mod prims' (binaryHostRel artifact.artifact) source (host mod) →
    Frugal mod (binaryHostRel artifact.artifact) source (host mod) →
    SmallRun mod source entry input →
    ∀ trace world why, ¬ binaryModel.Behaves (host mod) artifact.artifact artifact.exportSymbol init
      (.exhausted trace world why)

/-- One run of the linker for all entries of the table. `jointPlaced` in `JointPlacement` proves it. It is the counterpart of
`warm_word_placement`: the parts of the two artifacts fit, and every operation agrees with the guarded host,
both in the run that observes and in the bounded run. It has no source host and no run.

A closure projection is not right for every pair of related stores (`roomOperations_no_projection` in
`ClosureStateNeeded`). So with a closure operation the module has the two `cells`, and the operations are for the
store relation together with `AppState`. Without one, `cells` is `none` and the state is gone. -/
def JointPlaced (E : HelperEntry prims host) (K : ClosureEntry host) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry),
    Accepted mod entry →
    PrivateScalarImports mod →
    CoversExternals (fun m n => E.covers m (.declaration n)) mod →
    ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod artifact.artifact.source →
    WarmUnchanged artifact.artifact entries →
    let art := artifact.artifact
    ∃ R c ρ d, MixedParts artifact h R ∧ Linker.Layout R art.linked c ρ ∧
      FloorLinked (prepare art.source) art.linked d c ρ ∧
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ g, Linker.HeapStart art.linked g →
      ∃ cells, (cells.isSome = true ↔ ∃ row ∈ art.source.imports, K.covers (targetOf art.source row)) ∧
        AppCells K art.linked (FirTalos.Binary.CompiledTransport.translated art.linked rows) ρ
          art.source.cacheGlobalCount g cells ∧
        ∀ init, JointOperations K R art h.artifact c ρ rows hosts
          (typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host mod)) init (binarySlots art) g cells

/-- The source run of a certificate ends in no defined failure. `jointNoFailure` proves it: the primitives
of the table answer (`Served.total`), and the laws of the host carry this over to `source`. -/
def JointNoFailure (E : HelperEntry prims host) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name} {src source : Spec.ExternalOracle .bits32}
    {prims' : Primitives} (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry),
    Accepted mod entry →
    PrivateScalarImports mod →
    CoversExternals (fun m n => E.covers m (.declaration n)) mod →
    ∀ {input : SourceInput} {init : TargetInit},
    LegalInput mod entry (binarySlots artifact.artifact) src (binaryHeapRel artifact.artifact)
      HostedAbiMatches artifact.abi input →
    RelatedStart (binaryHeapRel artifact.artifact) artifact input init →
    (∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
    Hosts mod prims' (binaryHostRel artifact.artifact) source (host mod) →
    Frugal mod (binaryHostRel artifact.artifact) source (host mod) →
    SmallRun mod source entry input →
    ∀ n trace world why, Spec.atTime mod (Spec.stickyRcPolicy .bits32) source
      (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail trace world why)

/-! ## 3. The derivations -/

variable {prims host}

/-- The keys of the imports are core operations or primitives that the table covers. -/
theorem supported_of_covers {covers : Spec.Module → Name → Prop} {mod : Spec.Module} {entries : Array Name}
    {art : BinaryArtifact} (compiled : compileBinaryArtifact mod.program entries = .ok art)
    {entry : Name} (accepted : Accepted mod entry) (all : CoversExternals covers mod) :
    SupportedExternalKeys (covers mod) art.source := by
  intro i mem
  cases key : i.key with
  | runtime op => exact .inl ⟨op, rfl⟩
  | external n =>
    obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
    exact .inr ⟨n, rfl, all n ⟨d, found, attr, ext⟩⟩

/-- For a program without closure operations the added state is gone. -/
theorem JointPlaced.plain {E : HelperEntry prims host} {K : ClosureEntry host} (placed : JointPlaced prims host E K)
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (priv : PrivateScalarImports mod)
    (covers : CoversExternals (fun m n => E.covers m (.declaration n)) mod)
    (imports : ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod artifact.artifact.source)
    (unchanged : WarmUnchanged artifact.artifact entries)
    (bare : ∀ row ∈ artifact.artifact.source.imports, ¬ K.covers (targetOf artifact.artifact.source row)) :
    ∃ R c ρ d, MixedParts artifact h R ∧ Linker.Layout R artifact.artifact.linked c ρ ∧
      FloorLinked (prepare artifact.artifact.source) artifact.artifact.linked d c ρ ∧
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded artifact.artifact.linked artifact.artifact.bytes rows decoded → ∀ init,
      let tgt := typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host mod)
      let slots := binarySlots artifact.artifact
      PinnedInstanceOperationsAt R artifact.artifact h.artifact c ρ rows hosts tgt init slots ∧
        PinnedRoomOperationsWarmAt R artifact.artifact h.artifact c ρ rows hosts tgt init slots := by
  obtain ⟨R, c, ρ, d, parts, layout, linked, operations⟩ :=
    placed artifact h accepted priv covers imports unchanged
  refine ⟨R, c, ρ, d, parts, layout, linked, fun hosts resolved rows decoded dec init =>
    JointOperations.plain (K := K) fun g heap => ?_⟩
  obtain ⟨cells, used, _, all⟩ := operations hosts resolved rows decoded dec g heap
  cases cells with
  | none => exact all init
  | some => obtain ⟨row, mem, covered⟩ := used.mp rfl; exact absurd covered (bare row mem)

/-- **The clause on headroom** follows from one run of the linker and the absence of defined failures. -/
theorem jointHeadroom_of {E : HelperEntry prims host}
    (placed : JointPlaced prims host E (.none host)) (noFailure : JointNoFailure prims host E) :
    JointHeadroom prims host E (.none host) := by
  intro mod entries entry src source prims' artifact accepted priv covers imports unchanged input init
    legal start base hosts frugal small trace world why
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have request : entry ∈ entries := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨h⟩ := artifacts_of_checked_binary compiled (accepted_start accepted).1 entry request
  obtain ⟨R, c, ρ, d, parts, layout, linked, operations⟩ :=
    placed.plain artifact h accepted priv covers imports unchanged fun _ _ => id
  have prog : ProgramFacts mod entry := ⟨accepted, priv⟩
  have noFail := noFailure artifact accepted priv covers legal start base hosts frugal small
  have related := hosts.related
  unfold binaryHostRel at related frugal
  rw [← parts.tables] at related frugal
  exact routed_start_excludes (host mod) artifact h accepted request parts
    (supported_of_covers (covers := fun m n => E.covers m (.declaration n)) compiled accepted covers)
    hosts.admissible (typedTarget_related related) (typedTarget_frugal frugal)
    (externals_cursorGrow (Ext := fun n => E.covers mod (.declaration n))
      (tgt := typedTarget mod (ClosureTables.ofModule h.artifact.symbolic) (host mod))
      fun ok => E.served.cursorGrow covers prog ok) layout linked legal start base small noFail
    (fun hosts resolved rows decoded dec => (operations hosts resolved rows decoded dec init).2)

/-- The third clause holds for every binary, so the first two are all that is left. -/
theorem jointContract_of_clauses {E : HelperEntry prims host} {K : ClosureEntry host}
    (first : JointRefines prims host E K) (headroom : JointHeadroom prims host E K) :
    JointContract prims host E K := by
  intro mod entries entry src artifact accepted priv admissible agrees covers imports unchanged
  refine ⟨first artifact accepted priv admissible agrees covers imports unchanged, ?_,
    binaryModel_validCutIsReal artifact src (host mod)⟩
  rintro input init legal start ⟨base, prims', source, hosts, frugal, small⟩
  exact headroom artifact accepted priv covers imports unchanged legal start base hosts frugal small

/-- **The joint contract from its three parts**, for programs without closures. The last one is proved, by `jointNoFailure`. -/
theorem jointContract_of {E : HelperEntry prims host}
    (first : JointRefines prims host E (.none host)) (placed : JointPlaced prims host E (.none host))
    (noFailure : JointNoFailure prims host E) : JointContract prims host E (.none host) :=
  jointContract_of_clauses first (jointHeadroom_of placed noFailure)

/-- The clauses ask for no more than the contract: the first is a part of it. -/
theorem JointContract.first {E : HelperEntry prims host} {K : ClosureEntry host}
    (all : JointContract prims host E K) : JointRefines prims host E K :=
  fun artifact accepted priv admissible agrees covers imports unchanged =>
    (all artifact accepted priv admissible agrees covers imports unchanged).1

end FirTalos.Linking.Joint
