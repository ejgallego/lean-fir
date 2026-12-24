import FirTalos.HostedReadControl

/-!
# Read-only correctness under the Tier 1 data guards

A failed projection, unbox or sharing test is a source data-shape fault.
It cannot produce a defined program failure or a visible event.
We use the contract's wrong-prefix case, preserving the independent
requirement that target exhaustion must be real.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

namespace ReadSafety

open Spec

private def LocalCheck {α : Type} (x : Exec α) : Prop :=
  ∀ why, x ≠ .error (.failure why)

private theorem chain {α β : Type} {x : Exec α} {f : α → Exec β}
    (a : LocalCheck x) (b : ∀ y, LocalCheck (f y)) : LocalCheck (x >>= f) := by
  cases x with
  | ok y => exact b y
  | error e => intro why eq; cases eq; exact a why rfl

private theorem checkNeed {α : Type} (x : Option α) : LocalCheck (need x) := by
  cases x <;> intro _ eq <;> cases eq

private theorem checkGuard (g : Guard) (b : Bool) : LocalCheck (ensure g b) := by
  cases b <;> intro _ eq <;> cases eq

variable {a : WordSize} (h : Heap a) (v : Value a) (c : Constructor a)
  (slot off : Nat) (ty : ScalarType)

private theorem checkLive (l : Location) : LocalCheck (live h l) := by
  unfold live
  exact chain (checkNeed _) fun _ => chain (checkGuard _ _) fun _ => by intro _ eq; cases eq

private theorem checkCtor : LocalCheck (ctorAt h v) := by
  unfold ctorAt
  refine chain (checkNeed _) fun _ => chain (checkLive _ _) fun _ => ?_
  split <;> intro _ eq <;> cases eq

private theorem checkScalar : LocalCheck (c.read slot off ty) := by
  unfold Constructor.read Constructor.width
  refine chain (chain (checkGuard _ _) (fun _ => by intro _ eq; cases eq)) fun n => ?_
  dsimp only
  refine chain ?_ (fun _ => by intro _ eq; cases eq)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = is
  generalize (0 : Nat) = bits
  induction is generalizing bits with
  | nil => intro _ eq; cases eq
  | cons j js ih =>
    rw [List.forIn_cons]
    cases lookup : c.scalarBytes[off+j]? with
    | none => simp [need, LocalCheck, bind, Except.bind]
    | some b =>
      cases b with
      | none => simp [need, LocalCheck, bind, Except.bind]
      | some b =>
        simp only [need, bind, Except.bind, pure, Except.pure]
        exact ih _

private theorem checkUnbox : LocalCheck (unbox h v ty) := by
  unfold unbox
  repeat' first
    | exact checkLive _ _
    | exact checkGuard _ _
    | refine chain ?_ (fun _ => ?_)
    | split
    | (intro _ eq; cases eq)

private theorem checkContinue (st : State a) (sc : Scope a) (x : FVarId)
    (t : ImpureType) (k : Spec.Code) : LocalCheck (continueLet st sc x t k v) := by
  unfold continueLet checkedValue
  repeat' first
    | exact checkGuard _ _
    | refine chain ?_ (fun _ => ?_)
    | split
    | (intro _ eq; cases eq)

private theorem checkRead {d : LCNF.LetDecl .impure} (kind : ReadBinding d)
    (mod : Spec.Module) (p : ExclusivityPolicy a) (st : State a)
    (sc : Scope a) (tail : Spec.Code) : LocalCheck (evalLet mod p st sc d tail) := by
  unfold evalLet
  cases kind with
  | object i x rhs _ | usize i x rhs | scalar i off x rhs _ | unbox x rhs _ | shared x rhs =>
    simp only [rhs, Scope.get, Constructor.usizeIndex]
    repeat' first
      | exact checkNeed _
      | exact checkGuard _ _
      | exact checkLive _ _
      | exact checkCtor _ _
      | exact checkScalar _ _ _ _
      | exact checkUnbox _ _ _
      | exact checkContinue _ _ _ _ _ _
      | refine chain ?_ (fun _ => ?_)
      | split
      | (intro _ eq; cases eq)

variable {mod : Spec.Module} {entry : Name} {oracle : ExternalOracle .bits32}
  {input : SourceInput}

/-- A read is either defined or the source goes wrong without any
prior public effects. This uses the actual source start and step. -/
theorem defined_or_wrong (clean : input.rt.trace = #[]) :
    ReadsDefined mod entry oracle input ∨
    SourceBehaves mod (stickyRcPolicy .bits32) oracle entry input (.goesWrong #[]) := by
  by_cases ok : ReadsDefined mod entry oracle input
  · exact .inl ok
  right
  unfold ReadsDefined at ok
  push Not at ok
  obtain ⟨n,sc,d,tail,atRead,kind,failed⟩ := ok
  have fault : evalLet mod (stickyRcPolicy .bits32) ⟨.code sc (.let d tail),[],input.rt⟩
      sc d tail = .error .invalid := by
    cases eval : evalLet mod (stickyRcPolicy .bits32) ⟨.code sc (.let d tail),[],input.rt⟩
        sc d tail with
    | ok next => exact False.elim (failed next eval)
    | error why =>
      cases why with
      | invalid => rfl
      | failure e => exact False.elim (checkRead kind _ _ _ _ _ e eval)
  have wrong : Spec.atTime mod (stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) = .inl (.goesWrong input.rt.trace) := by
    rw [Spec.atTime, atRead]
    simp [Spec.step, advance, runCode, fault, bind, Except.bind]
  refine ⟨clean,_,.finite wrong,?_⟩
  simp [clean, publicTrace]

end ReadSafety

open Fir.Compiler.Primitives

private theorem refines_empty_fault {out : TargetBehavior}
    {result : TargetResult → SourceResult → Prop}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop}
    (ok : ∀ tr w ev, out ≠ .exhausted tr w ev) :
    Behavior.Refines Eq result cut out (.goesWrong #[] : SourceBehavior) := by
  cases out with
  | exhausted t z e => exact False.elim (ok t z e rfl)
  | _ => simp [Behavior.Refines, Behavior.MatchesWrongPrefix, TracePrefixRel, StreamPrefixRel]

variable {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
  {hosts : FirTalos.Concrete.ResolvedHosts} {ty : ScalarType} {count cost : Nat}

/-- Every accepted read-only entry with a scalar result meets the
contract in an arbitrary compiled module with resolved imports and no
initializer slots. No shape or spare-space assumption on inputs is needed. -/
theorem ReadBody.meetsContract
    (chain : ReadBody body count cost)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar ty))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (live_meets_contract_iff (tables := tables) (hostedModel services) art rfl oracle tgt).mpr
  have fits := fun {dst : TargetInit} =>
    chain.noExhaustion (init := dst) art accepted found regular isCode resolved empty
      services tgt ordinary
  refine ⟨⟨?_, ?_, ?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b,runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_,b,runs,rfl⟩
  · intro src dst legal start out run
    rcases ReadSafety.defined_or_wrong (mod := mod) (entry := entry) (oracle := oracle)
        (input := src) legal.trace with reads | wrong
    case inr =>
      refine ⟨_,wrong,refines_empty_fault ?_⟩
      intro t z e eq
      subst out
      exact fits _ _ _ run
    obtain ⟨v,c,am,final,immediate,val,related,runs⟩ :=
      chain.behavior art accepted admissible found regular isCode scalar resolved empty
        services tgt legal reads start
    obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
      accepted legal.args legal.owned admissible
    have owned := owned_scalar_return evidence final rfl immediate
    rw [(runs out).mp run]
    refine ⟨_, source_of_owned_return legal.trace final owned, ?_, rfl, ?_⟩
    · simp [publicObservedTrace, legal.trace, Spec.publicTrace, TraceRel]
    · exact ResultRel.of_owned_return (init := dst) (out := dst.state) related.host
        (fun _ _ _ a => a) related.heap related.caches legal.caches owned val
  · intro src dst legal start _ tr w e exhausted
    exact fits _ _ _ exhausted
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut


end FirTalos.HostedSteps
