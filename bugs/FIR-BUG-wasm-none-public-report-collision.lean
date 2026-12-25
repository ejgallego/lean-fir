import FirTalos.HostedExternalVisibility

/-!
The two executions below have the same raw target event and different
public reports. The oracle pair satisfies the host and resource obligations
for any heap relation. No event-only observer can recover both reports.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm.Concrete FirTalos.HostedSteps

namespace PublicReport

def m := Spec.Module.ofProgram InterpreterExamples.externalProgram
  (fun n => if n == `main then { initClass := .closedLazy } else { publicIO := true })

def report (w : Nat) := some (if w = 0 then "A" else "B")
def val : Spec.Value .bits32 := .scalar (.uint64 90)
def lane : ConcreteValue := .word64 90

def one {α : Type} (is : α → Bool) (xs : Array α) : Bool :=
  xs.size == 1 && xs[0]?.any is

def scalar : Spec.Value .bits32 → Bool
  | .scalar (.uint64 v) => v == 90
  | _ => false

def concrete : ConcreteValue → Bool
  | .word64 v => v == 90
  | _ => false

def source : Spec.ExternalOracle .bits32 := fun q h w =>
  if q.name = `external ∧ one scalar q.args then
    .ok val h (max w 17) (report w)
  else .refuse "other"

def io (w : Nat) := Observed.io {echoSpecEvent (max w 17) with report? := report w}

def target : TargetOracle := fun name args mem w =>
  if name = `external ∧ one concrete args then
    .ok lane mem (max w 17) (some (io w))
  else .refuse "other"

def key : ConcreteExternalRequest :=
  ⟨`external, #[InterpreterExamples.u64Type], InterpreterExamples.u64Type, #[.uint64],
    .uint64, #[.word64 90]⟩

def runAt (w : Nat) : ConcreteRuntimeState :=
  { (collisionExternalStore w).host.runtime with world := w }

theorem no_pair (s : HostServices) (r₀ r₁ : ConcreteRuntimeState)
    (w₀ : r₀.world = 0) (w₁ : r₁.world = 1) :
    ¬ (ExternalOracleObservationAt s target key r₀ ∧
       ExternalOracleObservationAt s target key r₁) := by
  rintro ⟨a,b⟩
  have e0 := a lane r₀.heap 17 (some (io 0)) (by
    rw [w₀]
    unfold target
    rw [ite_eq_left (by simp [key, one, concrete, ConcreteValue.ofLaneValue])]
    rfl)
  have e1 := b lane r₁.heap 17 (some (io 1)) (by
    rw [w₁]
    unfold target
    rw [ite_eq_left (by simp [key, one, concrete, ConcreteValue.ofLaneValue])]
    rfl)
  have bad : "A" = "B" := Option.some.inj
    (congrArg Spec.Event.report? (Observed.io.inj (Option.some.inj (e0.symm.trans e1))))
  contradiction

theorem no_law (s : HostServices) : ¬ ExternalOracleObservationLaw s target :=
  fun h => no_pair s (runAt 0) (runAt 1) rfl rfl ⟨h key (runAt 0),h key (runAt 1)⟩

def check (w : Nat) : Bool := Id.run do
  let .ok () := Spec.checkTier1Ownership .bits32 m `main | return false
  let .ok art := FirTalos.hostedBackend.compile m.program #[`main] | return false
  let some (exp, _) := FirTalos.hostedLookupExport art `main | return false
  let .ok hosts := FirTalos.Concrete.resolveHosts art.symbolic | return false
  let some fn := art.adapted.wasmModule.funcs[exp.sourceIndex]? | return false
  let init : TargetInit := ⟨#[], [], ⟨MemoryState.initial, []⟩, w⟩
  let store := initializeInstance art init (externalImplOfOracle target)
  if store.host.failure?.isSome then return false
  let machine := returnMachine (readInstance art init) (fun _ _ => .goesWrong #[])
    art.adapted.wasmModule hosts.env
  let .inl (.terminates raw 17 (.scalar (.uint64 90))) := Spec.atTime m
    (Spec.stickyRcPolicy .bits32) source (Spec.start m `main #[] {world := w}) 12 | return false
  let .inl (.terminates rawT 17 ⟨_, .word64 result⟩) :=
    FirTalos.GenericTargetMachine.atTime machine (entryFrame store fn init) 128 | return false
  let [.io e] := (publicObservedTrace m raw).toList | return false
  let [t] := rawT.toList | return false
  let [.scalar (.uint64 90)] := e.args.toList | return false
  let .scalar (.uint64 90) := e.result | return false
  let [.word64 input] := t.args.toList | return false
  let .word64 output := t.result | return false
  return input == 90 && output == 90 && result == 90 &&
    e.name == `external && e.worldAfter == 17 && e.report? == report w &&
    t.name == `external && t.worldAfter == 17 && t.resultKind == .uint64 &&
    t.paramKinds == #[.uint64]

#guard check 0
#guard check 1
#guard report 0 != report 1

#print axioms no_pair
#print axioms no_law

theorem oneEq {A : Type} (p : A → Bool) (x : A) (single : ∀ a, p a = true ↔ a = x)
    (xs : Array A) : one p xs = true ↔ xs = #[x] := by
  simp only [one, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨sz,h⟩
    have z : 0 < xs.size := by omega
    rw [Array.getElem?_eq_getElem z] at h
    have hx := (single xs[0]).mp h
    apply Array.ext (by simp [sz])
    intro i hi _
    have : i = 0 := by omega
    subst i
    exact hx
  · rintro rfl
    exact ⟨rfl, (single x).mpr rfl⟩

theorem sourceEq (xs : Array (Spec.Value .bits32)) : one scalar xs ↔ xs = #[val] := by
  apply oneEq
  intro a
  cases a with
  | scalar b => cases b <;> simp [val, scalar]
  | _ => simp [val, scalar]

theorem targetEq (xs : Array ConcreteValue) : one concrete xs ↔ xs = #[lane] := by
  apply oneEq
  intro a
  cases a <;> simp [lane, concrete]

theorem transport {A B : Type} {R : A → B → Prop} (x : A) (y : B)
    (xy : ∀ a b, R a b → (a = x ↔ b = y)) {xs : Array A} {ys : Array B}
    (h : TraceRel R xs ys) : xs = #[x] ↔ ys = #[y] := by
  constructor
  · rintro rfl
    refine Array.ext h.1.symm ?_
    intro i hi hj
    have : i = 0 := by simpa using hj
    subst i
    exact (xy _ _ (h.2 0 (by simp) hi)).mp rfl
  · rintro rfl
    refine Array.ext h.1 ?_
    intro i hi hj
    have : i = 0 := by simpa using hj
    subst i
    exact (xy _ _ (h.2 0 hi (by simp))).mpr rfl

theorem same (ρ : Spec.Renaming) (a b : Spec.Value .bits32) (rel : ρ.value a b) :
    a = val ↔ b = val := by
  constructor
  · rintro rfl
    exact Eq.symm (show val = b from rel)
  · rintro rfl
    cases a with
    | object x => cases x <;> contradiction
    | _ => exact rel

theorem sameLane (am : AddrMap) (a : ConcreteValue) (b : Spec.Value .bits32)
    (rel : SpecValueRel am a b) : a = lane ↔ b = val := by
  cases rel <;> simp [lane,val]

theorem metadata {q : Spec.Request .bits32} (wf : q.wellFormed m)
    (e : q.name = `external) :
    q.params = InterpreterExamples.externalDecl.params ∧
    q.result = .scalar .uint64 ∧ q.publicIO = true ∧ q.resultMode = .owned := by
  obtain ⟨_,d,found,_,ps,res,pub,mode,_⟩ := wf
  rw [e] at found pub mode
  have decl : m.program.findDecl? `external = some InterpreterExamples.externalDecl := by rfl
  rw [decl] at found
  cases found
  refine ⟨ps,?_,pub.symm,mode.symm⟩
  exact Option.some.inj res.symm

theorem admissible : Spec.ExternalOracle.Admissible m source := by
  constructor
  · intro rt caller q o wf owns _ v h w r ok
    unfold source at ok
    split at ok
    next guard =>
      cases ok
      obtain ⟨params,ty,io,mode⟩ := metadata wf guard.1
      have ax := (sourceEq _).mp guard.2
      have id : Spec.requestRoots caller q = caller := by
        rw [Spec.requestRoots, params, ax, ← Array.foldl_toList, Array.toList_zip]
        rfl
      rw [id] at owns
      refine ⟨fun _ => rfl, ?_, ?_, le_rfl, ?_, ?_, fun _ _ _ => rfl, ?_⟩
      · simp [mode]
      · rw [ty]; rfl
      · simp [io]
      · exact ⟨owns.rootsLive,owns.loans,owns.global,owns.coherent,owns.opened,owns.graph⟩
      · exact fun _ c hc live _ => ⟨c,hc,live,rfl,fun p => p,fun f => .inl f⟩
    next => contradiction
  · intro ρ q args h k w heap rel
    have eq := transport val val (same ρ) rel
    have hEq : one scalar q.args = one scalar args :=
      Bool.eq_iff_iff.mpr ((sourceEq _).trans (eq.trans (sourceEq _).symm))
    simp only [source, hEq]
    split
    · exact ⟨rfl,rfl,ρ,fun _ _ p => p,fun _ _ p => .inl p,rfl,heap⟩
    · rfl

#print axioms admissible

def prim : Primitives where
  meaning := fun _ _ _ => .refuse "other"
  admissible := by
    intro _
    constructor
    · intro _ _ _ _ _ _ _ _ _ _ _ e; cases e
    · intro _ _ _ _ _ _ _ _; rfl
  pure := by intros; exact rfl

theorem hosts (heap : HeapRelation) : Hosts m prim heap source target := by
  refine ⟨admissible, ?_, ?_⟩
  · intro q h w wf privateIO
    have no : q.name ≠ `external := fun n => Bool.noConfusion ((metadata wf n).2.2.1.symm.trans privateIO)
    simp [source,no,prim]
  intro q h mem am args w wf hr rel
  have eq := transport lane val (sameLane am) rel
  have hEq : one concrete args = one scalar q.args :=
    Bool.eq_iff_iff.mpr ((targetEq _).trans (eq.trans (sourceEq _).symm))
  simp only [source,target,hEq]
  by_cases good : q.name = `external ∧ one scalar q.args
  · simp only [ite_eq_left good]
    refine Or.inr ⟨lane,mem,am,some (io w),rfl,le_rfl,.refl _,hr,.uint64 _,?_⟩
    have sameArg := (sourceEq _).mp good.2
    have pub := (metadata wf good.1).2.2.1
    rw [ite_eq_left (by simp [pub])]
    intro xs r inp out
    rw [sameArg] at inp
    have obs : Spec.observe h val = .ok (.scalar (.uint64 90)) := by
      simp [Spec.observe,Spec.observeAt,val]
    have inp' : #[val].mapM (Spec.observe h) = .ok #[.scalar (.uint64 90)] := by
      simp [obs]
    rw [inp'] at inp
    rw [obs] at out
    cases inp
    cases out
    rw [good.1]
    rfl
  · simp [good]

theorem frugal (heap : HeapRelation) : Frugal m heap source target := by
  intro q h mem am args w _ _ _
  constructor
  · intro _ _ _ _ _ _ e
    unfold target
    split <;> intro bad <;> cases bad
  · intro v h' w' r x mem' z e ok called
    unfold source at ok
    unfold target at called
    split at ok <;> split at called <;> try contradiction
    cases ok
    cases called
    omega

#print axioms hosts
#print axioms frugal

end PublicReport
