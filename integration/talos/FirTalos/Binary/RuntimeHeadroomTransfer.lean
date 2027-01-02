module

public import FirTalos.Binary.RuntimeHeadroomBound

/-!
# Excluding exhaustion on the linked execution

A restricted host table records a postcondition on successful calls for the
linker's operation proofs. The transfer uses the real hosted run. Each
successful step on that run is available under the restriction by the bound
at its successor. The ordinary binary refinement still uses the full table.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Compiler Fir.Compiler.Contract FirTalos.Correctness
open FirTalos.Binary.Endless FirTalos.GenericTargetMachine FirTalos.ExecSteps

variable {H E R E₀ R₀ : Type}
variable {T : Table} {m n : Module} {env : HostEnv H}
variable {Rel : Store H → Store Unit → Prop}
variable {o : Observer E R} {p : Ideal H E₀ R₀}
variable {a : StructuredWasmState H} {b : StructuredWasmState Unit}

/-- A progress argument for the successful part of a linked run. Each
matched step advances the decoded machine. An infinite run marked full at
a settled index would have to be full at a corresponding matched store. -/
theorem not_exhausted_of_leg
    (rel : Related T m Rel a b)
    (fit : Fits b)
    (leg : ∀ {i s s' x}, atTime (p.step m env) a i = .inr s →
      At T m n Rel o b s x → p.step m env i s = .inr s' →
      ∃ y, At T m n Rel o b s' y ∧ Leg o n b x y)
    (noFull : ∀ {s t}, Rel s t → ¬ o.full t)
    (noReturn : ∀ {s t vs tr w e}, Rel s t → o.returned t vs ≠ .exhausted tr w e)
    {c : Behavior E₀ R₀ ExhaustionWitness}
    {d : Behavior E R ExhaustionWitness}
    (ideal : p.Runs m env a c)
    (safe : c.isSafe)
    (notClassified : ∀ i s, c ≠ p.classify i s)
    (linked : o.Runs n b d) :
    ∀ tr w e, d ≠ .exhausted tr w e := by
  intro tr w e exhausted
  subst d
  have first : At T m n Rel o b a (b, 0) := ⟨rel, fit, rfl⟩
  have follow : ∀ i s, atTime (p.step m env) a i = .inr s →
      ∃ x, At T m n Rel o b s x ∧ i ≤ x.2 := by
    intro i
    induction i with
    | zero =>
      intro s at_
      cases at_
      exact ⟨(b, 0), first, Nat.zero_le _⟩
    | succ i ih =>
      intro s at_
      rw [atTime_succ] at at_
      cases previous : atTime (p.step m env) a i with
      | inl out => rw [previous] at at_; cases at_
      | inr old =>
        rw [previous] at at_
        obtain ⟨x, here, lower⟩ := ih old previous
        obtain ⟨y, there, stepLeg⟩ := leg previous here at_
        exact ⟨y, there, by have lt := stepLeg.1; omega⟩
  cases ideal with
  | finite run =>
    obtain ⟨k, s, atS, last⟩ : ∃ k s, atTime (p.step m env) a k = .inr s ∧
      p.step m env k s = .inl c := by
      have find : ∀ N, atTime (p.step m env) a N = .inl c →
          ∃ k s, atTime (p.step m env) a k = .inr s ∧ p.step m env k s = .inl c := by
        intro N
        induction N with
        | zero => simp [atTime]
        | succ N ih =>
          intro stop
          rw [atTime_succ] at stop
          cases previous : atTime (p.step m env) a N with
          | inl out => rw [previous] at stop; cases stop; exact ih previous
          | inr st => rw [previous] at stop; exact ⟨N, st, previous, stop⟩
      exact find _ run
    obtain ⟨x, here, _⟩ := follow k s atS
    rcases Ideal.step_end last safe with ⟨vs, control, rfl⟩ |
      ⟨l, i, rest, st, msg, control, kind, trap, rfl⟩
    · have noFrames : s.frames = [] := by
        apply Classical.byContradiction
        intro nonempty
        obtain ⟨store, sourceControl, fs⟩ := s
        dsimp only at control nonempty
        subst control
        cases fs with
        | nil => exact nonempty rfl
        | cons =>
          rw [← Sum.inl.inj last] at safe
          exact safe.elim
      obtain ⟨⟨targetStore, targetControl, targetFrames⟩, time⟩ := x
      obtain ⟨⟨stores, j, control', frs⟩, fits, at'⟩ := here
      dsimp only at stores control' frs at' ⊢
      rw [control] at control'
      cases control' with
      | halted =>
        rw [noFrames] at frs
        cases frs
        have stop : atTime (o.step n) b (time + 1) = .inl (o.returned targetStore vs) := by
          rw [atTime_succ, at']
          rfl
        have runReturn : o.Runs n b (o.returned targetStore vs) := .finite stop
        have same := Observer.runs_unique linked runReturn
        exact (noReturn (s := s.store) (t := targetStore) (vs := vs) (tr := tr) (w := w) (e := e)
          stores) same.symm
    · exact (notClassified k st rfl).elim
  | @infinite states _ path outcome =>
    have sourceRun := path.atTime_eq
    have next : ∀ i (x : {x // At T m n Rel o b (states i) x}),
        ∃ y : {x // At T m n Rel o b (states (i + 1)) x}, Leg o n b x.1 y.1 := by
      intro i x
      obtain ⟨y, there, walk⟩ := leg (sourceRun i) x.2 (path.follows i)
      exact ⟨⟨y, there⟩, walk⟩
    let seq : ∀ i, {x // At T m n Rel o b (states i) x} :=
      fun i => Nat.rec ⟨(b, 0), path.start ▸ first⟩ (fun i x => (next i x).choose) i
    have legs : ∀ i, Leg o n b (seq i).1 (seq (i + 1)).1 :=
      fun i => (next i (seq i)).choose_spec
    have far : ∀ i, i ≤ (seq i).1.2 := by
      intro i
      induction i with
      | zero => omega
      | succ i ih => have lower := (legs i).1; omega
    cases linked with
    | @finite N _ stop =>
      have here := (seq (N + 1)).2.time
      have stoppedHere := GenericTargetMachine.stopped (k := (seq (N + 1)).1.2) stop (by
        have := far (N + 1)
        omega)
      rw [here] at stoppedHere
      cases stoppedHere
    | @infinite targetStates _ targetPath targetOutcome =>
      change (o.reading targetStates).Shows o.world o.witness (.exhausted tr w e) at targetOutcome
      obtain ⟨worldEq, k, settled, full, _, _, _⟩ := targetOutcome
      have at_ : ∀ i, targetStates (seq i).1.2 = (seq i).1.1 := fun i =>
        Sum.inr.inj ((targetPath.atTime_eq _).symm.trans (seq i).2.time)
      obtain ⟨idx, mono, late, same⟩ :=
        indices (depth := fun s : StructuredWasmState Unit => callDepth s.frames)
          (view := fun s => shows o s.store) (r := targetStates)
          (pos := fun i => (seq i).1.2) (b := fun i => (seq i).1.1)
          rfl at_ (fun i => (legs i).1) (by
            intro i
            obtain ⟨_, switch, middle⟩ := legs i
            refine ⟨switch, fun j lo hi => ?_⟩
            obtain ⟨z, atZ, before, after⟩ := middle j lo hi
            cases Sum.inr.inj ((targetPath.atTime_eq j).symm.trans atZ)
            exact ⟨before, after⟩)
      have fullEq :
          (o.reading targetStates).full k = o.full (seq (idx k)).1.1.store :=
        congrArg Prod.snd (same k settled)
      have related := (seq (idx k)).2.related.store
      rw [fullEq] at full
      exact (noFull related) full

end FirTalos.Linking

namespace FirTalos.Linking.Headroom

open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps
open FirTalos.Binary.Endless FirTalos.GenericTargetMachine

/-- Proof device for using the ordinary linker step theorem with a postcondition.
The real host and machine are unchanged. Only calls for which the cursor
would no longer fit in a word are removed from successful returns. -/
def boundedFn (f : HostFn Host) : HostFn Host :=
  { f with invoke := fun a args =>
    match f.invoke a args with
    | .Return vs out =>
      if out.host.runtime.heap.heapCursor < UInt32.size then .Return vs out
      else .Trap out "frontier outside wasm32"
    | other => other }

def boundedEnv (env : HostEnv Host) : HostEnv Host :=
  { env with funcs := env.funcs.map boundedFn }

variable {m n : Wasm.Module} {env : HostEnv Host}
  {a a' : Store Host} {s s' : Locals} {k fuel : Nat} {imp : ImportDecl}
  {f : HostFn Host} {vs args : List Value}

theorem boundedFn_return :
    (boundedFn f).invoke a args = .Return vs a' ↔
      f.invoke a args = .Return vs a' ∧ a'.host.runtime.heap.heapCursor < UInt32.size := by
  unfold boundedFn
  dsimp only
  cases h : f.invoke a args with
  | Return ys b =>
    by_cases ok : b.host.runtime.heap.heapCursor < UInt32.size
    · simp [ok]; rintro rfl rfl; exact ok
    · simp [ok]; rintro rfl rfl; exact Nat.le_of_not_lt ok
  | Trap | Throw => simp

theorem boundedEnv_at (row : env.funcs[k]? = some f) :
    (boundedEnv env).funcs[k]? = some (boundedFn f) := by
  simp [boundedEnv, row]

theorem call_iff (imported : m.imports[k]? = some imp) :
    execOne fuel m a s (.call k) (boundedEnv env) = .Fallthrough a' s' ↔
      execOne fuel m a s (.call k) env = .Fallthrough a' s' ∧
        a'.host.runtime.heap.heapCursor < UInt32.size := by
  cases fuel with
  | zero => simp [execOne.eq_def]
  | succ fuel =>
    rw [execOne_call_eq, execOne_call_eq]
    cases row : env.funcs[k]? with
    | none => simp [run, imported, boundedEnv, row]
    | some f =>
      simp only [run, imported, boundedEnv_at row, row]
      dsimp only [boundedFn]
      cases h : f.invoke a (s.values.take imp.params.length).reverse with
      | Return ys b =>
        by_cases ok : b.host.runtime.heap.heapCursor < UInt32.size
        · simp [ok]; rintro rfl rfl; exact ok
        · simp [ok]; rintro rfl rfl; exact Nat.le_of_not_lt ok
      | Trap | Throw => simp

variable {R : Store Host → Store Unit → Prop} {T : Table}
  {V : Type} {view : Store Unit → V} {z : Shape} {q : Program}

/-- Non-allocating operation proofs need no changes. -/
theorem bounded_operation (imported : m.imports[k]? = some imp)
    (op : Operation m n env R view (fun _ => False) (fun _ => False) z k q) :
    Operation m n (boundedEnv env) R view (fun _ => False) (fun _ => False) z k q where
  returns rel more run := op.returns rel more ((call_iff imported).mp run).1
  traps _ _ _ impossible := impossible.elim

private theorem bounded_step {x y : StructuredWasmState Host} {b : StructuredWasmState Unit}
    (rel : Related T m R x b)
    (step : StructuredWasmStep m env x y)
    (cursor : y.store.host.runtime.heap.heapCursor < UInt32.size) :
    StructuredWasmStep m (boundedEnv env) x y := by
  cases step with
  | @atomic fuel _ _ _ _ _ _ _ atomic executed =>
    obtain ⟨_, _, _⟩ := b
    obtain ⟨_, _, ctrl, _⟩ := rel
    cases ctrl with
    | running _ code =>
      cases code with
      | plain p _ =>
        apply StructuredWasmStep.atomic (fuel := fuel) atomic
        cases p <;> cases fuel <;> rw [execOne.eq_def] at executed ⊢ <;> exact executed
      | _ => exact atomic.elim
  | importedCall imp exec =>
    exact .importedCall imp ((call_iff imp).mpr ⟨exec, cursor⟩)
  | enterCall h g => exact .enterCall h g
  | enterIffThen h => exact .enterIffThen h
  | enterIffElse => exact .enterIffElse
  | enterBlock => exact .enterBlock
  | enterLoop => exact .enterLoop
  | leaveLabel => exact .leaveLabel
  | leaveLoop => exact .leaveLoop
  | leaveCall => exact .leaveCall
  | beginBreak => exact .beginBreak
  | breakLabelZero => exact .breakLabelZero
  | breakLabelSucc => exact .breakLabelSucc
  | breakLoopZero => exact .breakLoopZero
  | breakLoopSucc => exact .breakLoopSucc
  | beginReturn => exact .beginReturn
  | returnLabel => exact .returnLabel
  | returnLoop => exact .returnLoop
  | returnCall => exact .returnCall
  | haltFallthrough => exact .haltFallthrough
  | haltReturn => exact .haltReturn

theorem leg_of_cursor {E B : Type} {o : Observer E B}
    {start : StructuredWasmState Unit} {x : StructuredWasmState Unit × Nat}
    {u v : StructuredWasmState Host}
    (link : Linked T m n (boundedEnv env) R (shows o) (fun _ => False) (fun _ => False))
    (emitted : Emitted n) (here : At T m n R o start u x) (supply : Supplied m u)
    (step : StructuredWasmStep m env u v) (cursor : v.store.host.runtime.heap.heapCursor < UInt32.size) :
    ∃ y, At T m n R o start v y ∧ Leg o n start x y := by
  rcases link.leg emitted here supply (bounded_step here.related step cursor) with leg | out
  · exact leg
  · obtain ⟨_, _, _, _, _, impossible, _⟩ := out
    exact impossible.elim

end FirTalos.Linking.Headroom

namespace FirTalos.Linking.Headroom

open Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport

variable {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {tgt : TargetOracle}

private theorem clean_run {a : StructuredWasmState Host} {m : Wasm.Module}
    {env : HostEnv Host} {c : HostedOutcome}
    (bound : ∀ i, Bounded (atTime (returnMachine cache (hostedServices.trap tgt) m env) a i))
    (run : TraceRuns (returnMachine cache (hostedServices.trap tgt) m env)
      hostedTrace hostedWorld a c) :
    c.isSafe ∧ ∀ i s, c ≠ (hostedIdeal cache (hostedServices.trap tgt)).classify i s := by
  have ok : (match c with
    | .terminates .. | .silentDiverges .. | .reacts .. => True
    | _ => False) := by
    cases run with
    | @finite k _ h =>
      have fit := bound k
      rw [h] at fit
      cases c <;> trivial
    | @infinite states _ path shown =>
      cases c <;> trivial
  constructor
  · cases c <;> trivial
  intro i s
  change c ≠ classifyHeapTrap (viewEvents id) (hostedServices.trap tgt) i s
  rcases classifyHeapTrap_cases (viewEvents id) (hostedServices.trap tgt) s with e | ⟨_, e⟩
  · rw [e i]
    simp only [hostedServices]
    split <;> intro eq <;> subst c <;> exact ok
  · rw [e i]
    intro eq
    subst c
    exact ok

/-- Use a real run throughout. Its cursor bound makes the restricted
host table applicable whenever the linker consumes a successful call. -/
theorem bounded_no_exhaust {a : StructuredWasmState Host} {b : StructuredWasmState Unit}
    {T : Table} {n : Wasm.Module} {R : Store Host → Store Unit → Prop}
    {o : Observer Observed RawTargetResult} {d : RawTargetBehavior}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (link : Linked T hosted.adapted.wasmModule n (boundedEnv hosts.env) R (shows o)
      (fun _ => False) (fun _ => False))
    (emitted : Emitted n)
    (entry : Related T hosted.adapted.wasmModule R a b)
    (fit : Fits b)
    (noFull : ∀ {s t}, R s t → ¬ o.full t)
    (noReturn : ∀ {s t vs tr w e}, R s t → o.returned t vs ≠ .exhausted tr w e)
    (enough : ∀ i s, atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule hosts.env) a i = .inr s → Supplied hosted.adapted.wasmModule s)
    (bound : ∀ i, Bounded (atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule hosts.env) a i))
    (binary : o.Runs n b d) : ∀ tr w e, d ≠ .exhausted tr w e := by
  obtain ⟨out, run⟩ := HostedRuntimeLaws.resolvedHostedTraceRuns_total
    (terminal := readReturn cache)
    (classifyTrap := classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
    hosted.adaptedFromSource resolved a
  obtain ⟨safe, ordinary⟩ := clean_run bound run
  refine not_exhausted_of_leg (p := hostedIdeal cache (hostedServices.trap tgt))
    (env := hosts.env) (c := out) entry fit ?_ noFull noReturn run safe ordinary binary
  intro i s t x atS here next
  have fitNext := bound (i+1)
  rw [atTime_succ, ← hostedIdeal_step_eq, atS] at fitNext
  change (hostedIdeal cache (hostedServices.trap tgt)).step _ _ i s = .inr t at next
  simp only [next] at fitNext
  exact leg_of_cursor link emitted here (enough i s atS)
    (HostedTrace.targetStepWithTerminal_sound next) fitNext

end FirTalos.Linking.Headroom
