module

public import FirTalos.HostedClosureCode
public import FirTalos.HostedClosureMachine
public import FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedTrace

/-!
# No other call during a closure application

A match takes all captures of a closure at once, and the host counts the projections that the emitted code still makes.
`idle_at_call` says that this count is 0 whenever the code calls another import. So a host does not need to keep the
state of an application over such a call.

The proof reads the code and not the source. After a match the code makes one projection for each parameter that is not
erased (`WasmPacks`). The host has counted the captures of the descriptor that are not erased. The two numbers agree
if the descriptor fits the function, and the guard `strictIn (TablesFit program)` accepts a match only then.

The guard `strict` is not enough. A run can go on after the source has stopped, for example because a projected field
does not have the type that the program declares. A host may then return any object, also a closure with
a descriptor that does not fit its function. `HostedClosureIdleCheck` runs such a program.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ClosureShapes

open Lean (FVarId Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.HostedTrace FirTalos.HostedSteps
open FirTalos.Simulation
open private execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace

variable {program : ImpureProgram} {store after : Wasm.Store Host} {args values : List Wasm.Value} {f : Name}
  {arity fixed n : Nat} {base : Wasm.HostFn Host}

/-! ## What a call does to the number of pending projections -/

private theorem begin_remaining {r r' : MemoryState × ReleasedBlockIndex} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {a : Word32} {app : ClosureApplication} {left : Nat} {md : ClosureMetadata}
    (read : readClosureMetadata r.1 dispatch descriptors a = .ok md)
    (begun : beginApplicationIn r dispatch descriptors a = .ok (r', app, left)) :
    left = projectedCaptures md.captureKinds := by
  unfold beginApplicationIn at begun
  rw [read] at begun
  cases take : takeClosureApplication r.1 dispatch descriptors a with
  | error => rw [take] at begun; cases begun
  | ok out =>
    rw [take] at begun
    simp only [bind, Except.bind, pure, Except.pure] at begun
    split at begun
    · cases begun; rfl
    · split at begun
      · next zero => cases begun; exact zero.symm
      · split at begun <;> cases begun
        rfl

/-- **A test of a closure.** If it does not match, nothing is pending. If it matches, as many projections are pending as
the row makes. -/
theorem match_pending (unique : program.NamesUnique) (count : Projections program f fixed n)
    (ran : ((Hosting.lists (.strictIn (TablesFit program))).wrap (.closureMatches f arity fixed)
      { base with invoke := closureMatchesReuse f arity fixed }).invoke store args = .Return values after) :
    ∃ v, values = [.i32 v] ∧ ((v = 0 ∧ after.host.closureRemaining = 0) ∨ (v ≠ 0 ∧ after.host.closureRemaining = n)) := by
  obtain ⟨⟨tables, h, am, rel, ⟨idle, dispatch, descriptors, w, l, c, f', arity', xs, rfl, val, live, shape, takes⟩, fits⟩,
    ran⟩ := Hosting.justifiedIn_of_returns ran
  obtain ⟨md, view⟩ := rel.heap.read_closure val live shape takes.1
  have test := view.matches f arity fixed
  have read := view.read
  rw [← dispatch, ← descriptors] at test read
  unfold closureMatchesReuse at ran
  simp only [clearFailure, Word32.ofUInt32_ofNat_value] at ran
  rw [test] at ran
  by_cases yes : (f' == f && arity' == arity && xs.size == fixed) = true
  · have same : f' = f ∧ xs.size = fixed := by
      simp only [Bool.and_eq_true, beq_iff_eq] at yes
      exact ⟨yes.1.1, yes.2⟩
    obtain ⟨rfl, rfl⟩ := same
    simp only [yes, ↓reduceIte, show ((1 : UInt32) == 0) = false from rfl, Bool.false_eq_true, idle, ne_eq,
      not_true_eq_false] at ran
    cases begun : beginApplicationIn (store.host.runtime.heap, store.host.runtime.heap.released) store.host.closureDispatch
        store.host.closureDescriptors w with
    | error => rw [begun] at ran; cases ran
    | ok out =>
      rw [begun] at ran
      cases ran
      refine ⟨_, rfl, .inr ⟨by decide, ?_⟩⟩
      have packed := shape_of_view rel.heap val live shape view
      obtain ⟨d, mem, name, params, kinds, rfl⟩ := count
      cases found : program.findDecl? f' with
      | none =>
        have := Array.find?_eq_none.mp found d mem
        simp [name] at this
      | some d' =>
        have name' : d'.name = f' := by simpa using Array.find?_some found
        cases same_decl unique mem (Array.mem_of_find?_eq_some found) (name.trans name'.symm)
        obtain ⟨params', kinds', fit⟩ := fits rfl found packed
        cases Option.some.inj (kinds.symm.trans kinds')
        rw [← view.count, projects_count fit]
        have := begin_remaining (r := (store.host.runtime.heap, store.host.runtime.heap.released)) read begun
        exact this
  · simp only [yes, Bool.false_eq_true, ↓reduceIte, show ((0 : UInt32) == 0) = true from rfl] at ran
    cases ran
    exact ⟨_, rfl, .inl ⟨rfl, idle⟩⟩

/-- **A projection.** One less is pending. -/
theorem proj_pending {index : Nat} {kind : AbiKind}
    (ran : closureProjReuse f arity fixed index kind store args = .Return values after) :
    store.host.closureRemaining = after.host.closureRemaining + 1 := by
  unfold closureProjReuse at ran
  dsimp only at ran
  split at ran
  · split at ran
    · next remaining _ pending =>
      split at ran
      · split at ran
        · next zero =>
          split at ran <;> cases ran
          exact pending
        · cases ran
          exact pending
      · cases ran
    · cases ran
  · cases ran
  · cases ran

/-- Every other operation keeps the number. -/
theorem other_pending {op : RuntimeOp} (other : isApplication op = false) (found : reusingFn? op = some base)
    (ran : base.invoke store args = .Return values after) :
    after.host.closureRemaining = store.host.closureRemaining := by
  have same := other_count other found store.host.closureRemaining store args
  rw [show withCount store.host.closureRemaining store = store from rfl, ran] at same
  exact congrArg (fun r => match r with | .Return _ out => out.host.closureRemaining | _ => 0) same

/-! ## The invariant -/

variable {source : Fir.Wasm.Module} {imports : Array Import}

/-- The state of the application against the code that comes next: `rem` projections are pending, and the code starts
with as many. Before the branch of a row the result of the test is on the stack. -/
def ControlIdle (program : ImpureProgram) (imports : Array Import) (rem : Nat) : StructuredWasmControl → Prop
  | .running locals code =>
    (∃ loads body, code = loads ++ body ∧ WasmLoads imports rem loads ∧ WasmPacks program imports body) ∨
    ∃ n loads body other rest v vs, code = .iff 0 0 (loads ++ body) other :: rest ∧ WasmLoads imports n loads ∧
      WasmPacks program imports body ∧ WasmPacks program imports other ∧ WasmPacks program imports rest ∧
      locals.values = .i32 v :: vs ∧ ((v = 0 ∧ rem = 0) ∨ (v ≠ 0 ∧ rem = n))
  | _ => rem = 0

/-- The code that a frame resumes. -/
def FrameIdle (program : ImpureProgram) (imports : Array Import) : StructuredWasmFrame → Prop
  | .label _ _ rest | .call _ _ _ rest => WasmPacks program imports rest
  | .loop _ _ _ body rest => WasmPacks program imports body ∧ WasmPacks program imports rest

structure StateIdle (program : ImpureProgram) (imports : Array Import) (s : StructuredWasmState Host) : Prop where
  control : ControlIdle program imports s.store.host.closureRemaining s.control
  frames : ∀ frame ∈ s.frames, FrameIdle program imports frame

private theorem ControlIdle.packs {locals : Wasm.Locals} {code : Wasm.Program} {rem : Nat} (idle : rem = 0)
    (packs : WasmPacks program imports code) : ControlIdle program imports rem (.running locals code) :=
  .inl ⟨[], code, rfl, idle ▸ .nil, packs⟩

/-- What the first instruction can be, and the state after it. -/
private inductive Front (program : ImpureProgram) (imports : Array Import) (rem : Nat) (locals : Wasm.Locals) :
    Wasm.Instruction → Wasm.Program → Prop
  | proj {l row f arity fixed i k n rest} : imports[l]? = some row → row.key = .runtime (.closureProj f arity fixed i k) →
      ProjectedKind k → rem = n + 1 → (∀ locals', ControlIdle program imports n (.running locals' rest)) →
      Front program imports rem locals (.call l) rest
  | quiet {i rest} : (∀ l, i ≠ .call l) → (∀ p q b x y, i ≠ .block p q b x y) → (∀ p q b x y, i ≠ .loop p q b x y) →
      (∀ p q a b x y, i ≠ .iff p q a b x y) → (hostedAtomic i = true ∨ rem = 0) →
      (∀ locals', ControlIdle program imports rem (.running locals' rest)) → Front program imports rem locals i rest
  | called {l rest} : rem = 0 → Ordinary imports l → WasmPacks program imports rest →
      Front program imports rem locals (.call l) rest
  | inBlock {b rest} : rem = 0 → WasmPacks program imports b → WasmPacks program imports rest →
      Front program imports rem locals (.block 0 0 b) rest
  | inLoop {b rest} : rem = 0 → WasmPacks program imports b → WasmPacks program imports rest →
      Front program imports rem locals (.loop 0 0 b) rest
  | branch {a b rest} : rem = 0 → WasmPacks program imports a → WasmPacks program imports b →
      WasmPacks program imports rest → Front program imports rem locals (.iff 0 0 a b) rest
  | row {l row f arity fixed n loads body other c} : rem = 0 → imports[l]? = some row →
      row.key = .runtime (.closureMatches f arity fixed) → Projections program f fixed n → WasmLoads imports n loads →
      WasmPacks program imports body → WasmPacks program imports other → WasmPacks program imports c →
      Front program imports rem locals (.call l) (.iff 0 0 (loads ++ body) other :: c)
  | tested {n loads body other rest v vs} : WasmLoads imports n loads → WasmPacks program imports body →
      WasmPacks program imports other → WasmPacks program imports rest → locals.values = .i32 v :: vs →
      ((v = 0 ∧ rem = 0) ∨ (v ≠ 0 ∧ rem = n)) → Front program imports rem locals (.iff 0 0 (loads ++ body) other) rest

private theorem ControlIdle.front {locals : Wasm.Locals} {i : Wasm.Instruction} {rest : Wasm.Program} {rem : Nat}
    (h : ControlIdle program imports rem (.running locals (i :: rest))) : Front program imports rem locals i rest := by
  rcases h with ⟨loads, body, eq, loads', packs⟩ | ⟨n, loads, body, other, c, v, vs, eq, h1, h2, h3, h4, h5, h6⟩
  · cases loads' with
    | nil =>
      cases (show _ = body from eq)
      cases packs with
      | quiet h1 h2 h3 h4 packs => exact .quiet h1 h2 h3 h4 (.inr rfl) fun _ => .packs rfl packs
      | called h packs => exact .called rfl h packs
      | inBlock h packs => exact .inBlock rfl h packs
      | inLoop h packs => exact .inLoop rfl h packs
      | branch h h' packs => exact .branch rfl h h' packs
      | row h1 h2 h3 h4 h5 h6 h7 => exact .row rfl h1 h2 h3 h4 h5 h6 h7
    | const more => cases eq; exact .quiet nofun nofun nofun nofun (.inl rfl) fun _ => .inl ⟨_, _, rfl, more, packs⟩
    | get more => cases eq; exact .quiet nofun nofun nofun nofun (.inl rfl) fun _ => .inl ⟨_, _, rfl, more, packs⟩
    | proj at_ key kind more => cases eq; exact .proj at_ key kind rfl fun _ => .inl ⟨_, _, rfl, more, packs⟩
  · cases eq
    exact .tested h1 h2 h3 h4 h5 h6

private theorem ControlIdle.done {locals : Wasm.Locals} {rem : Nat}
    (h : ControlIdle program imports rem (.running locals [])) : rem = 0 := by
  rcases h with ⟨loads, body, eq, loads', packs⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩
  · cases loads' <;> first | rfl | cases eq
  · cases eq

variable {spell : Name → String} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}

private theorem guarded {guard : CallGuard} {op : RuntimeOp} {hf : Wasm.HostFn Host}
    (selected : hostFnIn? (.lists guard) op = some hf) :
    ∃ base, reusingFn? op = some base ∧ (Hosting.lists guard).wrap op base = hf :=
  Option.map_eq_some_iff.mp selected

/-- The host function of an import. -/
private theorem function_at {hosting : Hosting} (resolved : resolveHostsIn hosting source = .ok hosts) {l : Nat} {row : Import}
    (at_ : source.imports[l]? = some row) {hf : Wasm.HostFn Host} (found : hosts.env.funcs[l]? = some hf) :
    (∀ op, row.key = .runtime op → hostFnIn? hosting op = some hf ∧ row.signature = op.signature) ∧
      ∀ name, row.key = .external name → ∀ {store after : Wasm.Store Host} {args values : List Wasm.Value},
        hf.invoke store args = .Return values after → after.host.closureRemaining = store.host.closureRemaining := by
  have same : ∀ {host : ResolvedHost}, hosts.hosts[l]? = some host → host.function = hf := fun {host} here => by
    have : hosts.env.funcs[l]? = some host.function := by
      show (hosts.hosts.map (·.function))[l]? = _
      rw [List.getElem?_map, here]
      rfl
    exact Option.some.inj (this.symm.trans found)
  refine ⟨fun op key => ?_, fun name key store after args values ran => ?_⟩
  · obtain ⟨host, here, selected, signature⟩ := resolveHostsIn_runtime_at resolved at_ key
    exact ⟨same here ▸ selected, signature⟩
  · obtain ⟨types, result, host, _, _, _, here, function⟩ := resolveHostsIn_external_at resolved at_ key
    rw [← same here, function] at ran
    cases result with
    | none =>
      unfold externalVoidFn externalVoidStep at ran
      dsimp only at ran
      repeat' split at ran
      all_goals cases ran
      rfl
    | some k =>
      unfold externalFn externalStep at ran
      dsimp only at ran
      repeat' split at ran
      all_goals cases ran
      rfl

/-- **One step keeps the invariant.** -/
theorem StateIdle.step (unique : program.NamesUnique)
    (adapted : adapt source spell = .ok target) (packs : ∀ g ∈ target.wasmModule.funcs, WasmPacks program source.imports g.body)
    (resolved : resolveHostsIn (.lists (.strictIn (TablesFit program))) source = .ok hosts) {k : Nat}
    {st next : StructuredWasmState Host} (h : StateIdle program source.imports st)
    (step : returnMachine cache trap target.wasmModule hosts.env k st = .inr next) :
    StateIdle program source.imports next := by
  rcases st with ⟨store, ctrl, frames⟩
  obtain ⟨control, around⟩ := h
  have tail : ∀ {fr frs}, frames = fr :: frs → FrameIdle program source.imports fr ∧
      ∀ frame ∈ frs, FrameIdle program source.imports frame := fun e => by
    subst e
    exact ⟨around _ (by simp), fun x mem => around x (by simp [mem])⟩
  unfold returnMachine targetStepWithTerminal at step
  dsimp only at step control
  split at step
  · cases step
  · cases step
  · cases step; exact ⟨control.done, around⟩
  · cases step; exact ⟨.packs control.done (tail rfl).1, (tail rfl).2⟩
  · cases step; exact ⟨.packs control.done (tail rfl).1.2, (tail rfl).2⟩
  · cases step; exact ⟨.packs control.done (tail rfl).1, (tail rfl).2⟩
  · cases step; exact ⟨control, around⟩
  · cases step; exact ⟨control, (tail rfl).2⟩
  · cases step; exact ⟨control, (tail rfl).2⟩
  · cases step; exact ⟨.packs control (tail rfl).1, (tail rfl).2⟩
  · cases step; exact ⟨.packs control (tail rfl).1, (tail rfl).2⟩
  · cases step; exact ⟨control, (tail rfl).2⟩
  · cases step; exact ⟨.packs control (tail rfl).1.1, around⟩
  · cases step; exact ⟨control, (tail rfl).2⟩
  · cases step
  · cases step
    cases control.front with
    | quiet _ h => exact absurd rfl (h _ _ _ _ _)
    | inBlock idle body rest => exact ⟨.packs idle body, List.forall_mem_cons.mpr ⟨rest, around⟩⟩
  · cases step
  · cases step
    cases control.front with
    | quiet _ _ h => exact absurd rfl (h _ _ _ _ _)
    | inLoop idle body rest => exact ⟨.packs idle body, List.forall_mem_cons.mpr ⟨⟨body, rest⟩, around⟩⟩
  · cases step
  · next locals p r thenBody elseBody rest =>
    split at step
    · next v vs values =>
      cases control.front with
      | quiet _ _ _ h => exact absurd rfl (h _ _ _ _ _ _)
      | branch idle first second rest =>
        split at step <;> cases step
        · exact ⟨.packs idle second, List.forall_mem_cons.mpr ⟨rest, around⟩⟩
        · exact ⟨.packs idle first, List.forall_mem_cons.mpr ⟨rest, around⟩⟩
      | tested loads body other rest top pending =>
        cases top.symm.trans values
        split at step
        · next zero =>
          cases step
          exact ⟨.packs (pending.elim (·.2) fun no => absurd zero no.1) other, List.forall_mem_cons.mpr ⟨rest, around⟩⟩
        · next one =>
          cases step
          obtain rfl := pending.elim (fun no => absurd no.1 one) (·.2)
          exact ⟨.inl ⟨_, _, rfl, loads, body⟩, List.forall_mem_cons.mpr ⟨rest, around⟩⟩
    · cases step
  · cases step
  · cases step
    cases control.front with
    | quiet _ _ _ _ idle => exact ⟨idle.resolve_left nofun, around⟩
  · cases step
    cases control.front with
    | quiet _ _ _ _ idle => exact ⟨idle.resolve_left nofun, around⟩
  · next locals l rest =>
    have imports_ : target.wasmModule.imports = source.imports.toList.map importDecl := adapted_imports adapted
    cases imp : target.wasmModule.imports[l]? with
    | some decl =>
      rw [imp] at step
      obtain ⟨row, at_, shape⟩ : ∃ row, source.imports[l]? = some row ∧ decl = importDecl row := by
        rw [imports_, List.getElem?_map, Array.getElem?_toList] at imp
        obtain ⟨row, at_, same⟩ := Option.map_eq_some_iff.mp imp
        exact ⟨row, at_, same.symm⟩
      cases ran : Wasm.execOne 1 target.wasmModule store locals (.call l) hosts.env with
      | Fallthrough nextStore nextLocals =>
        rw [ran] at step
        cases step
        cases found : hosts.env.funcs[l]? with
        | none => simp [Wasm.execOne.eq_def, Wasm.run.eq_def, imp, found] at ran
        | some hf =>
          simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imp, found] at ran
          cases inv : hf.invoke store (locals.values.take decl.params.length).reverse with
          | Return vs out =>
            rw [inv] at ran
            dsimp only at ran
            obtain ⟨runtime, external⟩ := function_at resolved at_ found
            cases control.front with
            | quiet h => exact absurd rfl (h _)
            | proj at_' key _ count more =>
              cases Option.some.inj (at_.symm.trans at_')
              obtain ⟨base, picked, rfl⟩ := guarded (runtime _ key).1
              obtain ⟨plain, _, rfl⟩ := Option.map_eq_some_iff.mp picked
              have less := proj_pending (Hosting.wrap_returns inv).2
              have left : out.host.closureRemaining = _ := Nat.succ.inj (less.symm.trans count)
              cases ran
              exact ⟨left ▸ more _, around⟩
            | called idle ordinary packs =>
              have kept : out.host.closureRemaining = store.host.closureRemaining := by
                cases key : row.key with
                | external name => exact external name key inv
                | runtime op =>
                  obtain ⟨base, picked, rfl⟩ := guarded (runtime op key).1
                  have other : isApplication op = false := by
                    obtain ⟨no, no'⟩ := ordinary row at_ op key
                    cases op <;> first | rfl | exact absurd rfl (no _ _ _) | exact absurd rfl (no' _ _ _ _ _)
                  exact other_pending other picked (Hosting.wrap_returns inv).2
              cases ran
              exact ⟨.packs (kept.trans idle) packs, around⟩
            | row idle at_' key count loads body other rest =>
              cases Option.some.inj (at_.symm.trans at_')
              obtain ⟨base, picked, rfl⟩ := guarded (runtime _ key).1
              obtain ⟨plain, _, rfl⟩ := Option.map_eq_some_iff.mp picked
              obtain ⟨v, rfl, pending⟩ := match_pending unique count inv
              have one : decl.results.length = 1 := by
                rw [shape, importDecl, (runtime _ key).2]
                simp [RuntimeOp.signature]
              cases ran
              exact ⟨.inr ⟨_, _, _, _, _, v, _, rfl, loads, body, other, rest, by rw [one]; rfl, pending⟩, around⟩
          | Trap => rw [inv] at ran; cases ran
          | Throw => rw [inv] at ran; cases ran
      | _ => rw [ran] at step; cases step
    | none =>
      rw [imp] at step
      dsimp only at step
      have none_ : source.imports[l]? = none := by
        rw [imports_, List.getElem?_map, Array.getElem?_toList] at imp
        exact Option.map_eq_none_iff.mp imp
      cases found : target.wasmModule.funcs[l - target.wasmModule.imports.length]? with
      | some g =>
        rw [found] at step
        cases step
        cases control.front with
        | quiet h => exact absurd rfl (h _)
        | proj at_ => rw [none_] at at_; cases at_
        | row _ at_ => rw [none_] at at_; cases at_
        | called idle _ rest =>
          exact ⟨.packs idle (packs g (List.mem_of_getElem? found)), List.forall_mem_cons.mpr ⟨rest, around⟩⟩
      | none => rw [found] at step; cases step
  · next locals i rest _ _ _ _ _ _ _ _ _ =>
    split at step
    · next atomic =>
      cases ran : Wasm.execOne 1 target.wasmModule store locals i hosts.env with
      | Fallthrough nextStore nextLocals =>
        rw [ran] at step
        cases step
        have host := execOne_hostedAtomic_preserves_host atomic ran
        cases control.front with
        | quiet _ _ _ _ _ more => exact ⟨by dsimp only; rw [host]; exact more _, around⟩
        | _ => cases atomic
      | _ => rw [ran] at step; cases step
    · cases step

/-- **No other call during a closure application.** Every run of a compiled module with the guard
`strictIn (TablesFit program)` calls an import other than the projection of a capture only with no projection pending.
The run need not start from a legal input. -/
theorem idle_at_call {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend program entries entry) (unique : program.NamesUnique)
    (resolved : resolveHostsIn (.lists (.strictIn (TablesFit program))) art.artifact.symbolic = .ok hosts)
    {start : TargetInit} {externals : ConcreteExternalImpl} {g : Wasm.Function} {j : Nat}
    (at_ : art.artifact.adapted.wasmModule.funcs[j]? = some g)
    {i : Nat} {s : StructuredWasmState Host}
    (reached : atTime (returnMachine cache trap art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact start externals) g start) i = .inr s)
    {t : Wasm.Locals} {l : Nat} {rest : Wasm.Program} {row : Import} (control : s.control = .running t (.call l :: rest))
    (found : art.artifact.symbolic.imports[l]? = some row)
    (other : ∀ {f arity fixed i k}, row.key = .runtime (.closureProj f arity fixed i k) → ¬ ProjectedKind k) : s.store.host.closureRemaining = 0 := by
  have adapted := art.artifact.adaptedFromSource
  have packs := wasmPacks_of_adapt (packs_of_compile art) adapted
  have all : ∀ {i s}, atTime (returnMachine cache trap art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact start externals) g start) i = .inr s →
      StateIdle program art.artifact.symbolic.imports s := by
    intro i
    induction i with
    | zero =>
      intro s now
      cases now
      exact ⟨.packs (initializeInstance_closures ..).1 (packs g (List.mem_of_getElem? at_)), nofun⟩
    | succ i ih =>
      intro s now
      rw [atTime_succ] at now
      cases before : atTime (returnMachine cache trap art.artifact.adapted.wasmModule hosts.env)
          (entryFrame (initializeInstance art.artifact start externals) g start) i with
      | inl => rw [before] at now; cases now
      | inr mid => rw [before] at now; exact (ih before).step unique adapted packs resolved now
  have here := (all reached).control
  rw [control] at here
  cases here.front with
  | quiet h => exact absurd rfl (h _)
  | called idle => exact idle
  | row idle => exact idle
  | proj at_ key kind =>
    cases Option.some.inj (found.symm.trans at_)
    exact absurd kind (other key)

end FirTalos.ClosureShapes
