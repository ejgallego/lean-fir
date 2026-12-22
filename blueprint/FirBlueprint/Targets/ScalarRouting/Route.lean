import FirBlueprint.Targets.ScalarRouting.Examples

open Lean Lean.Compiler Lean.Elab Command
open Fir.LeanIR Fir.LeanIR.Impure Fir.LeanIR.Impure.NamedProgress
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.SourceFuel

/-!
# A captured recursive call

The false branch returns x immediately. The call with only the first
flag set exchanges x and y, then returns through a real caller frame.
With both flags set the program recursively exchanges the two words forever.
-/

namespace Fir.Scalar.Examples.Route

@[noinline] partial def routeOrSpin (go again : Bool) (x y : UInt64) : UInt64 :=
  if go then routeOrSpin again again y x else x

run_cmd do
  let a ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``routeOrSpin
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact `Fir.Scalar.Examples.Route.prog a

attribute [local cbv_eval] FirBlueprint.Targets.NameSpelling.toString_eval
set_option maxRecDepth 7800
set_option maxHeartbeats 2600000

noncomputable def sourceDecl := (prog.findDecl? ``routeOrSpin).get (by rfl)
noncomputable def sourceBody : LCNF.Code .impure :=
  (match sourceDecl.value with
    | .code c => some c
    | _ => none).get (by rfl)

/-- Only the self-permuting call needs a separate invariant. -/
inductive Requests : Calls where
  | spin (x y : UInt64) : Requests ``routeOrSpin (args true true x y) (fun _ => False)

theorem capturedValid : Valid prog Requests := by
  intro name inputs result h
  cases h with
  | spin x y =>
    let env : Env := [(slotId 4, word y), (slotId 3, word x),
                      (slotId 2, bit true), (slotId 1, bit true)]
    refine ⟨sourceDecl, sourceBody, env, rfl, rfl, Nat.zero_lt_succ 3, rfl, rfl, ?_⟩
    apply Block.branch (tag := 1) rfl rfl
    exact Block.call rfl (by cbv) (.spin y x) (fun _ => False.elim)

theorem admitted : admitSource prog ``routeOrSpin = true ∧ accepts prog [0, 1] = true := by cbv
theorem result : effectiveDeclarationResultKind? sourceDecl = some .uint64 := by cbv
theorem encodedAll (a b : Bool) (x y : UInt64) :
    freshInputs? prog sourceDecl (args a b x y) = some (wire a b x y) := by
  cases a <;> cases b <;> cbv

theorem immediate (x y : UInt64) (b : Bool) :
    runProgram 4 rejectExternals prog ``routeOrSpin (args false b x y) =
      .done ⟨.returned (word x), [], 0, #[]⟩ := by cases b <;> rfl

theorem resumed (x y : UInt64) :
    runProgram 9 rejectExternals prog ``routeOrSpin (args true false x y) =
      .done ⟨.returned (word y), [], 0, #[]⟩ := by cbv

def caller (x y : UInt64) : Env :=
  [(slotId 4, word y), (slotId 3, word x), (slotId 2, bit false), (slotId 1, bit true)]

noncomputable def staged (x y : UInt64) : MachineState :=
  { program := prog
    control := .invokeName ``routeOrSpin (args false false y x)
    env := caller x y
    frames := [.bind (slotId 5) (.return (slotId 5)) (caller x y) []] }

noncomputable def entered (x y : UInt64) : MachineState :=
  { program := prog
    control := .code sourceBody
    env := [(slotId 4, word x), (slotId 3, word y), (slotId 2, bit false), (slotId 1, bit false)]
    frames := [.bind (slotId 5) (.return (slotId 5)) (caller x y) []] }

noncomputable def back (x y : UInt64) : MachineState :=
  { program := prog
    control := .code (.return (slotId 5))
    env := (slotId 5, word y) :: caller x y }

theorem atCall (x y : UInt64) :
    runProgram 3 rejectExternals prog ``routeOrSpin (args true false x y) =
      .outOfFuel (staged x y) := by cbv

/-- Physical locals in the child are the permuted operands. On resumption
the caller has both original words and the reply in the fifth slot. -/
def Swapped (c : UnifiedCompilation) (st : _root_.Wasm.Store Host) (index : Nat) (fn : _root_.Wasm.Function)
    (x y : UInt64) : Prop :=
  Resumption prog ``routeOrSpin (args true false x y) c st index fn (wire true false x y) ``routeOrSpin
    (args false false y x) (staged x y) (entered x y) (back x y) .uint64 (word y) (word y)
    (fun l => l.get 0 = some (.i32 0) ∧ l.get 1 = some (.i32 0) ∧
      l.get 2 = some (.i64 y) ∧ l.get 3 = some (.i64 x))
    (fun l => l.get 0 = some (.i32 1) ∧ l.get 1 = some (.i32 0) ∧
      l.get 2 = some (.i64 x) ∧ l.get 3 = some (.i64 y) ∧ l.get 4 = some (.i64 y))

theorem swap {c st index fn x y} (ok : checkUnifiedCompilation prog = .ok c)
    (proof : Preserves prog ``routeOrSpin c st index fn .uint64 (args true false x y)
      (wire true false x y)) : Swapped c st index fn x y := by
  have order : (checkUnifiedCompilation prog).toOption.map (layout ·.symbolic) = some true := by cbv
  rw [ok] at order
  have slots : layout c.symbolic = true := Option.some.inj order
  apply resumption (child := entered x y) (back := back x y)
    proof slots (resumed x y) rfl (n := 2) (atCall x y) rfl (by cbv) ⟨_, rfl⟩
    (by cbv) ⟨_, rfl⟩ (y := {entered x y with control := .yielded (word y)})
    (by cbv) rfl rfl (by cbv)
  · intro w f l mem aligned
    exact ⟨getByte slots mem aligned (i := 0) (b := false) (by decide) rfl,
      getByte slots mem aligned (i := 1) (b := false) (by decide) rfl,
      getWord slots mem aligned (i := 2) (by decide) rfl,
      getWord slots mem aligned (i := 3) (by decide) rfl⟩
  · intro w f l mem aligned
    exact ⟨getByte slots mem aligned (i := 0) (b := true) (by decide) rfl,
      getByte slots mem aligned (i := 1) (b := false) (by decide) rfl,
      getWord slots mem aligned (i := 2) (by decide) rfl,
      getWord slots mem aligned (i := 3) (by decide) rfl,
      getWord slots mem aligned (i := 4) (by decide) rfl⟩

def turns (x y : UInt64) : Nat → UInt64 × UInt64
  | 0 => (x, y)
  | i+1 => let prev := turns x y i; (prev.2, prev.1)

private theorem again {s : MachineState} {x y}
    (program : s.program = prog)
    (ready : s.control = .invokeName ``routeOrSpin (args true true x y)) :
    ∃ t, run 3 rejectExternals s = .outOfFuel t ∧ t.program = prog ∧
      t.control = .invokeName ``routeOrSpin (args true true y x) ∧
      binds t.frames = binds s.frames + 1 := by
  rcases s with ⟨p, c, env, joins, frames, rt⟩
  dsimp only at program ready
  subst p c
  generalize eq : run 3 rejectExternals _ = r
  cbv at eq
  subst r
  exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem stages {x y n}
    {src : SourceRun rejectExternals}
    (all : ∀ n, runProgram n rejectExternals prog ``routeOrSpin (args true true x y) =
      .outOfFuel (src.state n)) :
    (src.state (3*n)).program = prog ∧
    (src.state (3*n)).control =
      .invokeName ``routeOrSpin (args true true (turns x y n).1 (turns x y n).2) ∧
    binds (src.state (3*n)).frames = n := by
  induction n with
  | zero =>
    have h : initialState prog ``routeOrSpin (args true true x y) {} = src.state 0 :=
      RunResult.outOfFuel.inj (all 0)
    rw [Nat.mul_zero, ← h]
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨s, eq, hp, hit, count⟩ := again ih.1 ih.2.1
    have runs := run_after_steps (exhausted_iff.mp (all (3*n))) 3
    rw [Nat.mul_succ]
    have same := RunResult.outOfFuel.inj ((all (3*n+3)).symm.trans (runs.trans eq))
    rw [same]
    exact ⟨hp, hit, count.trans (congrArg Nat.succ ih.2.2)⟩

private theorem inside {s : MachineState} {x y}
    (program : s.program = prog)
    (ready : s.control = .invokeName ``routeOrSpin (args true true x y))
    {r : Nat} (bound : r < 3) {t}
    (h : run r rejectExternals s = .outOfFuel t) (v : Value) :
    t.control ≠ .yielded v := by
  rcases s with ⟨p, c, env, joins, frames, rt⟩
  dsimp only at program ready
  subst p c
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl <;> cbv at h <;> cases h <;> nofun

/-- No activation in the spinning arm reaches a return. -/
private theorem pending {x y} {src : SourceRun rejectExternals}
    (all : ∀ n, runProgram n rejectExternals prog ``routeOrSpin (args true true x y) =
      .outOfFuel (src.state n)) (i : Nat) : Pending (afterEntry src) i := by
  rintro ⟨j, _, v, h, _⟩
  obtain ⟨program, ready, _⟩ := stages (n := (j+1)/3) all
  apply inside program ready (r := (j+1)%3) (by omega) (t := src.state (j+1)) _ v h
  have eq := run_after_steps (exhausted_iff.mp (all (3*((j+1)/3)))) ((j+1)%3)
  rw [show 3*((j+1)/3) + (j+1)%3 = j+1 by omega] at eq
  exact eq.symm.trans (all _)

private theorem actualArgs {k vs w x y}
    (related : ConstructorArgumentsRelated w k vs (args true true x y).toList) :
    vs = [.i32 1, .i32 1, .i64 x, .i64 y] := by
  change ConstructorArgumentsRelated _ _ _ [bit true, bit true, word x, word y] at related
  cases related with | cons a rest =>
  cases rest with | cons b rest =>
  cases rest with | cons c rest =>
  cases rest with | cons d rest =>
  cases rest
  rw [physicalByte a, physicalByte b, physicalWord c, physicalWord d]
  rfl

theorem actual {c : UnifiedCompilation} (ok : checkUnifiedCompilation prog = .ok c) :
    c.target.wasmModule.findExport (``routeOrSpin).toString = some 0 ∧
    c.target.wasmModule.imports = [] ∧
    FirTalos.callIndex? c.symbolic (.declaration sourceDecl.name) = some 0 := by
  have row : (checkUnifiedCompilation prog).toOption.map (fun a =>
      (a.target.wasmModule.findExport (``routeOrSpin).toString,
       a.target.wasmModule.imports.length,
       FirTalos.callIndex? a.symbolic (.declaration sourceDecl.name))) =
      some (some 0, 0, some 0) := by cbv
  rw [ok] at row
  simpa [Except.toOption] using row

/-- Ordered visits to the actual recursive entry. The sequence counts
calls separately from block labels. The callee receives both word
arguments, permuted at every descent. -/
def Repeated {target : FirTalos.AdaptedModule} {hosts} (dst : TargetRun target hosts)
    (fn : _root_.Wasm.Function) (x y : UInt64) : Prop :=
  ∃ j : Nat → Nat, ∀ n,
    let before := dst.state (j n)
    let after := dst.state (j n + 1)
    let next := turns x y (n+1)
    let vs : List _root_.Wasm.Value := [.i32 1, .i32 1, .i64 next.1, .i64 next.2]
    j n < j (n+1) ∧ before.store = (dst.state 0).store ∧ after.store = before.store ∧
    depth before.frames = n ∧ depth after.frames = n+1 ∧
    (∀ m ≥ j n + 1, after.frames <:+ (dst.state m).frames) ∧
    after.control = .running (fn.toLocals vs) fn.body ∧
    ∃ saved rest slot tail, before.control = .running saved (.call 0 :: .localSet slot :: tail) ∧
      saved.values = vs.reverse ++ rest ∧
      after.frames = .call 1 rest saved (.localSet slot :: tail) :: before.frames

theorem repeated {c : UnifiedCompilation} {f : _root_.Wasm.Function}
    {st : _root_.Wasm.Store Host} {x y : UInt64}
    {src : SourceRun rejectExternals} {dst : TargetRun c.target c.hosts}
    (ok : checkUnifiedCompilation prog = .ok c)
    (row : Export c ``routeOrSpin 0 f)
    (loop : Loop prog ``routeOrSpin c st 0 f .uint64 (args true true x y)
      (wire true true x y) src dst) : Repeated dst f x y := by
  obtain ⟨k, run, _⟩ := loop.matched
  refine ⟨fun n => k (3*n+2), ?_⟩
  intro n
  obtain ⟨_, call, count⟩ := stages (n := n+1) loop.source
  rw [Nat.mul_succ] at call count
  have live := run.link (3*n+2)
  have link := run.link (3*n+3)
  obtain ⟨one, ⟨hit⟩⟩ := run.enter (i := 3*n+2) call
  have index : hit.row.targetFunctionIndex = 0 := by
    have same : hit.decl = sourceDecl := Option.some.inj (hit.found.symm.trans rfl)
    have found := (actual ok).2.2
    rw [← same] at found
    exact Option.some.inj (hit.row.callIndexEq.symm.trans found)
  have selected : hit.row.targetFunction = f := by
    have found := hit.row.targetFunctionFound
    rw [index] at found
    exact Option.some.inj (found.symm.trans row.selected)
  have deep := (atCode link.paired hit.active).calls
  rw [hit.sameFrames] at deep
  have exactDepth : depth (dst.state (k (3*n+3))).frames = n+1 := deep.trans count
  have prev : depth (dst.state (k (3*n+2))).frames = n := by
    rw [hit.pushed] at exactDepth
    exact Nat.succ.inj exactDepth
  have further := (run.held hit.active (pending loop.source (3*n+3))).2
  have ops := actualArgs hit.related
  have entered := hit.entered
  have ready := hit.staged
  have saved := hit.pushed
  rw [selected, ops] at entered
  rw [index, ops] at ready
  rw [ops] at saved
  have next : 3*(n+1)+2 = 3*n+5 := by omega
  dsimp only
  rw [← one, next]
  have later := run.mono (3*n+3) (3*n+5) (by omega)
  rw [one] at later
  exact ⟨later, live.store, link.store.trans live.store.symm,
    prev, exactDepth, further, entered, _, _, _, _, ready, rfl, saved⟩

/-- Every typed input to the captured program. One compilation covers
immediate return, return after one recursive invocation, and infinite
recursion with alternating words on the same target path. -/
theorem verified :
    ∃ c, checkUnifiedCompilation prog = .ok c ∧
      ∃ f, Export c ``routeOrSpin 0 f ∧
      ∀ (host : ConcreteExternalImpl) (x y : UInt64),
      let st := initialStore c.symbolic c.target.wasmModule host
      (∀ b, Returns64 c st 0 (wire false b x y) x) ∧
      Swapped c st 0 f x y ∧
      Returns64 c st 0 (wire true false x y) y ∧
      ∃ src dst, Loop prog ``routeOrSpin c st 0 f .uint64 (args true true x y)
        (wire true true x y) src dst ∧
        Repeated dst f x y := by
  obtain ⟨c, i, fn, ok, row, all⟩ := checkedWords admitted rfl result encodedAll
  obtain ⟨exported, _, _⟩ := actual ok
  have i0 := Option.some.inj (row.exported.symm.trans exported)
  subst i
  refine ⟨c, ok, fn, row, ?_⟩
  intro host x y st
  have use := all host
  refine ⟨fun b => (use false b x y).2.returned64 (immediate x y b) rfl,
    swap ok (use true false x y).1,
    (use true false x y).2.returned64 (resumed x y) rfl, ?_⟩
  obtain ⟨src, dst, loop⟩ :=
    Preserves.loop (use true true x y).1 (NamedProgress.Valid.safe capturedValid (.spin x y) {})
  exact ⟨src, dst, loop, repeated ok row loop⟩

end Fir.Scalar.Examples.Route
