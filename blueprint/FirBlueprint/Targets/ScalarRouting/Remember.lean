import FirBlueprint.Targets.ScalarRouting.Examples

open Lean Lean.Compiler Lean.Elab Command
open Fir.LeanIR Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.SourceFuel

/-!
# Using a byte reply in a word-returning caller

The child accepts two flags and can recurse without returning. When
it returns, the caller must still have its two saved words and execute
the continuation that branches on the reply. Raw byte inputs also test
what happens when the caller has no branch for that reply.
-/

namespace Fir.Scalar.Examples.Remember

@[noinline] partial def testFlag (again choose : Bool) : Bool :=
  if again then testFlag again choose else choose

@[noinline] def remember (again choose : Bool) (x y : UInt64) : UInt64 :=
  let b := testFlag again choose
  if b then x else y

run_cmd do
  let e := ``remember
  let artifact ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry e
  let _ ← liftCoreM <|
    Fir.Compiler.Lcnf.Reify.defineArtifact `Fir.Scalar.Examples.Remember.prog artifact

set_option maxRecDepth 7800
set_option maxHeartbeats 3400000

noncomputable def remDecl := (prog.findDecl? ``remember).get (by rfl)
noncomputable def flagDecl := (prog.findDecl? ``testFlag).get (by rfl)
private def body? (d : LCNF.Decl .impure) : Option (LCNF.Code .impure) :=
  match d.value with
  | .code c => some c
  | _ => none

noncomputable def flagBody := (body? flagDecl).get (by rfl)

noncomputable def continuation : LCNF.Code .impure :=
  (match remDecl.value with
    | .code (.let _ tail) => some tail
    | _ => none).get (by rfl)

attribute [local cbv_eval] FirBlueprint.Targets.NameSpelling.toString_eval

theorem admitted : admitSource prog ``remember = true ∧ accepts prog [0, 1] = true := by cbv
theorem result : effectiveDeclarationResultKind? remDecl = some .uint64 := by cbv
theorem params :
    declarationParameterKinds? prog remDecl = some #[.uint8, .uint8, .uint64, .uint64] := by cbv

theorem returned (b : Bool) (x y : UInt64) :
    runProgram 10 rejectExternals prog ``remember (args false b x y) =
      .done ⟨.returned (word (if b then x else y)), [], 0, #[]⟩ := by
  cases b <;> cbv

def caller (b : UInt8) (x y : UInt64) : Env :=
  [(slotId 4, word y), (slotId 3, word x), (slotId 2, .scalar (.uint8 b)), (slotId 1, bit false)]

noncomputable def staged (b : UInt8) (x y : UInt64) : MachineState :=
  { program := prog
    control := .invokeName ``testFlag #[bit false, .scalar (.uint8 b)]
    env := caller b x y
    frames := [.bind (slotId 5) continuation (caller b x y) []] }

noncomputable def entered (b : UInt8) (x y : UInt64) : MachineState :=
  { program := prog
    control := .code flagBody
    env := [(slotId 2, .scalar (.uint8 b)), (slotId 1, bit false)]
    frames := (staged b x y).frames }

noncomputable def resumed (b : UInt8) (x y : UInt64) : MachineState :=
  { program := prog
    control := .code continuation
    env := (slotId 5, .scalar (.uint8 b)) :: caller b x y }

theorem atCall (b : UInt8) (x y : UInt64) :
    runProgram 2 rejectExternals prog ``remember (bytes 0 b x y) =
      .outOfFuel (staged b x y) := by cbv

private noncomputable def switch : LCNF.Cases .impure :=
  (match continuation with
   | .cases cs => some cs
   | _ => none).get (by rfl)

private theorem missing {b : UInt8} (bad : 1 < b.toNat) :
    chooseAlt b.toNat switch.alts.toList = none := by
  have z : (0 == b.toNat) = false := by simp; omega
  have o : (1 == b.toNat) = false := by simp; omega
  change (if 0 == b.toNat then some _ else if 1 == b.toNat then some _ else none).orElse
    (fun _ => none) = (none : Option (LCNF.Code .impure))
  simp [z, o]

/-- The caller has kept both untouched words and bound the byte reply.
Slots zero and one in the child hold the two byte arguments. -/
def Restored (c : UnifiedCompilation) (st : _root_.Wasm.Store Host) (fn : _root_.Wasm.Function)
    (b : UInt8) (x y : UInt64) (next : StructuredWasmState Host → Prop) : Prop :=
  Resumption prog ``remember (bytes 0 b x y) c st fn (stack 0 b x y)
    ``testFlag #[bit false, .scalar (.uint8 b)]
    (staged b x y) (entered b x y) (resumed b x y) .uint8 (.scalar (.uint8 b))
    (fun l => l.get 0 = some (.i32 0) ∧ l.get 1 = some (.i32 (UInt32.ofNat b.toNat)))
    (fun l => l.get 2 = some (.i64 x) ∧ l.get 3 = some (.i64 y) ∧
      l.get 4 = some (.i32 (UInt32.ofNat b.toNat))) next

theorem restores {c st index fn b x y} {next : StructuredWasmState Host → Prop}
    (ok : checkUnifiedCompilation prog = .ok c)
    (proof : Preserves prog ``remember c st index fn .uint64 (bytes 0 b x y) (stack 0 b x y))
    (continueAt : ∀ {k u}, FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) k
        (StructuredWasmState.functionEntry fn st (stack 0 b x y)) u →
      LinkedAt prog c.symbolic c.target c.hosts rejectExternals .uint64 (witness c) {} st
        (resumed b x y) u → next u) :
    Restored c st fn b x y next := by
  have order : (checkUnifiedCompilation prog).toOption.map (layout ·.symbolic) = some true := by cbv
  rw [ok] at order
  have slots : layout c.symbolic = true := Option.some.inj order
  apply resumption (child := entered b x y) (back := resumed b x y)
    proof slots (n := 1) (atCall b x y) rfl (by cbv) ⟨_, rfl⟩
    (by cbv) (m := 2)
    (y := {entered b x y with control := .yielded (.scalar (.uint8 b)), frames := []})
    (by cbv) rfl rfl (by cbv)
  · intro w f l mem aligned
    exact ⟨getByte slots mem aligned (i := 0) (b := 0) (by decide) rfl,
      getByte slots mem aligned (i := 1) (b := b) (by decide) rfl⟩
  · intro w f l mem aligned
    exact ⟨getWord slots mem aligned (i := 2) (by decide) rfl,
      getWord slots mem aligned (i := 3) (by decide) rfl,
      getByte slots mem aligned (i := 4) (b := b) (by decide) rfl⟩
  · exact continueAt

/-- The child has already returned the byte and both original words are
in the caller's locals. Eight steps of the generated switch then reach
the unreachable instruction in this same execution. -/
def TrapsAfterReturn (c : UnifiedCompilation) (st : _root_.Wasm.Store Host)
    (index : Nat) (fn : _root_.Wasm.Function) (b : UInt8) (x y : UInt64) : Prop :=
  (∀ fuel obs, runProgram fuel rejectExternals prog ``remember (bytes 0 b x y) = .done obs ↔
    7 ≤ fuel ∧ obs = ⟨.fault .invalidCases, [], 0, #[]⟩) ∧
  Restored c st fn b x y fun u =>
    (∃ l rest frames, FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) 8 u
      ⟨st, .running l (.unreachable :: rest), frames⟩) ∧
    Settles (fun gas => _root_.Wasm.run gas c.target.wasmModule index st (stack 0 b x y) c.hosts.env)
      (· = .OutOfFuel) (.Trap st "unreachable")

theorem traps {c st index fn b x y}
    (ok : checkUnifiedCompilation prog = .ok c) (row : Export c ``remember index fn)
    (proof : Preserves prog ``remember c st index fn .uint64 (bytes 0 b x y) (stack 0 b x y))
    (bad : 1 < b.toNat) : TrapsAfterReturn c st index fn b x y := by
  have code : (resumed b x y).control = .code (.cases switch) := rfl
  have read : lookup (resumed b x y).env switch.discr = some (.scalar (.uint8 b)) := rfl
  constructor
  · have seen : runProgram 6 rejectExternals prog ``remember (bytes 0 b x y) =
        .outOfFuel (resumed b x y) := by cbv
    have miss : NamedProgress.Miss (fun _ _ => True) (resumed b x y) :=
      ⟨switch, b, code, read, missing bad, trivial⟩
    intro fuel obs
    exact result_iff (exhausted_iff.mp seen) (miss.faults _)
  apply restores ok proof
  intro k u path link
  obtain ⟨l, rest, fs, steps⟩ := link.unreachable code read (missing bad)
  rw [link.store] at steps
  obtain ⟨_, traps⟩ := (path.trans steps).run_unreachable
    (adapterAdapt_hasZeroLoopParams (compilationEquations ok).2.2.1) row.internal row.selected
  exact ⟨⟨l, rest, fs, steps⟩, Settles.wasm traps⟩

/-- With the first flag clear, the caller gets the exact child reply
even if that byte then falls outside its two alternatives. With the
first flag set, the second byte is never scrutinized. -/
theorem verified :
    ∃ c, checkUnifiedCompilation prog = .ok c ∧
      ∃ index fn, Export c ``remember index fn ∧
      ∀ (host : ConcreteExternalImpl) (x y : UInt64),
      let st := initialStore c.symbolic c.target.wasmModule host
      (∀ b : Bool, Restored c st fn (tag b) x y (fun u => Finished c.target c.hosts index u st
          (wire false b x y) {} (word (if b then x else y)) .uint64 []) ∧
        Returns64 c st index (wire false b x y) (if b then x else y)) ∧
      (∀ b : UInt8, 1 < b.toNat → TrapsAfterReturn c st index fn b x y) ∧
      ∀ b : UInt8,
        MatchedLoop prog ``remember c st index fn .uint64 (bytes 1 b x y) (stack 1 b x y) := by
  obtain ⟨c, index, fn, ok, row, all⟩ := checkedWords admitted.1 rfl params result
  refine ⟨c, ok, index, fn, row, ?_⟩
  intro host x y st
  refine ⟨?_, fun b bad => traps ok row (all host 0 b x y) bad, ?_⟩
  · intro b
    have direct := all host 0 (tag b) x y
    refine ⟨restores ok direct ?_, direct.returned64 (returned b x y) rfl⟩
    intro k u path _
    exact (direct.finite (returned b x y) rfl).2.after path
  · intro b
    -- Reach the helper in two steps. Its call repeats after three more.
    exact (all host 1 b x y).ofCycle (i := 2) (j := 2) (by cbv)

end Fir.Scalar.Examples.Remember
