import FirBlueprint.Targets.ScalarRouting.Examples

open Lean Lean.Compiler Lean.Elab Command
open Fir.LeanIR Fir.LeanIR.Impure Fir.LeanIR.Impure.NamedProgress
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.SourceFuel

/-!
# Using a byte reply in a word-returning caller

The child accepts two flags and can recurse without returning. When
it does return, the caller must still have its two saved words and
execute the continuation that branches on the reply.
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
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact `Fir.Scalar.Examples.Remember.prog artifact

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

/-- The second byte may be arbitrary. A call with the first flag set
never returns to the case split on the second byte. -/
inductive Requests : Calls where
  | root (b : UInt8) (x y : UInt64) :
      Requests ``remember #[bit true, .scalar (.uint8 b), word x, word y] (fun _ => False)
  | flag (b : UInt8) : Requests ``testFlag #[bit true, .scalar (.uint8 b)] (fun _ => False)

theorem valid : Valid prog Requests := by
  intro name inputs result h
  cases h with
  | root b x y =>
    let env : Env := [(slotId 4, word y), (slotId 3, word x),
                      (slotId 2, .scalar (.uint8 b)), (slotId 1, bit true)]
    refine ⟨remDecl, (body? remDecl).get (by rfl), env, rfl, rfl,
      Nat.zero_lt_succ 3, rfl, rfl, ?_⟩
    exact Block.call rfl (by cbv) (.flag b) (fun _ => False.elim)
  | flag b =>
    let env : Env := [(slotId 2, .scalar (.uint8 b)), (slotId 1, bit true)]
    refine ⟨flagDecl, flagBody, env, rfl, rfl, Nat.zero_lt_succ 1, rfl, rfl, ?_⟩
    apply Block.branch (tag := 1) rfl rfl
    exact Block.call rfl (by cbv) (.flag b) (fun _ => False.elim)

attribute [local cbv_eval] FirBlueprint.Targets.NameSpelling.toString_eval

theorem admitted : admitSource prog ``remember = true ∧ accepts prog [0, 1] = true := by cbv
theorem result : effectiveDeclarationResultKind? remDecl = some .uint64 := by cbv
theorem encodedAll (a b : Bool) (x y : UInt64) :
    freshInputs? prog remDecl (args a b x y) = some (wire a b x y) := by
  cases a <;> cases b <;> cbv

theorem returned (b : Bool) (x y : UInt64) :
    runProgram 10 rejectExternals prog ``remember (args false b x y) =
      .done ⟨.returned (word (if b then x else y)), [], 0, #[]⟩ := by
  cases b <;> cbv

def caller (b : Bool) (x y : UInt64) : Env :=
  [(slotId 4, word y), (slotId 3, word x), (slotId 2, bit b), (slotId 1, bit false)]

noncomputable def staged (b : Bool) (x y : UInt64) : MachineState :=
  { program := prog
    control := .invokeName ``testFlag #[bit false, bit b]
    env := caller b x y
    frames := [.bind (slotId 5) continuation (caller b x y) []] }

noncomputable def entered (b : Bool) (x y : UInt64) : MachineState :=
  { program := prog
    control := .code flagBody
    env := [(slotId 2, bit b), (slotId 1, bit false)]
    frames := (staged b x y).frames }

noncomputable def resumed (b : Bool) (x y : UInt64) : MachineState :=
  { program := prog
    control := .code continuation
    env := (slotId 5, bit b) :: caller b x y }

theorem atCall (b : Bool) (x y : UInt64) :
    runProgram 2 rejectExternals prog ``remember (args false b x y) =
      .outOfFuel (staged b x y) := by cbv

/-- The caller has kept both untouched words and bound the byte reply.
Slots zero and one in the child hold the two byte arguments. -/
def Restored (c : UnifiedCompilation) (st : _root_.Wasm.Store Host) (index : Nat) (fn : _root_.Wasm.Function)
    (b : Bool) (x y : UInt64) : Prop :=
  Resumption prog ``remember (args false b x y) c st index fn (wire false b x y) ``testFlag #[bit false, bit b]
    (staged b x y) (entered b x y) (resumed b x y) .uint8 (bit b) (word (if b then x else y))
    (fun l => l.get 0 = some (.i32 0) ∧ l.get 1 = some (.i32 (if b then 1 else 0)))
    (fun l => l.get 2 = some (.i64 x) ∧ l.get 3 = some (.i64 y) ∧
      l.get 4 = some (.i32 (if b then 1 else 0)))

theorem restores {c st index fn b x y} (ok : checkUnifiedCompilation prog = .ok c)
    (proof : Preserves prog ``remember c st index fn .uint64 (args false b x y) (wire false b x y)) :
    Restored c st index fn b x y := by
  have order : (checkUnifiedCompilation prog).toOption.map (layout ·.symbolic) = some true := by cbv
  rw [ok] at order
  have slots : layout c.symbolic = true := Option.some.inj order
  apply resumption (child := entered b x y) (back := resumed b x y)
    proof slots (returned b x y) rfl (n := 1) (atCall b x y) rfl (by cbv) ⟨_, rfl⟩
    (by cbv) ⟨_, rfl⟩ (y := {entered b x y with control := .yielded (bit b)})
    (by cbv) rfl rfl (by cbv)
  · intro w f l mem aligned
    exact ⟨getByte slots mem aligned (i := 0) (b := false) (by decide) rfl,
      getByte slots mem aligned (i := 1) (b := b) (by decide) rfl⟩
  · intro w f l mem aligned
    exact ⟨getWord slots mem aligned (i := 2) (by decide) rfl,
      getWord slots mem aligned (i := 3) (by decide) rfl,
      getByte slots mem aligned (i := 4) (b := b) (by decide) rfl⟩

/-- With a returning child, the original words and the child's byte
are present at resumption. With a nonreturning child, the same export
has a genuine infinite execution. -/
theorem verified :
    ∃ c, checkUnifiedCompilation prog = .ok c ∧
      ∃ index fn, Export c ``remember index fn ∧
      ∀ (host : ConcreteExternalImpl) (b : Bool) (x y : UInt64),
      let st := initialStore c.symbolic c.target.wasmModule host
      Restored c st index fn b x y ∧
      Returns64 c st index (wire false b x y) (if b then x else y) ∧
      MatchedLoop prog ``remember c st index fn .uint64 (args true b x y) (wire true b x y) := by
  obtain ⟨c, index, fn, ok, row, all⟩ := checkedWords admitted rfl result encodedAll
  refine ⟨c, ok, index, fn, row, ?_⟩
  intro host b x y st
  have use := all host
  obtain ⟨direct, behavior⟩ := use false b x y
  exact ⟨restores ok direct, behavior.returned64 (returned b x y) rfl,
    (use true b x y).1.loop (valid.safe (.root (if b then 1 else 0) x y) {})⟩

end Fir.Scalar.Examples.Remember
