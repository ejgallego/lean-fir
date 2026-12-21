import Fir.LeanIR.NamedSafety
import Fir.LeanIR.InterpreterExamples
import Fir.Compiler.LCNF.Reify

namespace Fir.LeanIR.SafetyTests

open Lean Lean.Compiler Elab Command Impure NamedSafety

-- Capture the real impure syntax. Neither the branch layout nor the binder
-- identifiers are copied from a pretty-printed program.
@[noinline] def pack (x : UInt64) : Option UInt64 := some x
def pick (b : Bool) (x : UInt64) : Option UInt64 := if b then pack x else none

run_cmd do
  let a ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``pick
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `Fir.LeanIR.SafetyTests.program a

private def input (tag : UInt8) (x : UInt64) : Array Value :=
  #[.scalar (.uint8 tag), .scalar (.uint64 x)]

private def object (v : Value) : Prop := ∃ r, v = .object r

private inductive Contract : Calls where
  | pack (x : UInt64) : Contract ``pack #[.scalar (.uint64 x)] object 4
  | pick (b : Bool) (x : UInt64) : Contract ``pick (input (if b then 1 else 0) x) object 9

private theorem valid : Valid program Contract := by
  intro name args post n h
  cases h with
  | pack x =>
    refine ⟨_, _, _, 3, rfl, rfl, Nat.zero_lt_succ _, rfl, rfl, by decide, ?_⟩
    exact .box64 rfl rfl fun r =>
      .ctor (vs := #[.object r]) rfl (by cbv) rfl fun ref => .ret rfl ⟨ref, rfl⟩
  | pick b x =>
    cases b
    · refine ⟨_, _, _, 3, rfl, rfl, Nat.zero_lt_succ _, rfl, rfl, by decide, ?_⟩
      exact .branch rfl rfl (.ctor (vs := #[]) rfl (by cbv) rfl fun ref => .ret rfl ⟨ref, rfl⟩)
    · refine ⟨_, _, _, 8, rfl, rfl, Nat.zero_lt_succ _, rfl, rfl, by decide, ?_⟩
      exact .branch rfl rfl (.call (k := 1) rfl (by cbv) (.pack x) fun _ ok => .ret rfl ok)

example (impl : ExternalImpl) (rt : RuntimeState) (b : Bool) (x : UInt64) :
    ∃ s v, runProgram 10 impl program ``pick (input (if b then 1 else 0) x) rt =
      .done (observe s (.returned v)) ∧ object v :=
  valid.returns (.pick b x) impl (by decide) rt

-- The ABI admits every byte. This captured case split covers just two.
example (tag : UInt8) (x : UInt64) :
    Safety.Safe closed object (initialState program ``pick (input tag x)) ↔
    tag = 0 ∨ tag = 1 := by
  constructor
  · intro safe
    by_cases zero : tag = 0
    · exact .inl zero
    by_cases one : tag = 1
    · exact .inr one
    let cs := match program.decls[0]!.value with
      | .code (.cases cs) => cs
      | _ => default
    obtain ⟨t, step, ctrl, read⟩ : ∃ t,
        coreStep (initialState program ``pick (input tag x)) = .next t ∧
        t.control = .code (.cases cs) ∧ lookupValue t.env cs.discr = .ok (.scalar (.uint8 tag)) :=
      ⟨_, rfl, rfl, rfl⟩
    have missing : chooseAlt (ScalarValue.uint8 tag).toUInt64.toNat cs.alts.toList = none := by
      have nz : tag.toNat ≠ 0 := fun h => zero (UInt8.toNat_inj.mp h)
      have no : tag.toNat ≠ 1 := fun h => one (UInt8.toNat_inj.mp h)
      have : tag.toNat < 256 := tag.toNat_lt
      change chooseAlt (UInt64.ofNat tag.toNat).toNat _ = _
      obtain ⟨k, hk⟩ : ∃ k, tag.toNat = k + 2 := ⟨tag.toNat - 2, by omega⟩
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hk]
      rfl
    have stuck : coreStep t = fail t .invalidCases := by
      simp only [coreStep, ctrl, read, getTag, missing]
    cases safe 1 t (.step (.internal step) (.refl t)) with
    | returned eq _ _ => simp [ctrl] at eq
    | step h => cases h <;> simp_all [fail]
  · rintro (rfl | rfl)
    · exact valid.safe (.pick false x)
    · exact valid.safe (.pick true x)

section External

open InterpreterExamples

private def echo (v : Value) : ExternalSpec := fun q rt reply =>
  q.name = `external ∧ q.args = #[v] ∧
  reply = ⟨v, rt.heap, rt.nextLocation, rt.world + 1⟩

private def start (v : Value) := initialState externalProgram `external #[v]

private theorem echoSafe (x : UInt64) :
    Safety.Safe (echo (.scalar (.uint64 x))) (· = .scalar (.uint64 x))
      (start (.scalar (.uint64 x))) := by
  let v := Value.scalar (.uint64 x)
  apply Safety.invariant (I := fun s =>
    s = start v ∨ s.control = .yielded v ∧ s.frames = []) _ (.inl rfl)
  rintro s (rfl | ⟨ctrl, stack⟩)
  · refine .external rfl ?_ ?_
    · exact ⟨_, rfl, rfl, rfl⟩
    · rintro r ⟨_, _, rfl⟩
      exact .inr ⟨rfl, rfl⟩
  · exact .returned ctrl stack rfl

example (v : Value) : echoExternal.Serves (echo v) := by
  rintro q rt ⟨r, name, args, rfl⟩
  exact ⟨_, by simp [echoExternal, args], name, args, rfl⟩

-- A provider can emit an apparent heap fault with an empty heap. The raw
-- diagnostic survives, and the safety theorem locates a protocol violation.
private def declines : ExternalImpl := ⟨fun _ _ => .error (.deadObject 7)⟩

example (x : UInt64) :
    let v := Value.scalar (.uint64 x)
    declines.Implements (echo v) ∧
    run 1 declines (start v) = .done ⟨.fault (.deadObject 7), [], 0, #[]⟩ ∧
    ¬ declines.Serves (echo v) := by
  refine ⟨fun _ _ _ h => by contradiction, rfl, ?_⟩
  intro serves
  obtain ⟨_, _, _, q, w, _, _, _, offered, missing⟩ :=
    (echoSafe x).fault (impl := declines) (fuel := 1) rfl (f := .deadObject 7) rfl
  exact missing (serves q w.runtime offered)

end External
end Fir.LeanIR.SafetyTests
