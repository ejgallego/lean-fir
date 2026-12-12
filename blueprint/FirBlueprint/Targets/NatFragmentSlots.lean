import FirBlueprint.Targets.NatFragmentDecode

/-! Talos may see different physical words in unread slots. The body
has the same result and store, even with arbitrary import behavior. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

namespace Slots

/-- At the function boundary Talos discards the frame of a thrown exception. -/
inductive Equivalent {α : Type} : Wasm.Continuation α → Wasm.Continuation α → Prop where
  | same {out} : Equivalent out out
  | exception {tag args st l r} :
      Equivalent (.Throwing tag args st l) (.Throwing tag args st r)

structure Aligned (bs : LocalKinds) (names : List Name) (l r : Wasm.Locals) : Prop where
  left : l.params.length + l.locals.length = bs.length
  right : r.params.length + r.locals.length = bs.length
  stack : l.values = r.values
  slots : ∀ {id : FVarId} {i}, id.name ∈ names → FirTalos.findFVar? bs id = some i →
    l.get i = r.get i

variable {bs : LocalKinds} {names smaller : List Name} {l r : Wasm.Locals}
  {α : Type} {fuel idx : Nat} {m : Wasm.Module} {host : Wasm.HostEnv α} {body : Wasm.Program}

theorem Aligned.replace (same : Aligned bs names l r) (stack : List Wasm.Value) :
    Aligned bs names {l with values := stack} {r with values := stack} :=
  ⟨same.left, same.right, rfl, same.slots⟩

theorem Aligned.update (same : Aligned bs names l r)
    (keep : ∀ name ∈ smaller, name ∈ names)
    (bounded : idx < bs.length) (v : Wasm.Value) (stack : List Wasm.Value) :
    ∃ l' r', l.set? idx v = some l' ∧ r.set? idx v = some r' ∧
      Aligned bs smaller {l' with values := stack} {r' with values := stack} := by
  obtain ⟨l', setL⟩ := locals_set?_exists (locals := l) (index := idx) (value := v)
    (by rw [same.left]; exact bounded)
  obtain ⟨r', setR⟩ := locals_set?_exists (locals := r) (index := idx) (value := v)
    (by rw [same.right]; exact bounded)
  obtain ⟨lp, ll⟩ := locals_lengths_of_set? setL
  obtain ⟨rp, rl⟩ := locals_lengths_of_set? setR
  refine ⟨l', r', setL, setR, ?_, ?_, rfl, ?_⟩
  · exact (congrArg₂ Nat.add lp ll).trans same.left
  · exact (congrArg₂ Nat.add rp rl).trans same.right
  intro id i read found
  change l'.get i = r'.get i
  by_cases eq : i = idx
  · subst i
    exact (localUpdate_of_set? setL).1.trans (localUpdate_of_set? setR).1.symm
  · rw [(localUpdate_of_set? setL).2 eq, (localUpdate_of_set? setR).2 eq]
    exact same.slots (keep _ read) found

def Independent (bs : LocalKinds) (names : List Name)
    (fuel : Nat) (m : Wasm.Module) (host : Wasm.HostEnv α) (body : Wasm.Program) : Prop :=
  ∀ (st : Wasm.Store α) {l r}, Aligned bs names l r →
    Equivalent (Wasm.exec fuel m st l body host) (Wasm.exec fuel m st r body host)

theorem Independent.read {id : FVarId} (used : id.name ∈ names)
    (found : FirTalos.findFVar? bs id = some idx)
    (tail : Independent bs names fuel m host body) :
    Independent bs names fuel m host (.localGet idx :: body) := by
  intro st l r same
  cases fuel with
  | zero => simp only [Wasm.exec, Wasm.execOne.eq_def]; exact .same
  | succ k =>
    have eq := same.slots used found
    simp only [Wasm.exec, Wasm.execOne.eq_def, eq, same.stack]
    cases get : r.get idx with
    | none => exact .same
    | some v => exact tail st (same.replace (v :: r.values))

theorem Independent.write (keep : ∀ name ∈ smaller, name ∈ names)
    (bounded : idx < bs.length) (tail : Independent bs smaller fuel m host body) :
    Independent bs names fuel m host (.localSet idx :: body) := by
  intro st l r same
  cases fuel with
  | zero => simp only [Wasm.exec, Wasm.execOne.eq_def]; exact .same
  | succ k =>
    simp only [Wasm.exec, Wasm.execOne.eq_def, same.stack]
    cases stack : r.values with
    | nil => exact .same
    | cons v rest =>
      obtain ⟨left, right, sl, sr, next⟩ := same.update keep bounded v rest
      simp only [sl, sr]
      exact tail st next

theorem Independent.call (idx : Nat) (tail : Independent bs names fuel m host body) :
    Independent bs names fuel m host (.call idx :: body) := by
  intro st l r same
  cases fuel with
  | zero => simp only [Wasm.exec, Wasm.execOne.eq_def]; exact .same
  | succ k =>
    simp only [Wasm.exec, Wasm.execOne.eq_def, same.stack]
    cases run : Wasm.run k m idx st r.values host with
    | Success values last => exact tail last (same.replace values)
    | Thrown => exact .exception
    | _ => exact .same

theorem bodyIndependent (layout : CodeLayout bs sym borrowed produced code body)
    (fuel : Nat) (m : Wasm.Module) (host : Wasm.HostEnv α) :
    Independent bs (reads code) fuel m host body := by
  induction layout with
  | ret owned slot =>
    apply Independent.read (by simp [reads]) slot
    intro st l r eq
    cases fuel <;> simp only [Wasm.exec, Wasm.execOne.eq_def, eq.stack] <;> exact .same
  | literal value found _ _ ih =>
    rw [reads, value]
    exact Independent.call _ (Independent.write (fun _ h => h) (findFVar?_lt_length found) ih)
  | add value _ _ x y dst _ _ ih =>
    rw [reads, value]
    apply Independent.read (by simp) x
    apply Independent.read (by simp) y
    apply Independent.call
    exact Independent.write (by intros; simp [*]) (findFVar?_lt_length dst) ih

end Slots

end FirBlueprint.Targets.NatFragment
