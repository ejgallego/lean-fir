import FirBlueprint.Targets.NatFragmentGrowth

/-! Interpretation of the current lexical scope. This separates the meaning of
a name, the heap frame, and the ownership of a locally produced value. -/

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


namespace Source

variable {base next : RuntimeState} {u v : Value} {a b : Nat} {ν : Name → Nat}

structure Denotes (scope : FirBlueprint.Contracts.NatFragment.Scope)
    (ν : Name → Nat) (rt : RuntimeState) (env : Env) : Prop where
  bounded : Below rt
  read : ∀ id : FVarId, id.name ∈ scope → ∃ v, lookup env id = some v ∧ NatArgument rt v (ν id.name)

/-- Strict source scope from the Blueprint. The executable proof needs
only the lookup bound. If the entry heap is fresh, the stronger property
also holds in the saved caller and active external environment. -/
def Realizes (scope : FirBlueprint.Contracts.NatFragment.Scope)
    (ν : Name → Nat) (rt : RuntimeState) (env : Env) : Prop :=
  SourceHeapFresh rt ∧ Denotes scope ν rt env

theorem Denotes.realizes (h : Denotes produced ν rt env) (g : Growth base rt)
    (fresh : SourceHeapFresh base) : Realizes produced ν rt env :=
  ⟨g.fresh fresh, h⟩

theorem Denotes.pair {x y : FVarId} (different : y.name ≠ x.name)
    (bounded : Below rt) (left : NatArgument rt u a) (right : NatArgument rt v b) :
    Denotes [x.name, y.name] (inputNaturals x y a b) rt (bind (bind [] x u) y v) := by
  refine ⟨bounded, ?_⟩
  intro id member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with l | r
  · refine ⟨u, by simp [Fir.LeanIR.Impure.bind, lookup, l, different], ?_⟩
    simpa [inputNaturals, bindNatural, l, Ne.symm different] using left
  · refine ⟨v, by simp [Fir.LeanIR.Impure.bind, lookup, r], ?_⟩
    simpa [inputNaturals, bindNatural, r] using right

theorem Denotes.grow (h : Denotes produced ν rt env) (g : Growth rt next) :
    Denotes produced ν next env := by
  refine ⟨g.bounded, ?_⟩
  intro id member
  obtain ⟨v, read, arg⟩ := h.read id member
  exact ⟨v, read, g.retain h.bounded arg⟩

theorem Denotes.bind (h : Denotes (borrowed ++ produced) ν rt env)
    (id : FVarId) (arg : NatArgument rt v a) :
    Denotes (borrowed ++ id.name :: produced) (bindNatural ν id a) rt
      (Fir.LeanIR.Impure.bind env id v) := by
  refine ⟨h.bounded, ?_⟩
  intro other member
  by_cases eq : other.name = id.name
  · exact ⟨v, by simp [lookup, Fir.LeanIR.Impure.bind, eq], by simpa [bindNatural, eq] using arg⟩
  · obtain ⟨old, read, typed⟩ := h.read other (by simpa [eq] using member)
    exact ⟨old, by simp [lookup, Fir.LeanIR.Impure.bind, Ne.symm eq, read],
      by simpa [bindNatural, eq] using typed⟩

structure Bindings (base : RuntimeState) (borrowed produced : FirBlueprint.Contracts.NatFragment.Scope)
    (ν : Name → Nat) (rt : RuntimeState) (env : Env) : Prop where
  meaning : Denotes (borrowed ++ produced) ν rt env
  frame : Growth base rt
  owned : ∀ id : FVarId, id.name ∈ produced → ∀ v, lookup env id = some v → Local base v

theorem Bindings.grow (h : Bindings base borrowed produced ν rt env) (g : Growth rt next) :
    Bindings base borrowed produced ν next env :=
  ⟨h.meaning.grow g, h.frame.append g, h.owned⟩

theorem Bindings.bind (h : Bindings base borrowed produced ν rt env)
    (id : FVarId) (arg : NatArgument rt v a) (localValue : Local base v) :
    Bindings base borrowed (id.name :: produced) (bindNatural ν id a) rt
      (Fir.LeanIR.Impure.bind env id v) := by
  refine ⟨h.meaning.bind id arg, h.frame, ?_⟩
  intro other member val read
  by_cases eq : other.name = id.name
  · simp [Fir.LeanIR.Impure.bind, lookup, eq] at read
    exact read ▸ localValue
  · exact h.owned other (by simpa [eq] using member) val
      (by simpa [Fir.LeanIR.Impure.bind, lookup, Ne.symm eq] using read)

theorem Bindings.entry {q : Shape program entryName}
    (bounded : Below rt) (left : NatArgument rt u a) (right : NatArgument rt v b) :
    Bindings rt q.paramsScope [] (specialize (inputForms q.left.fvarId q.right.fvarId) a b)
      rt (Fir.LeanIR.Impure.bind (Fir.LeanIR.Impure.bind [] q.left.fvarId u) q.right.fvarId v) := by
  rw [specialize_input]
  exact ⟨by simpa [Shape.paramsScope] using Denotes.pair q.distinct bounded left right,
    Growth.refl bounded, by simp⟩

end Source

end FirBlueprint.Targets.NatFragment
