module

public import FirTalos.Binary.HelperExports

/-!
# Flat function-name growth under linker steps

When a linker step appends generated functions, any name that did not come
from the input function table is a single-component generated name. -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm
open FirTalos.Binary.HelperExports (Helper Post)

/-- A local (non-hierarchical) function name. -/
def Flat (n : Name) : Prop := ∃ s : String, n = .str .anonymous s

/-- A function table can grow only by adding flat names. -/
def Growth (a b : Array Function) : Prop :=
  ∀ g ∈ b, (∃ f ∈ a, g.name = f.name) ∨ Flat g.name

/-- A linker computation whose successful output function table grows flatly. -/
abbrev Grows {ε : Type} (step : Fir.Wasm.Module → Except ε Fir.Wasm.Module) : Prop :=
  ∀ m, Post (fun out => Growth m.functions out.functions) (step m)

theorem flat_of_helper {n : Name} (h : Helper n) : Flat n := by
  obtain ⟨s, eq, _⟩ := h
  exact ⟨s, eq⟩

theorem Growth.refl (a : Array Function) : Growth a a := by
  intro g member
  exact .inl ⟨g, member, rfl⟩

theorem Growth.trans {a b c : Array Function}
    (first : Growth a b) (next : Growth b c) : Growth a c := by
  intro g member
  rcases next g member with ⟨f, mem, same⟩ | flat
  · rcases first f mem with old | flat
    · obtain ⟨oldFn, oldMem, oldSame⟩ := old
      exact .inl ⟨oldFn, oldMem, same.trans oldSame⟩
    · exact .inr (by simpa [same] using flat)
  · exact .inr flat

theorem Growth.push {a b : Array Function} {g : Function}
    (growth : Growth a b) (flat : Flat g.name) : Growth a (b.push g) := by
  intro f member
  rcases Array.mem_push.mp member with old | rfl
  · exact growth f old
  · exact .inr flat

theorem Growth.append {a b c : Array Function}
    (growth : Growth a b) (flat : ∀ g ∈ c, Flat g.name) :
    Growth a (b ++ c) := by
  intro g member
  rcases Array.mem_append.mp member with old | fresh
  · exact growth g old
  · exact .inr (flat g fresh)

theorem Growth.map {a b : Array Function} (growth : Growth a b)
    (f : Function → Function) (names : ∀ g, (f g).name = g.name) :
    Growth a (b.map f) := by
  intro g member
  obtain ⟨old, oldMem, rfl⟩ := Array.mem_map.mp member
  rcases growth old oldMem with same | flat
  · obtain ⟨original, originalMem, sameName⟩ := same
    exact .inl ⟨original, originalMem, by rw [names, sameName]⟩
  · exact .inr (by simpa [names old] using flat)

theorem list_mapM_member {ε : Type} {α β : Type} {xs : List α}
    {f : α → Except ε β} {ys : List β} {value : β}
    (run : xs.mapM f = .ok ys) (member : value ∈ ys) :
    ∃ x ∈ xs, f x = .ok value := by
  induction xs generalizing ys with
  | nil => cases run; cases member
  | cons x xs ih =>
      rw [List.mapM_cons] at run
      cases head : f x with
      | error err => simp [head, Bind.bind, Except.bind] at run
      | ok y =>
          simp only [head, Bind.bind, Except.bind] at run
          cases tail : xs.mapM f with
          | error err => simp [tail] at run
          | ok rest =>
              have eq : y :: rest = ys := by
                simpa [tail, Bind.bind, Except.bind, pure, Except.pure] using run
              subst ys
              rcases List.mem_cons.mp member with atHead | inTail
              · subst value
                exact ⟨x, by simp, head⟩
              · obtain ⟨x', inXs, result⟩ := ih tail inTail
                exact ⟨x', by simp [inXs], result⟩

theorem array_mapM_member {ε : Type} {α β : Type} {xs : Array α}
    {f : α → Except ε β} {ys : Array β} {value : β}
    (run : xs.mapM f = .ok ys) (member : value ∈ ys) :
    ∃ x ∈ xs, f x = .ok value := by
  rw [Array.mapM_eq_mapM_toList] at run
  cases steps : xs.toList.mapM f with
  | error err => simp [steps] at run
  | ok values =>
      have eq : values.toArray = ys := by simpa [steps] using run
      have memberList : value ∈ values := by
        apply List.mem_toArray.mp
        rw [eq]
        exact member
      obtain ⟨x, inList, result⟩ := list_mapM_member steps memberList
      exact ⟨x, Array.mem_toList_iff.mp inList, result⟩

theorem Growth.mapM {ε : Type} {a xs b : Array Function}
    (growth : Growth a xs) (f : Function → Except ε Function)
    (names : ∀ x ∈ xs, ∀ y, f x = .ok y → y.name = x.name)
    (mapped : xs.mapM f = .ok b) : Growth a b := by
  intro g member
  obtain ⟨x, inInput, result⟩ := array_mapM_member mapped member
  rcases growth x inInput with old | flat
  · obtain ⟨original, originalMem, sameName⟩ := old
    exact .inl ⟨original, originalMem, (names x inInput g result).trans sameName⟩
  · exact .inr (by simpa [names x inInput g result] using flat)

theorem Growth.sub {a b c : Array Function} (growth : Growth a b)
    (subset : ∀ g ∈ c, g ∈ b) : Growth a c := by
  intro g member
  exact growth g (subset g member)

theorem Growth.filter {a b : Array Function} (growth : Growth a b)
    (keep : Function → Bool) : Growth a (b.filter keep) := by
  apply growth.sub
  intro g member
  exact (Array.mem_filter.mp member).1

theorem Grows.refl : Grows (fun m => (Except.ok m : Except Unit Fir.Wasm.Module)) := by
  intro m
  exact Post.ok (Growth.refl m.functions)

theorem Grows.trans {ε : Type}
    {first : Fir.Wasm.Module → Except ε Fir.Wasm.Module}
    {next : Fir.Wasm.Module → Except ε Fir.Wasm.Module}
    (one : Grows first) (two : Grows next) :
    Grows (fun m => first m >>= next) := by
  intro m
  exact Post.bind _ (one m) (fun mid growsMid out result =>
    growsMid.trans (two mid out result))

theorem Grows.mapError {ε δ : Type}
    {step : Fir.Wasm.Module → Except ε Fir.Wasm.Module} (grows : Grows step)
    (map : ε → δ) : Grows (fun m => (step m).mapError map) := by
  intro m
  exact Post.mapError (grows m)

end FirTalos.Binary.ExternalNames
