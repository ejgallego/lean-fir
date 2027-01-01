module

public import FirTalos.Binary.EmittedCode
public import FirTalos.Binary.LinkerKeep
public import FirTalos.Binary.Linking
public import FirTalos.Adapter
public import FirTalos.Binary.LinkerGlobals

/-! # From symbolic code to the relation of the linking theorem -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean
open Fir.Wasm (CallTarget)
abbrev Fn := Fir.Wasm.Function
abbrev Mod := Fir.Wasm.Module

mutual
/-- Give the globals new places. -/
def regl (ρ : Nat → Nat) : List Ins → List Ins
  | [] => []
  | i :: is => reglOne ρ i :: regl ρ is
termination_by p => sizeOf p
def reglOne (ρ : Nat → Nat) : Ins → Ins
  | .globalGet i k => .globalGet (ρ i) k
  | .globalSet i k => .globalSet (ρ i) k
  | .block l b => .block l (regl ρ b)
  | .loop l b => .loop l (regl ρ b)
  | .ifElse a b => .ifElse (regl ρ a) (regl ρ b)
  | i => i
termination_by i => sizeOf i
end

theorem regl_append (ρ : Nat → Nat) (p q : List Ins) : regl ρ (p ++ q) = regl ρ p ++ regl ρ q := by
  induction p with
  | nil => simp [regl]
  | cons i p ih => simp [regl, ih]

theorem instructions_cons {m : Mod} {f : Fn} {L : LabelContext} {i : Ins} {is : List Ins} {q : Wasm.Program}
    (h : instructions m f L (i :: is) = .ok q) :
    ∃ j js, instruction m f L i = .ok j ∧ instructions m f L is = .ok js ∧ q = j :: js := by
  rw [instructions] at h
  obtain ⟨j, hj, h⟩ := bind_ok h
  obtain ⟨js, hjs, h⟩ := bind_ok h
  cases h
  exact ⟨j, js, hj, hjs, rfl⟩

theorem instructions_append {m : Mod} {f : Fn} {L : LabelContext} : ∀ {p p' : List Ins} {q : Wasm.Program},
    instructions m f L (p ++ p') = .ok q →
    ∃ a b, instructions m f L p = .ok a ∧ instructions m f L p' = .ok b ∧ q = a ++ b
  | [], p', q, h => ⟨[], q, by rw [instructions]; rfl, h, rfl⟩
  | i :: p, p', q, h => by
    obtain ⟨j, js, hj, hjs, rfl⟩ := instructions_cons h
    obtain ⟨a, b, ha, hb, rfl⟩ := instructions_append hjs
    exact ⟨j :: a, b, by rw [instructions, hj, ha]; rfl, hb, rfl⟩

mutual
/-- The targets of all calls. -/
def targets : List Ins → List CallTarget
  | [] => []
  | i :: is => targetsOne i ++ targets is
termination_by p => sizeOf p
def targetsOne : Ins → List CallTarget
  | .call t => [t]
  | .block _ b | .loop _ b => targets b
  | .ifElse a b => targets a ++ targets b
  | _ => []
termination_by i => sizeOf i
end

/-- What the adapter needs to know about a function `f` of `m` and its linked form `g` in `n`. -/
structure Fits (T : FirTalos.Linking.Table) (m n : Mod) (w : Wasm.Module) (j : Nat) (c : Code) (ρ : Nat → Nat) (f g : Fn) : Prop where
  imports : ∀ k, w.imports[k]? = none ↔ m.imports.size ≤ k
  global : T.global = ρ
  /-- Code of the linked module uses globals that are there. -/
  live : ∀ i, ρ i < n.cacheGlobalKinds.size + n.globals.size → T.live i
  locals : ∀ v i, findFVar? (f.params.toList ++ f.locals.toList) v = some i →
    findFVar? (g.params.toList ++ g.locals.toList) v = some i
  /-- A call of an import in this function becomes the code of the table. -/
  operation : ∀ t k L q, t ∈ targets f.body → callIndex? m t = some k → k < m.imports.size →
    instructions n g L (regl ρ (c t)) = .ok q → T.code j k q
  /-- A call of another function stays. -/
  call : ∀ t k L q, callIndex? m t = some k → m.imports.size ≤ k →
    instructions n g L (regl ρ (c t)) = .ok q → T.kept k ∧ q = [.call (T.func k)]

variable {T : FirTalos.Linking.Table} {m n : Mod} {w : Wasm.Module} {j : Nat} {c : Code} {ρ : Nat → Nat} {f g : Fn}
open FirTalos.Linking (Plain)

mutual
theorem adapted (F : Fits T m n w j c ρ f g) : ∀ (p : List Ins) (L : LabelContext) (q q' : Wasm.Program),
    targets p ⊆ targets f.body → emitted p = true →
    (∀ i ∈ globalsOf (regl ρ (subst c p)), i < n.cacheGlobalKinds.size + n.globals.size) → instructions m f L p = .ok q → instructions n g L (regl ρ (subst c p)) = .ok q' →
    FirTalos.Linking.Code T w j q q'
  | [], L, q, q', _, _, _, h, h' => by
    simp only [subst, regl] at h'
    rw [instructions] at h h'; cases h; cases h'; exact .nil
  | i :: is, L, q, q', inside, e, there, h, h' => by
    rw [targets, List.append_subset] at inside
    rw [emitted, Bool.and_eq_true] at e
    obtain ⟨a, as, ha, has, rfl⟩ := instructions_cons h
    rw [subst, regl_append] at h' there
    rw [globalsOf_append] at there
    obtain ⟨b, bs, hb, hbs, rfl⟩ := instructions_append h'
    exact adaptedOne F i L a b as bs inside.1 e.1 (fun i mem => there i (List.mem_append_left _ mem)) ha hb
      (adapted F is L as bs inside.2 e.2 (fun i mem => there i (List.mem_append_right _ mem)) has hbs)
termination_by p => sizeOf p
theorem adaptedOne (F : Fits T m n w j c ρ f g) : ∀ (i : Ins) (L : LabelContext) (a : Wasm.Instruction) (b : Wasm.Program)
    (p q : Wasm.Program), targetsOne i ⊆ targets f.body → emittedOne i = true →
    (∀ x ∈ globalsOf (regl ρ (substOne c i)), x < n.cacheGlobalKinds.size + n.globals.size) → instruction m f L i = .ok a →
    instructions n g L (regl ρ (substOne c i)) = .ok b → FirTalos.Linking.Code T w j p q → FirTalos.Linking.Code T w j (a :: p) (b ++ q)
  | i, L, a, b, p, q, inside, e, there, h, h', rest => by
    cases i
    case call t =>
      rw [instruction] at h
      simp only [substOne] at h'
      split at h
      · next k at_ =>
        cases h
        rcases Nat.lt_or_ge k m.imports.size with lt | ge
        · have uses := F.operation t k L b (inside (by simp [targetsOne])) at_ lt h'
          cases hk : w.imports[k]? with
          | none => exact absurd ((F.imports k).mp hk) (by omega)
          | some imp => exact .operation hk uses rest
        · obtain ⟨kept, rfl⟩ := F.call t k L b at_ ge h'
          exact .call ((F.imports k).mpr ge) kept rest
      · cases h
    case block l s =>
      simp only [substOne, regl, reglOne] at h'
      obtain ⟨b₁, bs, hb, hbs, rfl⟩ := instructions_cons h'
      rw [instructions] at hbs; cases hbs
      rw [instruction] at h hb
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨y, hy, hb⟩ := bind_ok hb
      cases h; cases hb
      exact .block (adapted F s _ x y (by simpa only [targetsOne] using inside) (by simpa [emittedOne] using e)
        (by simpa [substOne, regl, reglOne, globalsOf, globalsOne] using there) hx hy) rest
    case loop l s =>
      simp only [substOne, regl, reglOne] at h'
      obtain ⟨b₁, bs, hb, hbs, rfl⟩ := instructions_cons h'
      rw [instructions] at hbs; cases hbs
      rw [instruction] at h hb
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨y, hy, hb⟩ := bind_ok hb
      cases h; cases hb
      exact .loop (adapted F s _ x y (by simpa only [targetsOne] using inside) (by simpa [emittedOne] using e)
        (by simpa [substOne, regl, reglOne, globalsOf, globalsOne] using there) hx hy) rest
    case ifElse s t =>
      simp only [substOne, regl, reglOne] at h'
      obtain ⟨b₁, bs, hb, hbs, rfl⟩ := instructions_cons h'
      rw [instructions] at hbs; cases hbs
      rw [instruction] at h hb
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨x', hx', h⟩ := bind_ok h
      obtain ⟨y, hy, hb⟩ := bind_ok hb
      obtain ⟨y', hy', hb⟩ := bind_ok hb
      cases h; cases hb
      rw [emittedOne, Bool.and_eq_true] at e
      rw [targetsOne, List.append_subset] at inside
      exact .iff (adapted F s _ x y inside.1 e.1 (fun i mem => there i (by simp [substOne, regl, reglOne, globalsOf, globalsOne, mem])) hx hy)
        (adapted F t _ x' y' inside.2 e.2 (fun i mem => there i (by simp [substOne, regl, reglOne, globalsOf, globalsOne, mem])) hx' hy') rest
    all_goals first
      | (simp only [emittedOne, Bool.false_eq_true] at e; done)
      | (rename_i v
         simp only [substOne, regl, reglOne] at h'
         obtain ⟨b₁, bs, hb, hbs, rfl⟩ := instructions_cons h'
         rw [instructions] at hbs; cases hbs
         rw [instruction] at h hb
         dsimp only at h hb
         split at h
         · next k at_ =>
           cases h
           rw [F.locals v k at_] at hb
           cases hb
           first | exact .plain (.localGet _) rest | exact .plain (.localSet _) rest
         · cases h)
      | (simp only [substOne, regl, reglOne] at h'
         obtain ⟨b₁, bs, hb, hbs, rfl⟩ := instructions_cons h'
         rw [instructions] at hbs; cases hbs
         rw [instruction] at h hb
         first
          | (cases h; cases hb
             first
              | exact .ret rest
              | exact .plain (.const _) rest | exact .plain (.constI64 _) rest
              | exact .plain (.float64 _) rest | exact .plain .reinterpret32 rest
              | exact .plain .eq rest | exact .plain .eqI64 rest | exact .plain .unreachable rest
              | (rw [← F.global]; exact .plain (.globalGet _ (F.live _ (there _ (by simp [substOne, regl, reglOne, globalsOf, globalsOne])))) rest)
              | (rw [← F.global]; exact .plain (.globalSet _ (F.live _ (there _ (by simp [substOne, regl, reglOne, globalsOf, globalsOne])))) rest))
          | (split at h
             · next at_ => rw [at_] at hb; cases h; cases hb; exact .br rest
             · cases h))
termination_by i => sizeOf i
end
end FirTalos.Linker
