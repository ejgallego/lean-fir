module

public import FirTalos.ExportRoutingRefinementImage
public import FirTalos.ExportRoutingRefinementValid
import all Fir.Wasm.Emit.CachedExport

/-!
# A dispatch plan for every successful routing fold

The input module is validated once. A request can be absent, import-only,
a recognized previous guard, or an installation. We carry the actual
Boolean comparison made by the pass, so there is no equality-law premise
on the derived instruction comparator.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open private singletonResult? from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (freshEvaluator)
open Fir.Wasm.Emit.CachedExport (routeOne)

variable {m n out : Fir.Wasm.Module} {p : Plan} {i slot : Nat} {name : Name}

private theorem singleton {ks : Array AbiKind} {k : AbiKind}
    (kind : singletonResult? ks = some k) : ks = #[k] := by
  obtain ⟨xs⟩ := ks
  match xs with
  | [] => contradiction
  | [_] => simp [singletonResult?] at kind; subst k; rfl
  | _ :: _ :: _ => contradiction

private theorem one_internal
    (init : n.initializers.findIdx? (· == name) = some slot)
    (found : n.functions.findIdx? (·.name == name) = some i)
    (ok : routeOne n name = .ok out) :
    ∃ kind, n.functions[i]!.results = #[kind] ∧ .cacheSet name kind ∈ n.runtimeOperations ∧
      ∀ mark next, out = if hasGuard name slot kind n.functions[i]!.body then n
        else replace n i ⟨name, kind, slot, mark, next⟩ := by
  cases res : singletonResult? n.functions[i]!.results with
  | none => simp [routeOne, init, found, res] at ok
  | some kind =>
    by_cases valid : RuntimeOp.cacheSet name kind ∈ n.runtimeOperations
    · refine ⟨kind, singleton res, valid, ?_⟩
      intro mark next
      simp [routeOne, init, found, res, valid, pure, Except.pure] at ok
      unfold hasGuard
      split at ok
      · rename_i _ _ _ _ eq
        split at ok
        · rename_i cmp
          cases ok
          simp only [eq] at cmp ⊢
          simp [cmp]
        · rename_i cmp
          cases ok
          simp only [eq] at cmp ⊢
          simp [cmp, replace, eq]
      · rename_i _ no
        cases ok
        split
        next h => exact (no _ _ _ _ h).elim
        · rfl
    · simp [routeOne, init, found, res, valid] at ok
      contradiction

private theorem Image.step (img : Image m n p)
    (valid : validateModule m = .ok ())
    (ok : routeOne n name = .ok out) :
    Image m out (Plan.request m p name) := by
  cases init : m.initializers.findIdx? (· == name) with
  | none =>
    simp [routeOne, img.initializers, init, pure, Except.pure] at ok
    cases ok
    simpa [Plan.request, init] using img
  | some slot =>
    have mem : name ∈ m.initializers := by
      obtain ⟨h,eq,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp init
      rw [← beq_iff_eq.mp eq]
      exact Array.getElem_mem h
    cases found : m.functions.findIdx? (·.name == name) with
    | none =>
      rcases valid_initializer_covered valid mem with ⟨i,eq⟩ | ⟨i,imp⟩
      · rw [found] at eq; contradiction
      have none := img.imported name i imp found
      simp [routeOne, img.initializers, init, none, pure, Except.pure] at ok
      cases ok
      simpa [Plan.request, init, found] using img
    | some i =>
      have idx := img.stable.index found
      obtain ⟨hi,sel,_⟩ := selected idx
      have atName : n.functions[i]!.name = name := beq_iff_eq.mp sel
      have atInit : n.initializers.findIdx? (· == name) = some slot := by
        rw [img.initializers, init]
      obtain ⟨kind,results,operation,outEq⟩ := one_internal atInit idx ok
      rw [img.operations] at operation
      obtain ⟨mark,called⟩ := valid_runtime valid operation
      have hi0 := (selected found).1
      have params := (img.stable.params i hi0).trans (valid_initializer valid mem found).1
      have original := (img.stable.results i hi0).symm.trans results
      have body := img.row i hi
      rw [atName] at body
      rw [outEq mark p.names.size]
      simp only [Plan.request, init, found, original, Array.getElem?_singleton, ite_true,
        ← body, called, Plan.fresh_eq img.stable.imports img.names, Id.run, pure]
      split
      · exact img
      · exact img.install (s := ⟨name,kind,slot,mark,p.names.size⟩) hi params results ⟨init, called⟩ rfl

/-- A successfully requested internal initializer has a callable
persistence import, even if it already had a cache guard. -/
def Available (m : Fir.Wasm.Module) (names : List Name) : Prop :=
  ∀ name ∈ names, ∀ slot i,
    m.initializers.findIdx? (· == name) = some slot →
    m.functions.findIdx? (·.name == name) = some i →
    ∃ kind mark, m.functions[i]!.results = #[kind] ∧
      callIndex? m (.runtime (.cacheSet name kind)) = some mark

private theorem Image.fold (img : Image m n p)
    (valid : validateModule m = .ok ())
    (names : List Name) (ok : names.foldlM routeOne n = .ok out) :
    Image m out (names.foldl (Plan.request m) p) ∧ Available m names := by
  induction names generalizing n p with
  | nil =>
    cases ok
    exact ⟨img, by simp [Available]⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases first : routeOne n x with
    | error e => simp [first,bind,Except.bind] at ok
    | ok mid =>
      rw [first] at ok
      obtain ⟨image,rest⟩ := ih
        (img.step valid first) ok
      refine ⟨image, ?_⟩
      intro name mem slot i init found
      rcases List.mem_cons.mp mem with rfl | later
      · obtain ⟨kind,result,member,_⟩ :=
          one_internal (img.initializers.symm ▸ init) (img.stable.index found) first
        rw [img.operations] at member
        obtain ⟨mark,call⟩ := valid_runtime valid member
        exact ⟨kind,mark,(img.stable.results i (selected found).1).symm.trans result,call⟩
      · exact rest name later slot i init found

theorem route_image {entries : Array Name} (valid : validateModule m = .ok ())
    (ok : route m entries = .ok n) :
    Image m n (plan m entries) ∧ Available m entries.toList := by
  rw [route, ← Array.foldlM_toList] at ok
  exact (Image.empty m).fold valid _ ok

end FirTalos.ExportRoutingRefinement
