module

public import FirTalos.Binary.BinaryNamesPass
public import FirTalos.Binary.LinkerTable
public import FirTalos.ExportRoutingRefinementCommute
public import Fir.Wasm.InstructionLaws
public import FirTalos.Binary.LowerStorage
import all Fir.Wasm.Emit.CachedExport
import all FirTalos.ExportRoutingRefinementRoute
import all FirTalos.ExportRoutingRefinementCommute
import all FirTalos.HostedBackend

/-!
# Export routing and the renaming of definitions commute

The hosted compiler routes the exported constants of the lowered module. The binary
compiler first gives the definitions their binary names and then routes. The second
result is the first under one renaming. This renaming is that of the binary names on
the names of the lowered module, and it sends each new evaluator of the first module to
the evaluator at the same place in the second. The two evaluator names can differ, since
each is chosen fresh in its own module.

The linking theorem uses indices only, so the routed prepared module is the table that the
adapter of the hosted module gives (`Linker.Rows`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Routed

open Lean (Name)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open FirTalos.Renaming FirTalos.ExportRoutingRefinement FirTalos.Correctness
open Fir.Compiler.Contract (lowerWithTailCalls compileBinaryArtifact compileBinaryArtifact_source BinaryArtifact)

open private singletonResult? freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (freshEvaluator)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private one_internal from FirTalos.ExportRoutingRefinementRoute
open private routeOne_success from FirTalos.ExportRoutingRefinementCommute
open Fir.Wasm.Emit.BinaryNames (operation)
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open private hostedCompile_lower_and_route hostedLookupExport_source_fields adapted_export_lookup_source
  route_preserves_exports
  from FirTalos.HostedBackend

variable {ρ ρ' : Name → Name}

/-! ### Names that a module mentions -/

/-- The names in the callee of a call. -/
def targetNames : CallTarget → List Name
  | .declaration n => [n]
  | .runtime op => (nameOf? op).toList

/-- Every name that the module mentions satisfies `P`. -/
structure Mentions (m : Mod) (P : Name → Prop) : Prop where
  names : ∀ f ∈ m.functions, P f.name
  calls : ∀ f ∈ m.functions, ∀ t ∈ callees f.body, ∀ x ∈ targetNames t, P x
  exports : ∀ x ∈ m.exports, P x
  initializers : ∀ x ∈ m.initializers, P x
  dispatch : ∀ x ∈ m.closureDispatch, P x
  operations : ∀ op ∈ m.runtimeOperations, ∀ x ∈ (nameOf? op).toList, P x
  imports : ∀ i ∈ m.imports, ∀ op, i.key = .runtime op → ∀ x ∈ (nameOf? op).toList, P x

theorem renOp_congr {op : RuntimeOp} (h : ∀ x ∈ (nameOf? op).toList, ρ' x = ρ x) : renOp ρ' op = renOp ρ op := by
  cases op <;> first | rfl | (simp only [nameOf?, Option.toList, List.mem_singleton, forall_eq] at h
                              simp only [renOp, BinaryNames.operation, h])

theorem renTarget_congr {t : CallTarget} (h : ∀ x ∈ targetNames t, ρ' x = ρ x) : renTarget ρ' t = renTarget ρ t := by
  cases t with
  | declaration n => simp [renTarget, h n (by simp [targetNames])]
  | runtime op => simp only [renTarget]; rw [renOp_congr h]

theorem renCode_congr (c : Code) (h : ∀ t ∈ callees c, ∀ x ∈ targetNames t, ρ' x = ρ x) :
    renCode ρ' c = renCode ρ c := by
  cases c with
  | nil => rw [renCode_nil, renCode_nil]
  | cons i c =>
    rw [renCode_cons, renCode_cons]
    rw [callees_cons] at h
    have ih := renCode_congr c fun t mem => h t (List.mem_append_right _ mem)
    have hd : ∀ t ∈ callees [i], ∀ x ∈ targetNames t, ρ' x = ρ x := fun t mem => h t (List.mem_append_left _ mem)
    rw [ih]; congr 1
    cases i with
    | call t => rw [renInstr, renInstr, renTarget_congr (hd t (by simp [callees]))]
    | block l b => rw [renInstr, renInstr, renCode_congr b fun t mem => hd t (by simpa [callees] using mem)]
    | loop l b => rw [renInstr, renInstr, renCode_congr b fun t mem => hd t (by simpa [callees] using mem)]
    | ifElse a b =>
      rw [renInstr, renInstr, renCode_congr a fun t mem => hd t (by simp [callees, mem]),
        renCode_congr b fun t mem => hd t (by simp [callees, mem])]
    | _ => rfl
termination_by sizeOf c

theorem renFun_congr {f : Fir.Wasm.Function} (name : ρ' f.name = ρ f.name)
    (calls : ∀ t ∈ callees f.body, ∀ x ∈ targetNames t, ρ' x = ρ x) : renFun ρ' f = renFun ρ f := by
  unfold renFun; rw [name, renCode_congr _ calls]

theorem renImport_congr {i : Import} (h : ∀ op, i.key = .runtime op → ∀ x ∈ (nameOf? op).toList, ρ' x = ρ x) :
    renImport ρ' i = renImport ρ i := by
  unfold renImport; split
  · next op key => rw [renOp_congr (h op key)]
  · rfl

/-- Two renamings that agree on the names of a module give the same module. -/
theorem Mentions.congr {m : Mod} {P : Name → Prop} (M : Mentions m P) (h : ∀ x, P x → ρ' x = ρ x) :
    renMod m ρ' = renMod m ρ := by
  rw [renMod_eq, renMod_eq]
  have fs : m.functions.map (renFun ρ') = m.functions.map (renFun ρ) :=
    Array.map_congr_left fun f mem =>
      renFun_congr (h _ (M.names f mem)) fun t ht x hx => h x (M.calls f mem t ht x hx)
  have ex : m.exports.map ρ' = m.exports.map ρ := Array.map_congr_left fun x mem => h x (M.exports x mem)
  have ins : m.initializers.map ρ' = m.initializers.map ρ :=
    Array.map_congr_left fun x mem => h x (M.initializers x mem)
  have ds : m.closureDispatch.map ρ' = m.closureDispatch.map ρ :=
    Array.map_congr_left fun x mem => h x (M.dispatch x mem)
  have os : m.runtimeOperations.map (renOp ρ') = m.runtimeOperations.map (renOp ρ) :=
    Array.map_congr_left fun op mem => renOp_congr fun x hx => h x (M.operations op mem x hx)
  have is : m.imports.map (renImport ρ') = m.imports.map (renImport ρ) :=
    Array.map_congr_left fun i mem => renImport_congr fun op key x hx => h x (M.imports i mem op key x hx)
  rw [fs, ex, ins, ds, os, is]

theorem Mentions.mono {m : Mod} {P Q : Name → Prop} (M : Mentions m P) (h : ∀ x, P x → Q x) : Mentions m Q :=
  ⟨fun f mem => h _ (M.names f mem), fun f mem t ht x hx => h _ (M.calls f mem t ht x hx),
    fun x mem => h _ (M.exports x mem), fun x mem => h _ (M.initializers x mem), fun x mem => h _ (M.dispatch x mem),
    fun op mem x hx => h _ (M.operations op mem x hx), fun i mem op key x hx => h _ (M.imports i mem op key x hx)⟩

/-! ### Lookups under a renaming -/

theorem findIdx_inj {α : Type} (xs : Array α) (key : α → Name) (x : Name)
    (inj : ∀ y ∈ xs, ρ (key y) = ρ x → key y = x) :
    xs.findIdx? (fun y => ρ (key y) == ρ x) = xs.findIdx? (fun y => key y == x) := by
  obtain ⟨l⟩ := xs
  simp only [List.findIdx?_toArray]
  have inj' : ∀ y ∈ l, ρ (key y) = ρ x → key y = x := fun y mem => inj y (by simpa using mem)
  clear inj
  induction l with
  | nil => rfl
  | cons a l ih =>
    have same : (ρ (key a) == ρ x) = (key a == x) := by
      by_cases e : key a = x
      · simp [e]
      · have ne : ρ (key a) ≠ ρ x := fun h => e (inj' a (by simp) h)
        simp [e, ne]
    rw [List.findIdx?_cons, List.findIdx?_cons, same, ih fun y mem => inj' y (List.mem_cons_of_mem _ mem)]

/-! ### The cache read under a renaming -/

theorem hasGuard_iff {name : Name} {slot : Nat} {kind : AbiKind} {body : Code} :
    hasGuard name slot kind body = true ↔ ∃ t, body = loadBody name slot kind t := by
  constructor
  · intro h
    unfold hasGuard at h
    split at h
    · exact ⟨_, eq_of_beq h⟩
    · cases h
  · rintro ⟨t, rfl⟩
    simp [hasGuard, loadBody]

theorem renCode_loadBody (name : Name) (slot : Nat) (kind : AbiKind) (t : Name) :
    renCode ρ (loadBody name slot kind t) = loadBody (ρ name) slot kind (ρ t) := by
  simp only [loadBody, renCode_cons, renCode_nil, renInstr, renTarget, renOp, BinaryNames.operation]

theorem renCode_eq_nil {c : Code} (h : renCode ρ c = []) : c = [] := by
  cases c with
  | nil => rfl
  | cons i c => rw [renCode_cons] at h; cases h

theorem renCode_eq_cons {c c' : Code} {i' : Instr} (h : renCode ρ c = i' :: c') :
    ∃ i c0, c = i :: c0 ∧ renInstr ρ i = i' ∧ renCode ρ c0 = c' := by
  cases c with
  | nil => rw [renCode_nil] at h; cases h
  | cons i c => rw [renCode_cons] at h; cases h; exact ⟨i, c, rfl, rfl, rfl⟩

/-- A body that is a cache read after the renaming was one before it. -/
theorem loadBody_of_ren {body : Code} {name : Name} {slot : Nat} {kind : AbiKind} {t' : Name}
    (inj : ∀ x, .runtime (.cacheSet x kind) ∈ callees body → ρ x = ρ name → x = name)
    (h : renCode ρ body = loadBody (ρ name) slot kind t') : ∃ t, body = loadBody name slot kind t := by
  unfold loadBody at h
  obtain ⟨i1, c1, rfl, h1, h⟩ := renCode_eq_cons h
  obtain ⟨i2, c2, rfl, h2, h⟩ := renCode_eq_cons h
  obtain ⟨i3, c3, rfl, h3, h⟩ := renCode_eq_cons h
  obtain ⟨i4, c4, rfl, h4, h⟩ := renCode_eq_cons h
  cases renCode_eq_nil h
  cases i1 <;> simp [renInstr] at h1
  cases i3 <;> simp [renInstr] at h3
  cases i4 <;> simp [renInstr] at h4
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h3
  cases i2 with
  | ifElse a b =>
    simp only [renInstr, Instruction.ifElse.injEq] at h2
    obtain ⟨ha, hb⟩ := h2
    cases renCode_eq_nil ha
    obtain ⟨j1, d1, rfl, g1, hb⟩ := renCode_eq_cons hb
    obtain ⟨j2, d2, rfl, g2, hb⟩ := renCode_eq_cons hb
    obtain ⟨j3, d3, rfl, g3, hb⟩ := renCode_eq_cons hb
    obtain ⟨j4, d4, rfl, g4, hb⟩ := renCode_eq_cons hb
    obtain ⟨j5, d5, rfl, g5, hb⟩ := renCode_eq_cons hb
    cases renCode_eq_nil hb
    cases j3 <;> simp [renInstr] at g3
    cases j4 <;> simp [renInstr] at g4
    cases j5 <;> simp [renInstr] at g5
    obtain ⟨rfl, rfl⟩ := g3
    obtain ⟨rfl, rfl⟩ := g4
    obtain ⟨rfl, rfl⟩ := g5
    cases j1 with
    | call t1 =>
      cases t1 with
      | runtime _ => simp [renInstr, renTarget] at g1
      | declaration t =>
        cases j2 with
        | call t2 =>
          cases t2 with
          | declaration _ => simp [renInstr, renTarget] at g2
          | runtime op =>
            cases op with
            | cacheSet x k =>
              simp only [renInstr, renTarget, renOp, BinaryNames.operation, Instruction.call.injEq,
                CallTarget.runtime.injEq, RuntimeOp.cacheSet.injEq] at g2
              obtain ⟨gx, rfl⟩ := g2
              have same : x = name := inj x (by simp [callees]) gx
              subst same
              exact ⟨t, rfl⟩
            | _ => simp [renInstr, renTarget, renOp, BinaryNames.operation] at g2
        | _ => simp [renInstr] at g2
    | _ => simp [renInstr] at g1
  | _ => simp [renInstr] at h2

theorem hasGuard_ren {body : Code} {name : Name} {slot : Nat} {kind : AbiKind}
    (inj : ∀ x, .runtime (.cacheSet x kind) ∈ callees body → ρ x = ρ name → x = name) :
    hasGuard (ρ name) slot kind (renCode ρ body) = hasGuard name slot kind body := by
  apply Bool.eq_iff_iff.mpr
  rw [hasGuard_iff, hasGuard_iff]
  constructor
  · rintro ⟨t', h⟩; exact loadBody_of_ren inj h
  · rintro ⟨t, rfl⟩; exact ⟨_, renCode_loadBody name slot kind t⟩

/-! ### One routing step under a renaming -/

/-- The second module is the first under `ρ`, which keeps the declared names apart, and the
first module mentions declared names only. -/
structure Inv (n n' : Mod) (ρ : Name → Name) : Prop where
  eq : n' = renMod n ρ
  fixed : ∀ x ∈ externals n, ρ x = x
  nodup : (externals n ++ (defined n).map ρ).Nodup
  closed : Mentions n (· ∈ externals n ++ defined n)

variable {n n' out : Mod}

theorem Inv.inj (I : Inv n n' ρ) {a b : Name} (ha : a ∈ externals n ++ defined n)
    (hb : b ∈ externals n ++ defined n) (eq : ρ a = ρ b) : a = b := by
  refine inj_of_nodup (r := ρ) ?_ ha hb eq
  rw [List.map_append]
  have e : (externals n).map ρ = externals n := (List.map_congr_left I.fixed).trans (List.map_id' _)
  rw [e]; exact I.nodup

theorem fresh_declared (m : Mod) (x : Name) : freshEvaluator m x ∉ externals m ++ defined m := by
  intro h
  apply freshEvaluator_not_used m x
  rw [List.mem_append] at h
  rw [Array.mem_append]
  rcases h with h | h
  · exact .inr (by simpa [externals] using h)
  · exact .inl (by simpa [defined] using h)

private theorem at_map {α β : Type} [Inhabited α] [Inhabited β] (xs : Array α) (f : α → β) {i : Nat}
    (bound : i < xs.size) : (xs.map f)[i]! = f xs[i]! := by
  rw [atBang (by simpa using bound), atBang bound, Array.getElem_map]

theorem defined_replace (n : Mod) (i : Nat) (s : Slot) :
    defined (replace n i s) = defined n ++ [freshEvaluator n s.name] := by
  have := congrArg Array.toList (replace_names n i s)
  simpa [defined] using this

/-- The step that installs a cache read. The new renaming sends the new evaluator of the first
module to that of the second. -/
theorem Inv.install {i : Nat} {s : Slot} (I : Inv n n' ρ) (hi : i < n.functions.size)
    (named : n.functions[i]!.name = s.name) :
    Inv (replace n i s) (replace n' i { s with name := ρ s.name })
        (fun x => if x = freshEvaluator n s.name then freshEvaluator n' (ρ s.name) else ρ x) ∧
      (∀ x ∈ externals n ++ defined n,
        (if x = freshEvaluator n s.name then freshEvaluator n' (ρ s.name) else ρ x) = ρ x) ∧
      ∀ x ∈ externals n ++ defined n, x ∈ externals (replace n i s) ++ defined (replace n i s) := by
  have fresh := fresh_declared n s.name
  have agree : ∀ x ∈ externals n ++ defined n,
      (if x = freshEvaluator n s.name then freshEvaluator n' (ρ s.name) else ρ x) = ρ x :=
    fun x h => ite_eq_right fun eq => fresh (by rw [← eq]; exact h)
  have memF : n.functions[i]! ∈ n.functions := by rw [atBang hi]; exact Array.getElem_mem hi
  have knownF : s.name ∈ externals n ++ defined n := named ▸ I.closed.names _ memF
  have sub : ∀ x ∈ externals n ++ defined n, x ∈ externals (replace n i s) ++ defined (replace n i s) := by
    intro x h
    rw [defined_replace]
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, agree, sub⟩
  · generalize hρ : (fun x => if x = freshEvaluator n s.name then freshEvaluator n' (ρ s.name) else ρ x) = ρ₂
    have agree₂ : ∀ x ∈ externals n ++ defined n, ρ₂ x = ρ x := by subst hρ; exact agree
    have new : ρ₂ (freshEvaluator n s.name) = freshEvaluator n' (ρ s.name) := by subst hρ; exact ite_eq_left rfl
    have base : renMod n ρ₂ = renMod n ρ := I.closed.congr agree₂
    have fs : n.functions.map (renFun ρ₂) = n'.functions := by
      have := congrArg (·.functions) base
      rw [← I.eq] at this
      exact this
    have atF : n'.functions[i]! = renFun ρ n.functions[i]! := by
      rw [I.eq, renMod_eq]; exact at_map _ _ hi
    have body : renCode ρ₂ n.functions[i]!.body = renCode ρ n.functions[i]!.body :=
      renCode_congr _ fun t ht x hx => agree₂ x (I.closed.calls _ memF t ht x hx)
    have whole : renMod (replace n i s) ρ₂ =
        { renMod n ρ₂ with functions := (replace n i s).functions.map (renFun ρ₂) } := rfl
    rw [whole, base, ← I.eq]
    unfold ExportRoutingRefinement.replace
    dsimp only
    congr 1
    rw [Array.map_push, Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds, Array.map_setIfInBounds, fs, atF]
    congr 1
    · congr 1
      simp only [renFun, renCode_loadBody, new, agree₂ _ knownF, named, Array.map_empty]
      rw [agree₂ _ knownF]
    · simp only [renFun, new, body]
  · intro x h
    exact (agree x (List.mem_append_left _ h)).trans (I.fixed x h)
  · rw [defined_replace, List.map_append, ← List.append_assoc]
    have old : (defined n).map (fun x => if x = freshEvaluator n s.name then freshEvaluator n' (ρ s.name) else ρ x) =
        (defined n).map ρ := List.map_congr_left fun x h => agree x (List.mem_append_right _ h)
    rw [old]
    refine List.nodup_append.mpr ⟨I.nodup, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton, ite_true] at hb
    subst hb
    rintro rfl
    have ha' : freshEvaluator n' (ρ s.name) ∈ externals n ++ (defined n).map ρ := ha
    rw [← externals_ren (ρ := ρ) n, ← defined_ren, ← I.eq] at ha'
    exact fresh_declared n' (ρ s.name) ha'
  · have old := I.closed.mono sub
    have mem : ∀ g ∈ (replace n i s).functions, g ∈ n.functions ∨
        g = { n.functions[i]! with locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) } ∨
        g = { n.functions[i]! with name := freshEvaluator n s.name } := by
      intro g h
      unfold ExportRoutingRefinement.replace at h
      rcases Array.mem_push.mp h with h | h
      · rw [Array.set!_eq_setIfInBounds] at h
        rcases Array.mem_or_eq_of_mem_setIfInBounds h with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr h)
    have newIn : freshEvaluator n s.name ∈ externals (replace n i s) ++ defined (replace n i s) := by
      rw [defined_replace]; simp
    refine ⟨fun g h => ?_, fun g h t ht x hx => ?_, old.exports, old.initializers, old.dispatch, old.operations,
      old.imports⟩
    · rcases mem g h with h | rfl | rfl
      · exact old.names g h
      · exact old.names n.functions[i]! memF
      · exact newIn
    · rcases mem g h with h | rfl | rfl
      · exact old.calls g h t ht x hx
      · simp only [loadBody, callees, List.mem_cons, List.not_mem_nil, or_false, List.append_nil,
          List.nil_append] at ht
        rcases ht with rfl | rfl
        · simp only [targetNames, List.mem_singleton] at hx; subst hx; exact newIn
        · simp only [targetNames, nameOf?, Option.toList, List.mem_singleton] at hx
          subst hx; exact sub _ knownF
      · exact old.calls _ memF t ht x hx

/-- One request, in the module and in its renaming. -/
theorem routeOne_ren {name : Name} (I : Inv n n' ρ) (known : name ∈ externals n ++ defined n)
    (ok : routeOne n name = .ok out) :
    ∃ out' ρ', routeOne n' (ρ name) = .ok out' ∧ Inv out out' ρ' ∧
      (∀ x ∈ externals n ++ defined n, ρ' x = ρ x) ∧
      (∀ x ∈ externals n ++ defined n, x ∈ externals out ++ defined out) ∧
      out = { n with functions := out.functions } := by
  have inits : n'.initializers.findIdx? (· == ρ name) = n.initializers.findIdx? (· == name) := by
    rw [I.eq, renMod_eq]; dsimp only
    rw [Array.findIdx?_map]
    exact findIdx_inj n.initializers id name fun y mem h => I.inj (I.closed.initializers y mem) known h
  have funs : n'.functions.findIdx? (·.name == ρ name) = n.functions.findIdx? (·.name == name) := by
    rw [I.eq, renMod_eq]; dsimp only
    rw [Array.findIdx?_map]
    exact findIdx_inj n.functions (·.name) name fun y mem h => I.inj (I.closed.names y mem) known h
  have stay : out = n → routeOne n' (ρ name) = .ok n' →
      ∃ out' ρ', routeOne n' (ρ name) = .ok out' ∧ Inv out out' ρ' ∧
        (∀ x ∈ externals n ++ defined n, ρ' x = ρ x) ∧
        (∀ x ∈ externals n ++ defined n, x ∈ externals out ++ defined out) ∧
        out = { n with functions := out.functions } := by
    rintro rfl h
    exact ⟨n', ρ, h, I, fun _ _ => rfl, fun _ h => h, rfl⟩
  cases init : n.initializers.findIdx? (· == name) with
  | none =>
    refine stay ?_ ?_
    · simp [routeOne, init, pure, Except.pure] at ok
      exact ok.symm
    · simp [routeOne, inits, init, pure, Except.pure]
  | some slot =>
    cases found : n.functions.findIdx? (·.name == name) with
    | none =>
      refine stay ?_ ?_
      · simp [routeOne, init, found, pure, Except.pure] at ok
        exact ok.symm
      · simp [routeOne, inits, init, funs, found, pure, Except.pure]
    | some i =>
      obtain ⟨kind, results, operation, outEq⟩ := one_internal init found ok
      obtain ⟨hi, sel, _⟩ := selected found
      have named : n.functions[i]!.name = name := beq_iff_eq.mp sel
      have memF : n.functions[i]! ∈ n.functions := by rw [atBang hi]; exact Array.getElem_mem hi
      have atF : n'.functions[i]! = renFun ρ n.functions[i]! := by
        rw [I.eq, renMod_eq]; exact at_map _ _ hi
      have results' : n'.functions[i]!.results = #[kind] := by rw [atF]; exact results
      have operation' : RuntimeOp.cacheSet (ρ name) kind ∈ n'.runtimeOperations := by
        rw [I.eq, renMod_eq]; exact Array.mem_map.mpr ⟨_, operation, rfl⟩
      obtain ⟨out', ok'⟩ := routeOne_success (inits.trans init) (funs.trans found) results' operation'
      obtain ⟨kind', results'', _, outEq'⟩ := one_internal (inits.trans init) (funs.trans found) ok'
      have sameKind : kind' = kind := by
        rw [results'] at results''
        simpa using results''.symm
      subst sameKind
      have guard : hasGuard (ρ name) slot kind' n'.functions[i]!.body =
          hasGuard name slot kind' n.functions[i]!.body := by
        rw [atF]
        exact hasGuard_ren fun x mem h =>
          I.inj (I.closed.calls _ memF _ mem x (by simp [targetNames, nameOf?])) known h
      have outEq := outEq 0 0
      have outEq' := outEq' 0 0
      rw [guard] at outEq'
      cases g : hasGuard name slot kind' n.functions[i]!.body with
      | true =>
        rw [g] at outEq outEq'
        simp only [↓reduceIte] at outEq outEq'
        subst outEq'
        exact stay outEq ok'
      | false =>
        rw [g] at outEq outEq'
        simp only [Bool.false_eq_true, ↓reduceIte] at outEq outEq'
        subst outEq outEq'
        obtain ⟨inv, agree, sub⟩ := I.install (s := ⟨name, kind', slot, 0, 0⟩) hi named
        exact ⟨_, _, ok', inv, agree, sub, rfl⟩

/-- All requests, in the module and in its renaming. -/
theorem routeList_ren (names : List Name) (I : Inv n n' ρ) (known : ∀ x ∈ names, x ∈ externals n ++ defined n)
    (ok : names.foldlM routeOne n = .ok out) :
    ∃ out' ρ', (names.map ρ).foldlM routeOne n' = .ok out' ∧ Inv out out' ρ' ∧
      (∀ x ∈ externals n ++ defined n, ρ' x = ρ x) ∧
      (∀ x ∈ externals n ++ defined n, x ∈ externals out ++ defined out) ∧
      out = { n with functions := out.functions } := by
  induction names generalizing n n' ρ with
  | nil =>
    cases ok
    exact ⟨n', ρ, rfl, I, fun _ _ => rfl, fun _ h => h, rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, rest⟩ := ok_bind ok
    obtain ⟨mid', ρ₁, first', I₁, agree₁, sub₁, data₁⟩ := routeOne_ren I (known x (by simp)) first
    obtain ⟨out', ρ₂, rest', I₂, agree₂, sub₂, data₂⟩ :=
      ih I₁ (fun y h => sub₁ y (known y (List.mem_cons_of_mem _ h))) rest
    have same : xs.map ρ₁ = xs.map ρ :=
      List.map_congr_left fun y h => agree₁ y (known y (List.mem_cons_of_mem _ h))
    refine ⟨out', ρ₂, ?_, I₂, fun y h => (agree₂ y (sub₁ y h)).trans (agree₁ y h), fun y h => sub₂ y (sub₁ y h),
      data₂.trans (congrArg (fun m : Mod => { m with functions := out.functions }) data₁)⟩
    rw [List.map_cons, List.foldlM_cons, first', ← same]
    exact rest'

/-- Routing commutes with a renaming, up to the names of the evaluators. -/
theorem route_ren {entries : Array Name} (I : Inv n n' ρ) (known : ∀ x ∈ entries, x ∈ externals n ++ defined n)
    (ok : route n entries = .ok out) :
    ∃ out' ρ', route n' (entries.map ρ) = .ok out' ∧ Inv out out' ρ' ∧
      (∀ x ∈ externals n ++ defined n, ρ' x = ρ x) ∧
      (∀ x ∈ externals n ++ defined n, x ∈ externals out ++ defined out) ∧
      out = { n with functions := out.functions } := by
  rw [route, ← Array.foldlM_toList] at ok
  obtain ⟨out', ρ', ok', rest⟩ := routeList_ren entries.toList I (fun x h => known x (by simpa using h)) ok
  refine ⟨out', ρ', ?_, rest⟩
  rw [route, ← Array.foldlM_toList, Array.toList_map]
  exact ok'

/-! ### The lowered module mentions declared names only -/

theorem mentions_of_valid {m : Mod} (valid : validateModule m = .ok ()) (known : Known m) :
    Mentions m (· ∈ externals m ++ defined m) := by
  have key_of : ∀ {op : RuntimeOp} {k : Nat}, callIndex? m (.runtime op) = some k →
      ∃ i ∈ m.imports, i.key = .runtime op := by
    intro op k found
    obtain ⟨lt, hit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have hit : m.imports[k].operation? = some op := by simpa using hit
    refine ⟨m.imports[k], Array.getElem_mem lt, ?_⟩
    unfold Import.operation? at hit; split at hit
    · next h => cases hit; exact h
    · cases hit
  have ofOp : ∀ i ∈ m.imports, ∀ op, i.key = .runtime op → ∀ x ∈ (nameOf? op).toList,
      x ∈ externals m ++ defined m := by
    intro i mem op key x hx
    exact known.imports i (by simpa using mem) op x key (by simpa using hx)
  refine ⟨fun f mem => ?_, fun f mem t ht x hx => ?_, fun x mem => ?_, fun x mem => ?_,
    fun x mem => known.dispatch x (by simpa using mem), fun op mem x hx => ?_, ofOp⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨f, by simpa using mem, rfl⟩)
  · obtain ⟨_, _, flow, checked, _⟩ :=
      validateFunction_facts (validateFunction_ok_of_validateModule m f valid (by simpa using mem))
    obtain ⟨g, sig⟩ := checked_calls checked t ht
    have sig' := (checkIndex_signature m t).symm.trans sig
    cases t with
    | declaration y =>
      simp only [targetNames, List.mem_singleton] at hx
      subst hx
      exact declared_of_signature sig'
    | runtime op =>
      obtain ⟨k, found⟩ := resolved_of_signature sig'
      obtain ⟨i, imem, key⟩ := key_of found
      exact ofOp i imem op key x hx
  · exact List.mem_append_right _ ((valid_names valid).2.2.2 x (by simpa using mem))
  · obtain ⟨s, sig⟩ := initializers_known valid x (by simpa using mem)
    exact declared_of_signature sig
  · have pre := prefix_keys _ _ _ ((imports_iff m).mp (valid_shape valid).2.1).2.2.1
    obtain ⟨j, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
    have inE : ImportKey.runtime m.runtimeOperations[j] ∈
        (m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key) := by
      refine List.mem_map.mpr ⟨runtimeImport j m.runtimeOperations[j], ?_, rfl⟩
      rw [Array.mem_toList_iff]
      exact Array.mem_iff_getElem.mpr ⟨j, by simpa using lt, by simp⟩
    obtain ⟨i, imem, key⟩ := List.mem_map.mp (pre.subset inE)
    exact ofOp i (by simpa using imem) _ key x hx

/-- The renaming of the routed module keeps what the checker needs. -/
theorem separate_routed {m out out' : Mod} {ρ₀ : Name → Name} (S : Separate m ρ₀)
    (M : Mentions m (· ∈ externals m ++ defined m)) (I : Inv out out' ρ')
    (agree : ∀ x ∈ externals m ++ defined m, ρ' x = ρ₀ x)
    (data : out = { m with functions := out.functions }) (memory : m.memory = none) : Separate out ρ' := by
  have imports : out.imports = m.imports := congrArg (·.imports) data
  have dispatch : out.closureDispatch = m.closureDispatch := congrArg (·.closureDispatch) data
  have mem_ : out.memory = m.memory := congrArg (·.memory) data
  refine { fixed := I.fixed, names := I.nodup, keys := ?_, dispatch := ?_, memory := ?_ }
  · rw [imports]
    have same : m.imports.toList.map (fun i => (renImport ρ' i).key) =
        m.imports.toList.map (fun i => (renImport ρ₀ i).key) :=
      List.map_congr_left fun i mem => by
        rw [renImport_congr fun op key x hx => agree x (M.imports i (by simpa using mem) op key x hx)]
    rw [same]; exact S.keys
  · rw [dispatch, List.map_congr_left fun x mem => agree x (M.dispatch x (by simpa using mem))]
    exact S.dispatch
  · intro mem e at_
    rw [mem_, memory] at at_; cases at_

/-! ### The two compilers -/

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
  {hosted : HostedArtifact}

/-- The binary compiler starts from a module that the renaming to binary names keeps apart. -/
theorem compiled_inv (ok : compileBinaryArtifact program entries = .ok art) :
    Inv art.source (BinaryNames.prepare art.source) (BinaryNames.reference art.source) ∧
      Separate art.source (BinaryNames.reference art.source) ∧ Lowered program art.source := by
  obtain ⟨m, low, _, S⟩ := compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  have L := lowered low
  exact ⟨⟨prepare_eq _, reference_external L.valid, S.names, mentions_of_valid L.valid L.known⟩, S, L⟩

/-- The hosted compiler checks that it exports each requested entry. -/
theorem hosted_entries (compiled : FirTalos.hostedBackend.compile program entries = .ok hosted) :
    ∀ e ∈ entries, e ∈ hosted.symbolic.exports := by
  change (do
    let lowered ← Fir.Compiler.Contract.lowerWithTailCalls program
    let routed ← Fir.Wasm.Emit.CachedExport.route lowered entries
    let adapted ← adaptHosted routed
    if entries.all (fun name => (hostedLookupExport adapted name).isSome) then
      return adapted
    else throw "missing requested export in adapted Wasm32 module") = .ok hosted at compiled
  obtain ⟨lowered, _, compiled⟩ := ok_bind compiled
  obtain ⟨routed, _, compiled⟩ := ok_bind compiled
  obtain ⟨adapted, _, compiled⟩ := ok_bind compiled
  split at compiled
  · next all =>
    cases compiled
    intro e mem
    have some_ := (Array.all_eq_true'.mp all) e mem
    cases look : hostedLookupExport hosted e with
    | none => simp [look] at some_
    | some r =>
      obtain ⟨sym, abi⟩ := r
      obtain ⟨idx, found, _⟩ := hostedLookupExport_source_fields look
      exact (adapted_export_lookup_source hosted.adaptedFromSource found).choose_spec.1
  · cases compiled

/-- **Routing commutes with the binary names.** The binary compiler's prepared module routes
without error, and the result is the hosted module under a renaming that gives the binary names
to the names of the lowered module. So the adapter of the hosted module gives its table. -/
theorem routed_rows (compiled : compileBinaryArtifact program entries = .ok art)
    (h : FirTalos.hostedBackend.compile program entries = .ok hosted) :
    ∃ R ρ', route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R ∧
      R = renMod hosted.symbolic ρ' ∧
      (∀ x ∈ externals art.source ++ defined art.source, ρ' x = BinaryNames.reference art.source x) ∧
      hosted.symbolic = { art.source with functions := hosted.symbolic.functions } ∧
      Linker.Rows R hosted.adapted.wasmModule := by
  obtain ⟨m, lower, routed⟩ := hostedCompile_lower_and_route h
  cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans lower)
  obtain ⟨I, S, L⟩ := compiled_inv compiled
  have exported := hosted_entries h
  have exportsEq := route_preserves_exports _ _ _ routed
  have definedOf : ∀ e ∈ hosted.symbolic.exports, e ∈ defined art.source := fun e mem =>
    (valid_names L.valid).2.2.2 e (by rw [exportsEq] at mem; simpa using mem)
  obtain ⟨R, ρ', ok', I', agree, _, data⟩ :=
    route_ren I (fun x mem => List.mem_append_right _ (definedOf x (exported x mem))) routed
  have names : entries.map (BinaryNames.reference art.source) = entries.map binaryName :=
    Array.map_congr_left fun x mem => reference_defined (definedOf x (exported x mem))
  rw [names] at ok'
  have S' := separate_routed S I.closed I' agree data L.memory
  obtain ⟨b, adapted, same⟩ := adapt_ok S' hosted.adaptedFromSource
    (spell' := respell art.source Fir.Wasm.Symbol.spelling) fun e mem => by
      have inS : e ∈ art.source.exports.toList := by rw [← exportsEq]; exact mem
      have def_ := definedOf e (by simpa using mem)
      rw [agree e (List.mem_append_right _ def_), reference_defined def_]
      exact respell_binaryName _ inS
  refine ⟨R, ρ', ok', I'.eq, agree, data, ?_⟩
  rw [← same, I'.eq]
  exact Linker.rows adapted

/-! ### The link of the two artifacts at an entry -/

/-- Relate the selected hosted export to the rows that the linker sees after routing. `R` is the
routed prepared module. It has the slots and the imports of the prepared module. No premise on
lazy constants. -/
structure RoutedLink (art : BinaryArtifact) (entries : Array Name) (entry : Name)
    (hosted : HostedArtifact) (sym : HostedExport) (R : Mod) : Prop where
  routed : route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R
  base : R = { BinaryNames.prepare art.source with functions := R.functions }
  rows : Linker.Rows R hosted.adapted.wasmModule
  /-- Routing keeps the constants of the lowered module. -/
  same : hosted.symbolic.initializers = art.source.initializers
  /-- The hosted module has the cache slots only. -/
  bare : hosted.symbolic.globals = #[]
  selected : ∃ name abi, hostedLookupExport hosted name = some (sym, abi)
  row : ∃ f, R.functions[sym.sourceIndex]? = some f ∧
    f.name = binaryName entry ∧ f.params.map Prod.snd = sym.symbolicFunction.params.map Prod.snd ∧
    f.results = sym.symbolicFunction.results

/-- The link of a compiled binary and the hosted artifact of the same program and entries. -/
theorem RoutedLink.compiled {entry : Name} (compiled : compileBinaryArtifact program entries = .ok art)
    (h : Fir.Compiler.CompiledArtifact FirTalos.hostedBackend program entries entry) :
    ∃ R, RoutedLink art entries entry h.artifact h.exportSymbol R := by
  obtain ⟨R, ρ', ok', eq, agree, data, rows⟩ := routed_rows compiled h.compiled
  obtain ⟨I, _, L⟩ := compiled_inv compiled
  have selected : hostedLookupExport h.artifact entry = some (h.exportSymbol, h.abi) := h.exported
  obtain ⟨idx, found, atF, _, _, name⟩ := hostedLookupExport_source_fields selected
  have exported := (adapted_export_lookup_source h.artifact.adaptedFromSource found).choose_spec.1
  have exportsEq : h.artifact.symbolic.exports = art.source.exports := congrArg (·.exports) data
  have def_ : entry ∈ defined art.source :=
    (valid_names L.valid).2.2.2 entry (by rw [exportsEq] at exported; simpa using exported)
  refine ⟨R, ok', ?_, rows, congrArg (·.initializers) data,
    (congrArg (·.globals) data).trans (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source compiled)).2.1,
    ⟨_, _, selected⟩, renFun ρ' h.exportSymbol.symbolicFunction, ?_, ?_, ?_, rfl⟩
  · have whole : renMod h.artifact.symbolic ρ' =
        { renMod art.source ρ' with functions := (renMod h.artifact.symbolic ρ').functions } := by
      rw [data]; rfl
    rw [eq, whole, I.closed.congr agree, ← prepare_eq]
  · rw [eq, renMod_eq]
    simp [atF]
  · show ρ' h.exportSymbol.symbolicFunction.name = binaryName entry
    rw [name, agree entry (List.mem_append_right _ def_), reference_defined def_]
  · simp [renFun, renLocalBind, Array.map_map, Function.comp_def]

end FirTalos.Routed
