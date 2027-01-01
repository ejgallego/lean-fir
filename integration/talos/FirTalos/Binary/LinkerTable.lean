module

public import FirTalos.Binary.LinkerFlow
public import FirTalos.Binary.LinkerFinal
public import FirTalos.Binary.Linking
public import FirTalos.TailCallRefinementSim
public import FirTalos.HostedAdapterCoverage
public import FirTalos.HostedDirectCallContract
import all FirTalos.HostedBackend
import all FirTalos.TailCallRefinementSim

/-!
# The table of the linking theorem

`Layout` says what the linker does to a module `s`, by names. From it and the two
results of the adapter comes the table of the linking theorem, and the proof that the
linked module has a function for each function that the program can call.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean
open Fir.Wasm (Function CallTarget validateModule validationContext)
open FirTalos.Linking (Table Shape Func)
open private list_mapM_getElem? from FirTalos.HostedBackend
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim

/-- The linked module `out` has the functions of `s`, with the code `c` for the calls of operations. -/
structure Layout (s out : Mod) (c : Code) (ρ : Nat → Nat) : Prop where
  placed : ∀ f ∈ s.functions, (∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g
  stays : ∀ f ∈ s.functions, c (.declaration f.name) = [.call (.declaration f.name)]
  emitted : ∀ f ∈ s.functions, emitted f.body = true
  /-- The code for an operation that a function calls can be left at its end only. -/
  falls : ∀ f ∈ s.functions, ∀ t ∈ targets f.body, ∀ k, callIndex? s t = some k → k < s.imports.size → Falls (c t) ∧ c t ≠ []
  closed : out.imports = #[]

theorem Placed.afterKeep {f g h : Fn} {c : Code} {ρ : Nat → Nat}
    (placed : Placed c ρ g h) (k : Kept keep f g) : Placed c ρ f h := by
  obtain ⟨xs, before⟩ := k.locals
  obtain ⟨ys, after⟩ := placed.locals
  exact ⟨placed.name.trans k.name, placed.params.trans k.params, placed.results.trans k.results,
    ⟨xs ++ ys, by rw [after, before, List.append_assoc]⟩,
    by rw [placed.body, k.body, subst_keep], k.name ▸ placed.stays⟩

/-- **General linker layout theorem.** If every function of `m` survives the front end into
`s` up to `Kept keep`, the linker's steps and pruning satisfy `shape` on `s`, every
function of `m` has a free name and emitted body, and every call target resolved to an
import of `m` falls through with nonempty code, then `Layout m out c ρ` holds. -/
theorem layout_of_kept {m s out : Mod} {c : Code} {ρ : Nat → Nat}
    (through : ∀ f ∈ m.functions, ∃ g ∈ s.functions, Kept keep f g)
    (shape : ∀ f ∈ s.functions, Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g))
    (free : ∀ f ∈ m.functions, Free f.name)
    (code : ∀ f ∈ m.functions, emitted f.body = true)
    (falls : ∀ f ∈ m.functions, ∀ t ∈ targets f.body, ∀ k,
      callIndex? m t = some k → k < m.imports.size → Falls (c t) ∧ c t ≠ [])
    (closed : out.imports = #[]) : Layout m out c ρ := by
  have step (f : Fn) (mem : f ∈ m.functions) :
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g) := by
    obtain ⟨g, atG, k⟩ := through f mem
    obtain ⟨stays, kept⟩ := shape g atG (by rw [k.name]; exact free f mem)
    rw [k.name] at stays kept
    refine ⟨stays, fun found => ?_⟩
    obtain ⟨h, atH, placed⟩ := kept found
    exact ⟨h, atH, placed.afterKeep k⟩
  exact ⟨fun f mem => (step f mem).2, fun f mem => (step f mem).1, code, falls, closed⟩

/-- The form of the linker's output gives the layout. `s` can have fewer functions than the
module `s'` that the steps see: that one has the panic report in it. -/
theorem layout_of_shape {s s' out : Mod} {c : Code} {ρ : Nat → Nat} (sub : ∀ f ∈ s.functions, f ∈ s'.functions)
    (shape : ∀ f ∈ s'.functions, Free f.name → c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g))
    (free : ∀ f ∈ s.functions, Free f.name) (code : ∀ f ∈ s.functions, emitted f.body = true)
    (falls : ∀ t k, callIndex? s t = some k → k < s.imports.size → Falls (c t) ∧ c t ≠ [])
    (closed : out.imports = #[]) : Layout s out c ρ :=
  layout_of_kept (fun f mem => ⟨f, sub f mem, .refl f⟩) shape free code (fun _ _ t _ => falls t) closed

theorem terminal_checked {m : Mod} {f : Fn} (valid : validateModule m = .ok ()) (mem : f ∈ m.functions) :
    functionTerminal m f = terminal f.body := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule m f valid (by simpa using mem)
  obtain ⟨flow, checked⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction m f ok
  refine functionTerminal_eq ⟨flow, ?_⟩
  exact (checkInstructions_unindexed_eq_indexed m f
    (Fir.Wasm.localNamesNodup_of_validateFunction m f ok) [] (some []) f.body).trans checked

/-- What the adapter gives. -/
structure Rows (m : Mod) (w : Wasm.Module) : Prop where
  valid : validateModule m = .ok ()
  imports : w.imports = m.imports.toList.map importDecl
  row : ∀ (i : Nat) (f : Fn), m.functions[i]? = some f → ∃ f' : Wasm.Function, w.funcs[i]? = some f' ∧ function m f = .ok f'
  size : w.funcs.length = m.functions.size

theorem rows {m : Mod} {spell : Name → String} {a : AdaptedModule} (ok : adapt m spell = .ok a) :
    Rows m a.wasmModule := by
  have valid := Correctness.adapt_source_valid ok
  obtain ⟨rs, mapped, eq⟩ := HostedSteps.adapt_of_checked spell valid
  dsimp only at eq
  rw [ok] at eq
  split at eq
  · cases eq
    refine ⟨valid, rfl, fun i f at_ => list_mapM_getElem? mapped (by simpa using at_), ?_⟩
    have len : ∀ {xs : List Fn} {ys : List Wasm.Function}, xs.mapM (function m) = .ok ys → ys.length = xs.length := by
      intro xs
      induction xs with
      | nil => intro ys h; cases h; rfl
      | cons x xs ih =>
        intro ys h
        rw [List.mapM_cons] at h
        obtain ⟨y, _, h⟩ := bind_ok h
        obtain ⟨zs, hz, h⟩ := bind_ok h
        cases h; simp [ih hz]
    simpa using len mapped
  · cases eq

theorem findFVar_append {α β : Type} : ∀ {xs : List (FVarId × α)} {ys : List (FVarId × β)} {v : FVarId} {i : Nat} (zs : List FVarId),
    ys.map (·.1) = xs.map (·.1) ++ zs → findFVar? xs v = some i → findFVar? ys v = some i
  | [], _, _, _, _, _, h => by rw [findFVar?] at h; cases h
  | (x, a) :: xs, [], v, i, zs, eq, h => by simp at eq
  | (x, a) :: xs, (y, b) :: ys, v, i, zs, eq, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, eq⟩ := eq
    rw [findFVar?] at h ⊢
    split at h
    · next e => rw [ite_eq_left e]; exact h
    · next e =>
      rw [ite_eq_right e]
      obtain ⟨j, found, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [findFVar_append zs eq found]; rfl

variable {s out : Mod} {c : Code} {ρ : Nat → Nat}

/-- Where the linker puts things. The first two arguments fix it. -/
def table (s out : Mod) (c : Code) (ρ : Nat → Nat) : Table where
  code j k q := ∃ f g t L, s.functions[j - s.imports.size]? = some f ∧ g ∈ out.functions ∧ Placed c ρ f g ∧
    callIndex? s t = some k ∧ t ∈ targets f.body ∧ instructions out g L (regl ρ (c t)) = .ok q
  shape j := match s.functions[j - s.imports.size]? with
    | none => ⟨0, 0⟩
    | some f => ⟨f.params.size + f.locals.size, match out.functions.find? (·.name == f.name) with
      | none => 0
      | some g => g.locals.size - f.locals.size⟩
  kept k := ∃ f, s.functions[k - s.imports.size]? = some f ∧ ∃ g ∈ out.functions, g.name = f.name
  func k := match s.functions[k - s.imports.size]? with
    | none => 0
    | some f => (out.functions.findIdx? (·.name == f.name)).getD 0
  global := ρ
  live i := ρ i < out.cacheGlobalKinds.size + out.globals.size

theorem Code.append {T : Table} {m : Wasm.Module} {j : Nat} {p p' q q' : Wasm.Program}
    (a : FirTalos.Linking.Code T m j p p') (b : FirTalos.Linking.Code T m j q q') :
    FirTalos.Linking.Code T m j (p ++ q) (p' ++ q') := by
  induction a with
  | nil => exact b
  | plain k _ ih => exact .plain k ih
  | operation i u _ ih => rw [List.append_assoc]; exact .operation i u ih
  | call i k _ ih => exact .call i k ih
  | block x _ _ ih => exact .block x ih
  | loop x _ _ ih => exact .loop x ih
  | iff x y _ _ _ ih => exact .iff x y ih
  | br _ ih => exact .br ih
  | ret _ ih => exact .ret ih

/-- A name finds its function. -/
theorem find_name {m : Mod} (valid : validateModule m = .ok ()) {g : Fn} (mem : g ∈ m.functions) :
    ∃ i, m.functions.findIdx? (·.name == g.name) = some i ∧ m.functions[i]? = some g ∧
      m.functions.find? (·.name == g.name) = some g := by
  have once := HostedSteps.validateModule_functionsNodup valid
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  have idx : m.functions.findIdx? (·.name == m.functions[i].name) = some i := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨lt, by simp, fun j before => ?_⟩
    intro same
    exact List.pairwise_iff_getElem.mp once j i (by simp; omega) (by simpa using lt) before
      (by simpa using same)
  refine ⟨i, idx, Array.getElem?_eq_getElem lt, ?_⟩
  rw [Array.find?_eq_some_iff_getElem]
  exact ⟨by simp, i, lt, rfl, fun j before => by
    have := (Array.findIdx?_eq_some_iff_getElem.mp idx).2.2 j before
    simpa using this⟩

/-- An index behind the imports belongs to a function of the module. -/
theorem defined_target {m : Mod} {t : CallTarget} {k : Nat} (idx : callIndex? m t = some k) (ge : m.imports.size ≤ k) :
    ∃ (i : Nat) (lt : i < m.functions.size), t = .declaration m.functions[i].name ∧ k = m.imports.size + i := by
  cases t with
  | runtime op =>
    simp only [callIndex?, findImportTarget?] at idx
    have := (Array.findIdx?_eq_some_iff_getElem.mp idx).1
    omega
  | declaration n =>
    have found : findFunctionTarget? m n = some k := by
      rw [callIndex?] at idx
      cases e : findImportTarget? m (.declaration n) with
      | none => rw [e] at idx; exact idx
      | some i =>
        rw [e] at idx; cases idx
        rw [findImportTarget?] at e
        have := (Array.findIdx?_eq_some_iff_getElem.mp e).1
        omega
    rw [findFunctionTarget?] at found
    obtain ⟨i, idx', rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨lt, named, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp idx'
    exact ⟨i, lt, by rw [eq_of_beq named], rfl⟩

theorem fits {w : Wasm.Module} (L : Layout s out c ρ) (S : Rows s w) {j : Nat} {f g : Fn}
    (at_ : s.functions[j - s.imports.size]? = some f) (mem : g ∈ out.functions) (P : Placed c ρ f g) :
    Fits (table s out c ρ) s out w j c ρ f g where
  imports k := by rw [S.imports, List.getElem?_eq_none_iff]; simp
  global := rfl
  live _ h := h
  locals v i found := by
    obtain ⟨extra, eq⟩ := P.locals
    refine findFVar_append (extra.map (·.1)) ?_ found
    have := congrArg (List.map (·.1)) eq
    simp only [slots, List.map_append, List.map_map, Function.comp_def] at this
    rw [List.map_append, List.map_append, P.params, this, List.append_assoc]
  operation t k labels q inside idx _ ok := ⟨f, g, t, labels, at_, mem, P, idx, inside, ok⟩
  call t k labels q idx ge ok := by
    obtain ⟨i, lt, rfl, rfl⟩ := defined_target idx ge
    · have here : s.functions[s.imports.size + i - s.imports.size]? = some s.functions[i] := by
        rw [Nat.add_sub_cancel_left]; exact Array.getElem?_eq_getElem lt
      rw [L.stays _ (Array.getElem_mem lt)] at ok
      simp only [regl, reglOne] at ok
      obtain ⟨a, as, one, none_, rfl⟩ := instructions_cons ok
      rw [instructions] at none_; cases none_
      rw [instruction] at one
      split at one
      case h_2 => cases one
      next x there =>
      cases one
      rw [callIndex?] at there
      have empty : findImportTarget? out (.declaration s.functions[i].name) = none := by
        rw [findImportTarget?, L.closed]; simp
      rw [empty] at there
      have there : findFunctionTarget? out s.functions[i].name = some x := there
      rw [findFunctionTarget?, L.closed] at there
      obtain ⟨y, at', rfl⟩ := Option.map_eq_some_iff.mp there
      obtain ⟨lt', named', _⟩ := Array.findIdx?_eq_some_iff_getElem.mp at'
      refine ⟨⟨_, here, _, Array.getElem_mem lt', eq_of_beq named'⟩, ?_⟩
      simp only [table, here, at']
      simp

mutual
/-- The adapter finds the target of each call. -/
theorem targets_found {m : Mod} {f : Fn} : ∀ (p : List Ins) (L : LabelContext) (q : Wasm.Program),
    instructions m f L p = .ok q → ∀ t ∈ targets p, ∃ k, callIndex? m t = some k
  | [], _, _, _, t, mem => by rw [targets] at mem; cases mem
  | i :: p, L, q, ok, t, mem => by
    obtain ⟨j, js, one, rest, _⟩ := instructions_cons ok
    rw [targets] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact targetsOne_found i L j one t mem
    · exact targets_found p L js rest t mem
termination_by p => sizeOf p
theorem targetsOne_found {m : Mod} {f : Fn} (i : Ins) (L : LabelContext) (q : Wasm.Instruction)
    (ok : instruction m f L i = .ok q) (t : CallTarget) (mem : t ∈ targetsOne i) : ∃ k, callIndex? m t = some k := by
  cases i with
  | call u =>
    rw [targetsOne] at mem; cases List.mem_singleton.mp mem
    rw [instruction] at ok
    split at ok
    · next k at_ => exact ⟨k, at_⟩
    · cases ok
  | block l b =>
    rw [instruction] at ok; obtain ⟨x, hx, _⟩ := bind_ok ok
    exact targets_found b _ x hx t (by rwa [targetsOne] at mem)
  | loop l b =>
    rw [instruction] at ok; obtain ⟨x, hx, _⟩ := bind_ok ok
    exact targets_found b _ x hx t (by rwa [targetsOne] at mem)
  | ifElse a b =>
    rw [instruction] at ok; obtain ⟨x, hx, ok⟩ := bind_ok ok; obtain ⟨y, hy, _⟩ := bind_ok ok
    rw [targetsOne] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact targets_found a _ x hx t mem
    · exact targets_found b _ y hy t mem
  | _ => simp [targetsOne] at mem
termination_by sizeOf i
end

/-- The code for any call that the program makes can be left at its end only. -/
theorem Layout.fine (L : Layout s out c ρ) {f : Fn} (mem : f ∈ s.functions) {t : CallTarget} (called : t ∈ targets f.body)
    (found : ∃ k, callIndex? s t = some k) :
    Falls (c t) ∧ c t ≠ [] := by
  obtain ⟨k, at_⟩ := found
  rcases Nat.lt_or_ge k s.imports.size with lt | ge
  · exact L.falls f mem t called k at_ lt
  · obtain ⟨i, lt, rfl, _⟩ := defined_target at_ ge
    rw [L.stays _ (Array.getElem_mem lt)]
    exact ⟨by simp [Falls, flows, flowsOne], by simp⟩

/-- The linked module has a function for each one that the program can call. -/
theorem linked_funcs {w W : Wasm.Module} (L : Layout s out c ρ) (S : Rows s w) (O : Rows out W) :
    ∀ k f, (table s out c ρ).kept k → w.imports[k]? = none → w.funcs[k - w.imports.length]? = some f →
      ∃ g, W.funcs[(table s out c ρ).func k]? = some g ∧ Func (table s out c ρ) w k f g := by
  intro k f' kept _ found
  obtain ⟨f, at_, there⟩ := kept
  obtain ⟨g, mem, P⟩ := L.placed f (Array.mem_of_getElem? at_) there
  have F := fits L S at_ mem P
  have len : w.imports.length = s.imports.size := by rw [S.imports]; simp
  obtain ⟨f₂, found₂, fok⟩ := S.row _ _ at_
  rw [len, found₂] at found; cases found
  obtain ⟨i, idx, atG, first⟩ := find_name O.valid mem
  rw [P.name] at idx first
  obtain ⟨g', foundG, gok⟩ := O.row _ _ atG
  have func : (table s out c ρ).func k = i := by simp only [table, at_, idx, Option.getD_some]
  refine ⟨g', by rw [func]; exact foundG, ?_⟩
  unfold function at fok gok
  obtain ⟨p, hp, fok⟩ := bind_ok fok
  obtain ⟨q, hq, gok⟩ := bind_ok gok
  cases fok; cases gok
  obtain ⟨extra, more⟩ := P.locals
  have size : g.locals.size = f.locals.size + extra.length := by
    have := congrArg List.length more
    simpa [slots] using this
  have shape : (table s out c ρ).shape k = ⟨f.params.size + f.locals.size, g.locals.size - f.locals.size⟩ := by
    simp only [table, at_, first]
  refine ⟨by dsimp only; rw [P.params], by dsimp only; rw [P.results], ?_, ?_, ?_⟩
  · refine ⟨extra.map fun x => valueType x.2, ?_, ?_⟩
    · rw [shape]; simp [size]
    · have := congrArg (List.map fun x => valueType x.2) more
      simpa [slots, Function.comp_def, abiKind] using this
  · rw [shape]; simp
  · dsimp only
    refine Code.append (adapted F f.body [] p q (List.Subset.refl _) (L.emitted f (Array.mem_of_getElem? at_))
      (fun i used => code_globals O.valid mem i (by rw [P.body]; exact used)) hp (by rw [← P.body]; exact hq)) ?_
    rw [terminal_checked S.valid (Array.mem_of_getElem? at_), terminal_checked O.valid mem, P.body,
      terminal_linked fun t mem => L.fine (Array.mem_of_getElem? at_) mem (targets_found f.body [] p hp t mem)]
    unfold terminal
    split
    · exact .nil
    · split
      all_goals first | exact .nil | exact .plain .unreachable .nil

/-- The linking theorem's premises for a linked module. Open are the operations and the globals. -/
theorem linked_of_layout {H V : Type} {w W : Wasm.Module} (L : Layout s out c ρ) (S : Rows s w) (O : Rows out W)
    {env : Wasm.HostEnv H} {R : Wasm.Store H → Wasm.Store Unit → Prop} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store H → Prop}
    (operations : ∀ j k imp q, (table s out c ρ).code j k q → w.imports[k]? = some imp →
      FirTalos.Linking.Operation w W env R view full ends ((table s out c ρ).shape j) k q)
    (get : ∀ {a b} (i : Nat) (v : Wasm.Value), (table s out c ρ).live i → R a b → a.globals.globals[i]? = some v →
      b.globals.globals[ρ i]? = some v)
    (set : ∀ {a b} (i : Nat) (v : Wasm.Value) {old}, (table s out c ρ).live i → R a b → a.globals.globals[i]? = some old →
      R { a with globals := { globals := a.globals.globals.set i v } }
        { b with globals := { globals := b.globals.globals.set (ρ i) v } }) :
    FirTalos.Linking.Linked (table s out c ρ) w W env R view full ends where
  closed := by rw [O.imports, L.closed]; rfl
  funcs := linked_funcs L S O
  operations := operations
  globalGet := get
  globalSet := set
end FirTalos.Linker
