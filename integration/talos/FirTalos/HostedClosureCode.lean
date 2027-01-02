module

public import FirTalos.HostedClosureShapes
public import FirTalos.ExportRoutingRefinementTransfer
public import FirTalos.Binary.MarkerLoopCode
import all Fir.Wasm.Emit.TailCall

/-!
# The closure rows in the code of a hosted module

The rows of the lowered module reach the Wasm code: neither the routing of exports nor the elimination of tail calls
changes them, and the adapter keeps their form. So a call of a closure test is followed directly by its branch, and the
branch begins with one projection for each parameter that is not erased.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ClosureShapes

open Lean (FVarId Name)
open Lean.Compiler
open Fir.Wasm Fir.LeanIR
open Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open FirTalos.Linker (targets targetsOne)
open FirTalos.ExportRoutingRefinement
open FirTalos.MarkerLoop (rw_nil rw_cons rw1_plain rw1_ifElse rw1_loop isCall isNest rewritten_body rewritten_same)
open Fir.Wasm.Emit.TailCall (parameterAssignments localInitializations)
open Fir.Wasm.Emit.TailCall (rewriteInstructions rewriteInstruction freshLoopLabel
  containsDirectSelfTailCall)
open Fir.Wasm.Emit.TailCall (restartInstructions)

variable {program : ImpureProgram} {f : Fir.Wasm.Function} {l : FVarId} {r : List Instruction}

/-! ## Tail calls -/

private theorem loads_rewrite {n : Nat} {loads : List Instruction} (h : Loads n loads) (body : List Instruction) :
    (rewriteInstructions f l r (loads ++ body)).1 = loads ++ (rewriteInstructions f l r body).1 := by
  induction h with
  | nil => rfl
  | const _ ih | get _ ih | proj _ _ ih => rw [List.cons_append, rw_cons _ rfl, rw1_plain rfl, ih, List.cons_append]

private theorem rw1_block (x : FVarId) (b : List Instruction) :
    (rewriteInstruction f l r (.block x b)).1 = .block x (rewriteInstructions f l r b).1 := by
  rw [rewriteInstruction.eq_def]

private theorem packs_rewrite (restart : Packs program r) {code : List Instruction} (h : Packs program code) :
    Packs program (rewriteInstructions f l r code).1 := by
  induction h with
  | nil => rw [rw_nil]; exact .nil
  | @quiet i c silent h1 h2 h3 _ ih =>
    have call : isCall i = false := by cases i <;> first | rfl | (simp [targetsOne] at silent)
    have nest : isNest i = false := by
      cases i <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _)
    rw [rw_cons _ call, rw1_plain nest]
    exact .quiet silent h1 h2 h3 ih
  | @called t c good rest ih =>
    rw [rewriteInstructions.eq_def]
    split
    · split
      · exact restart
      · next e _ => cases e; exact .called trivial rest
    · split
      · exact restart
      · next e _ => cases e; exact .called trivial rest
    · next e =>
      cases e
      show Packs program ((rewriteInstruction f l r (.call t)).1 :: _)
      rw [rw1_plain rfl]
      exact .called good ih
    · next e => cases e
  | inBlock _ _ ih ih' => rw [rw_cons _ rfl, rw1_block]; exact .inBlock ih ih'
  | inLoop _ _ ih ih' => rw [rw_cons _ rfl, rw1_loop]; exact .inLoop ih ih'
  | branch _ _ _ ih ih' ih'' => rw [rw_cons _ rfl, rw1_ifElse]; exact .branch ih ih' ih''
  | row count loads _ _ _ ih ih' ih'' =>
    rw [rw_cons _ rfl, rw1_plain rfl, rw_cons _ rfl, rw1_ifElse, loads_rewrite loads]
    exact .row count loads ih ih' ih''

private theorem packs_restart (f : Fir.Wasm.Function) (l : FVarId) : Packs program (restartInstructions f l) := by
  unfold restartInstructions
  refine .append (.append (.plain fun i mem => ?_) (.plain fun i mem => ?_)) (.flat (by simp [targetsOne]))
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    simp [targetsOne]
  · unfold localInitializations at mem
    obtain ⟨⟨x, kind⟩, _, mem⟩ := List.mem_flatMap.mp mem
    dsimp only at mem
    split at mem
    · rcases List.mem_append.mp mem with mem | mem
      · cases kind
        case float32 =>
          change i ∈ [_, _] at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · simp [targetsOne]
          · obtain rfl := List.mem_singleton.mp mem
            simp [targetsOne]
        all_goals
          change i ∈ [_] at mem
          obtain rfl := List.mem_singleton.mp mem
          simp [targetsOne]
      · obtain rfl := List.mem_singleton.mp mem
        simp [targetsOne]
    · cases mem

private theorem packs_rewriteFunction (h : Packs program f.body) : Packs program (TailCall.rewriteFunction f).1.body := by
  cases tail : containsDirectSelfTailCall f f.body with
  | false => rw [rewritten_same tail]; exact h
  | true =>
    unfold TailCall.rewriteFunction
    simp only [tail, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine .inLoop ?_ .nil
    split
    · exact .append (packs_rewrite (packs_restart ..) h) (.flat (by simp [targetsOne]))
    · exact packs_rewrite (packs_restart ..) h

/-! ## Routing -/

private theorem packs_routed {m n : Fir.Wasm.Module} {p : Plan} (img : Image m n p)
    (h : ∀ f ∈ m.functions, Packs program f.body) : ∀ f ∈ n.functions, Packs program f.body := by
  intro f mem
  obtain ⟨j, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  have row := img.row j lt
  rw [getElem!_pos n.functions j lt] at row
  rw [row]
  have valid := img.valid j lt
  cases at_ : p.row j with
  | original i =>
    rw [at_] at valid
    show Packs program m.functions[i]!.body
    rw [getElem!_pos m.functions i valid]
    exact h _ (Array.getElem_mem _)
  | cached s a =>
    have quiet : ∀ {i : Instruction}, targetsOne i = [] → Packs program [i] := .flat
    show Packs program (loadBody s.name s.slot s.kind a)
    exact .cons (quiet (by simp [targetsOne])) (.branch .nil
      (.called trivial (.called trivial (.cons (quiet (by simp [targetsOne])) (.cons (quiet (by simp [targetsOne]))
        (quiet (by simp [targetsOne]))))))
      (.cons (quiet (by simp [targetsOne])) (quiet (by simp [targetsOne]))))

/-- The functions of a hosted module keep the rows that lowering emits. -/
theorem packs_of_compile {entries : Array Name} {entry : Name}
    (art : Fir.Compiler.CompiledArtifact FirTalos.hostedBackend program entries entry) :
    ∀ f ∈ art.artifact.symbolic.functions, Packs program f.body := by
  obtain ⟨m, n, res, order⟩ := reordered_of_compile art
  have eq := (FirTalos.TailCallRefinement.eliminateDirectSelfCalls_module_eq order.elim).2.2
  rw [order.output, eq]
  intro f mem
  obtain ⟨g, inside, rfl⟩ := Array.mem_map.mp mem
  exact packs_rewriteFunction (packs_routed (route_image order.valid order.routed).1 (packs_of_lower order.lowered) g inside)

/-! ## The Wasm code -/

/-- The call of a closure operation other than a test or a projection, of another operation, or of a function. -/
def Ordinary (imports : Array Import) (l : Nat) : Prop :=
  ∀ row, imports[l]? = some row → ∀ op, row.key = .runtime op →
    (∀ f arity fixed, op ≠ .closureMatches f arity fixed) ∧ ∀ f arity fixed i k, op ≠ .closureProj f arity fixed i k

/-- Code with `n` projections at its front, see `Loads`. -/
inductive WasmLoads (imports : Array Import) : Nat → Wasm.Program → Prop
  | nil : WasmLoads imports 0 []
  | const {n v c} : WasmLoads imports n c → WasmLoads imports n (.const v :: c)
  | get {n x c} : WasmLoads imports n c → WasmLoads imports n (.localGet x :: c)
  | proj {n l row f arity fixed i k c} : imports[l]? = some row → row.key = .runtime (.closureProj f arity fixed i k) →
      ProjectedKind k → WasmLoads imports n c → WasmLoads imports (n + 1) (.call l :: c)

/-- `Packs` for the code that the adapter emits. -/
inductive WasmPacks (program : ImpureProgram) (imports : Array Import) : Wasm.Program → Prop
  | nil : WasmPacks program imports []
  | quiet {i c} : (∀ l, i ≠ .call l) → (∀ p q b x y, i ≠ .block p q b x y) → (∀ p q b x y, i ≠ .loop p q b x y) →
      (∀ p q a b x y, i ≠ .iff p q a b x y) → WasmPacks program imports c → WasmPacks program imports (i :: c)
  | called {l c} : Ordinary imports l → WasmPacks program imports c → WasmPacks program imports (.call l :: c)
  | inBlock {b c} : WasmPacks program imports b → WasmPacks program imports c →
      WasmPacks program imports (.block 0 0 b :: c)
  | inLoop {b c} : WasmPacks program imports b → WasmPacks program imports c →
      WasmPacks program imports (.loop 0 0 b :: c)
  | branch {a b c} : WasmPacks program imports a → WasmPacks program imports b → WasmPacks program imports c →
      WasmPacks program imports (.iff 0 0 a b :: c)
  | row {l row f arity fixed n loads body other c} : imports[l]? = some row →
      row.key = .runtime (.closureMatches f arity fixed) → Projections program f fixed n → WasmLoads imports n loads →
      WasmPacks program imports body → WasmPacks program imports other → WasmPacks program imports c →
      WasmPacks program imports (.call l :: .iff 0 0 (loads ++ body) other :: c)

theorem WasmPacks.append {imports : Array Import} {a b : Wasm.Program} (ha : WasmPacks program imports a)
    (hb : WasmPacks program imports b) : WasmPacks program imports (a ++ b) := by
  induction ha with
  | nil => exact hb
  | quiet h1 h2 h3 h4 _ ih => exact .quiet h1 h2 h3 h4 ih
  | called h _ ih => exact .called h ih
  | inBlock h _ _ ih => exact .inBlock h ih
  | inLoop h _ _ ih => exact .inLoop h ih
  | branch h h' _ _ _ ih => exact .branch h h' ih
  | row h1 h2 h3 h4 h5 h6 _ _ _ ih => exact .row h1 h2 h3 h4 h5 h6 ih

private theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

variable {m : Fir.Wasm.Module}

private theorem cons_ok {labels : LabelContext} {i : Instruction} {c : List Instruction} {out : Wasm.Program}
    (ok : FirTalos.instructions m f labels (i :: c) = .ok out) :
    ∃ i' c', FirTalos.instruction m f labels i = .ok i' ∧ FirTalos.instructions m f labels c = .ok c' ∧ out = i' :: c' := by
  rw [FirTalos.instructions.eq_def] at ok
  obtain ⟨i', one, ok⟩ := ok_bind ok
  obtain ⟨c', rest, ok⟩ := ok_bind ok
  cases ok
  exact ⟨i', c', one, rest, rfl⟩

private theorem call_ok {labels : LabelContext} {t : CallTarget} {i : Wasm.Instruction}
    (ok : FirTalos.instruction m f labels (.call t) = .ok i) : ∃ l, callIndex? m t = some l ∧ i = .call l := by
  rw [FirTalos.instruction.eq_def] at ok
  dsimp only at ok
  cases at_ : callIndex? m t with
  | none => rw [at_] at ok; cases ok
  | some l => rw [at_] at ok; cases ok; exact ⟨l, rfl, rfl⟩

/-- The import that a runtime operation resolves to has its key. -/
private theorem runtime_row {op : RuntimeOp} {l : Nat} (ok : callIndex? m (.runtime op) = some l) :
    ∃ row, m.imports[l]? = some row ∧ row.key = .runtime op := by
  obtain ⟨lt, at_, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (show findImportTarget? m (.runtime op) = some l from ok)
  refine ⟨_, Array.getElem?_eq_getElem lt, ?_⟩
  simp only [Import.operation?] at at_
  split at at_
  · next key => rw [key]; simpa using at_
  · simp at at_

private theorem ordinary {t : CallTarget} (good : Good program t) {l : Nat} (ok : callIndex? m t = some l) :
    Ordinary m.imports l := by
  intro row at_ op key
  cases t with
  | runtime op' =>
    obtain ⟨row', at_', key'⟩ := runtime_row ok
    cases Option.some.inj (at_.symm.trans at_')
    cases key.symm.trans key'
    constructor <;> (rintro _ _ _ ; first | rintro rfl | rintro _ _ rfl) <;> exact good
  | declaration name =>
    exfalso
    simp only [callIndex?] at ok
    cases found : findImportTarget? m (.declaration name) with
    | some k =>
      rw [found] at ok
      cases ok
      obtain ⟨lt, at', _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      cases Option.some.inj ((Array.getElem?_eq_getElem lt).symm.trans at_)
      simp [Import.declaration?, key] at at'
    | none =>
      rw [found] at ok
      obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp (show (_ : Option Nat).map _ = some l from ok)
      have := (Array.getElem?_eq_some_iff.mp at_).1
      omega

private theorem loads_adapted {n : Nat} {loads body : List Instruction} (h : Loads n loads) {labels : LabelContext} :
    ∀ {out : Wasm.Program}, FirTalos.instructions m f labels (loads ++ body) = .ok out →
      ∃ loads' body', out = loads' ++ body' ∧ WasmLoads m.imports n loads' ∧
        FirTalos.instructions m f labels body = .ok body' := by
  induction h with
  | nil => exact fun ok => ⟨[], _, rfl, .nil, ok⟩
  | const _ ih =>
    intro out ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    obtain ⟨loads', body', rfl, h, last⟩ := ih rest
    rw [FirTalos.instruction.eq_def] at one
    cases one
    exact ⟨_ :: loads', body', rfl, .const h, last⟩
  | get _ ih =>
    intro out ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    obtain ⟨loads', body', rfl, h, last⟩ := ih rest
    rw [FirTalos.instruction.eq_def] at one
    dsimp only at one
    split at one
    · cases one
      exact ⟨_ :: loads', body', rfl, .get h, last⟩
    · cases one
  | proj kind _ ih =>
    intro out ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    obtain ⟨loads', body', rfl, h, last⟩ := ih rest
    obtain ⟨l, at_, rfl⟩ := call_ok one
    obtain ⟨row, found, key⟩ := runtime_row at_
    exact ⟨_ :: loads', body', rfl, .proj found key kind h, last⟩

private theorem quiet_adapted {i : Instruction} {i' : Wasm.Instruction} {labels : LabelContext}
    (silent : targetsOne i = []) (h1 : ∀ l b, i ≠ .block l b) (h2 : ∀ l b, i ≠ .loop l b) (h3 : ∀ a b, i ≠ .ifElse a b)
    (ok : FirTalos.instruction m f labels i = .ok i') :
    (∀ l, i' ≠ .call l) ∧ (∀ p q b x y, i' ≠ .block p q b x y) ∧ (∀ p q b x y, i' ≠ .loop p q b x y) ∧
      ∀ p q a b x y, i' ≠ .iff p q a b x y := by
  rw [FirTalos.instruction.eq_def] at ok
  cases i with
  | call => simp [targetsOne] at silent
  | block => exact absurd rfl (h1 _ _)
  | loop => exact absurd rfl (h2 _ _)
  | ifElse => exact absurd rfl (h3 _ _)
  | localGet | localGetObject | localSet | br =>
    dsimp only at ok
    split at ok <;> cases ok
    exact ⟨nofun, nofun, nofun, nofun⟩
  | _ => cases ok; exact ⟨nofun, nofun, nofun, nofun⟩

private theorem packs_adapted {code : List Instruction} (h : Packs program code) :
    ∀ {labels : LabelContext} {out : Wasm.Program}, FirTalos.instructions m f labels code = .ok out →
      WasmPacks program m.imports out := by
  induction h with
  | nil => intro _ _ ok; rw [FirTalos.instructions.eq_def] at ok; cases ok; exact .nil
  | quiet silent h1 h2 h3 _ ih =>
    intro _ _ ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    obtain ⟨g1, g2, g3, g4⟩ := quiet_adapted silent h1 h2 h3 one
    exact .quiet g1 g2 g3 g4 (ih rest)
  | called good _ ih =>
    intro _ _ ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    obtain ⟨l, at_, rfl⟩ := call_ok one
    exact .called (ordinary good at_) (ih rest)
  | inBlock _ _ ih ih' =>
    intro _ _ ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    rw [FirTalos.instruction.eq_def] at one
    obtain ⟨b, body, one⟩ := ok_bind one
    cases one
    exact .inBlock (ih body) (ih' rest)
  | inLoop _ _ ih ih' =>
    intro _ _ ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    rw [FirTalos.instruction.eq_def] at one
    obtain ⟨b, body, one⟩ := ok_bind one
    cases one
    exact .inLoop (ih body) (ih' rest)
  | branch _ _ _ ih ih' ih'' =>
    intro _ _ ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    rw [FirTalos.instruction.eq_def] at one
    obtain ⟨a, first, one⟩ := ok_bind one
    obtain ⟨b, second, one⟩ := ok_bind one
    cases one
    exact .branch (ih first) (ih' second) (ih'' rest)
  | row count loads _ _ _ ih ih' ih'' =>
    intro _ _ ok
    obtain ⟨i, c, one, rest, rfl⟩ := cons_ok ok
    obtain ⟨l, at_, rfl⟩ := call_ok one
    obtain ⟨row, found, key⟩ := runtime_row at_
    obtain ⟨j, c, one, tail, rfl⟩ := cons_ok rest
    rw [FirTalos.instruction.eq_def] at one
    obtain ⟨a, first, one⟩ := ok_bind one
    obtain ⟨b, second, one⟩ := ok_bind one
    cases one
    obtain ⟨loads', body', rfl, loads', last⟩ := loads_adapted loads first
    exact .row found key count loads' (ih last) (ih' second) (ih'' tail)

private theorem mapM_mem {α β ε : Type} {g : α → Except ε β} : ∀ {xs : List α} {ys : List β},
    xs.mapM g = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, g x = .ok y
  | [], ys, ok, y, mem => by cases ok; cases mem
  | x :: xs, ys, ok, y, mem => by
    rw [List.mapM_cons] at ok
    obtain ⟨y', one, ok⟩ := ok_bind ok
    obtain ⟨ys', rest, ok⟩ := ok_bind ok
    cases ok
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨x, by simp, one⟩
    · obtain ⟨x', mem, ok⟩ := mapM_mem rest y mem
      exact ⟨x', by simp [mem], ok⟩

theorem adapted_imports {spell : Name → String} {out : AdaptedModule} (ok : adapt m spell = .ok out) :
    out.wasmModule.imports = m.imports.toList.map importDecl := by
  unfold adapt at ok
  dsimp only at ok
  split at ok
  · obtain ⟨functions, mapped, ok⟩ := ok_bind ok
    split at ok
    · cases ok; rfl
    · cases ok
  · cases ok

/-- **The Wasm functions of a hosted module keep the rows that lowering emits.** -/
theorem wasmPacks_of_adapt {spell : Name → String} {out : AdaptedModule} (packs : ∀ f ∈ m.functions, Packs program f.body)
    (ok : adapt m spell = .ok out) : ∀ g ∈ out.wasmModule.funcs, WasmPacks program m.imports g.body := by
  unfold adapt at ok
  dsimp only at ok
  split at ok
  · obtain ⟨functions, mapped, ok⟩ := ok_bind ok
    split at ok
    · cases ok
      intro g mem
      obtain ⟨f, inside, made⟩ := mapM_mem mapped g mem
      unfold FirTalos.function at made
      obtain ⟨body, adapted, made⟩ := ok_bind made
      cases made
      refine (packs_adapted (packs f (Array.mem_toList_iff.mp inside)) adapted).append ?_
      show WasmPacks program m.imports (functionTerminal m f)
      unfold functionTerminal
      dsimp only
      repeat' split
      all_goals first | exact .nil | exact .quiet nofun nofun nofun nofun .nil
    · cases ok
  · cases ok

end FirTalos.ClosureShapes
