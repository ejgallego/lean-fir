module

public import FirTalos.Binary.EmittedCode
public import FirTalos.Binary.BinaryNamesValid
public import Fir.Compiler.Coverage
public import Fir.Wasm.LoweredCalls
import Fir.LeanIR.CoreBodies

/-!
# The names in lowered code

Every operation that lowering emits names a declaration of the program. A cache
write names a constant with a slot and has the kind of its result (`core_clean`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Renaming

open Lean (Name FVarId)
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness

variable {ρ : Name → Name}

/-! ### The operations that lowering emits -/

/-- An emitted operation names a declaration of the program. A cache write
names a constant with a slot and has the kind of its result. -/
def Emitted (p : ImpureProgram) (cached : Array Name) (op : RuntimeOp) : Prop :=
  (∀ f, op.closureTarget? = some f → ∃ d ∈ p.decls, d.name = f) ∧
  ∀ n k, op = .cacheSet n k → n ∈ cached ∧ ∃ d, p.findDecl? n = some d ∧ effectiveDeclarationResultKind? d = some k

/-- The same induction establishes the operation names and the instruction
vocabulary consumed by the linking simulation. -/
structure Clean (p : ImpureProgram) (cached : Array Name) (c : Code) : Prop where
  names : ∀ op ∈ operations c, Emitted p cached op
  emitted : Linker.emitted c = true

def leaf (i : Instr) : Bool := flat i && Linker.emittedOne i

variable {p : ImpureProgram} {cached : Array Name}

theorem operations_nil : operations [] = [] := by simp [operations, callees]

theorem operations_append (a b : Code) : operations (a ++ b) = operations a ++ operations b := by
  induction a with
  | nil => rw [operations_nil]; rfl
  | cons i a ih => rw [List.cons_append, operations_cons, ih, operations_cons i a, List.append_assoc]

theorem Clean.append {a b : Code} (ha : Clean p cached a) (hb : Clean p cached b) : Clean p cached (a ++ b) := by
  refine ⟨?_, by rw [Linker.emitted_append, ha.emitted, hb.emitted]; rfl⟩
  intro op h; rw [operations_append] at h
  exact (List.mem_append.mp h).elim (ha.names op) (hb.names op)

theorem Clean.cons {i : Instr} {c : Code} (hi : Clean p cached [i]) (hc : Clean p cached c) : Clean p cached (i :: c) :=
  hi.append hc

theorem Clean.nil : Clean p cached [] := by
  refine ⟨?_, by rw [Linker.emitted]⟩
  intro op h; rw [operations_nil] at h; cases h

theorem Clean.flat {i : Instr} (h : leaf i = true) : Clean p cached [i] := by
  obtain ⟨plain, allowed⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, by simp [Linker.emitted, allowed]⟩
  intro op h'; unfold operations at h'; rw [callees_flat plain, callees] at h'; cases h'

theorem Clean.declaration (n : Name) : Clean p cached [.call (.declaration n)] := by
  refine ⟨?_, by simp [Linker.emitted, Linker.emittedOne]⟩
  intro op h; simp [operations, callees] at h

theorem Clean.op {op : RuntimeOp} (h : Emitted p cached op) : Clean p cached [.call (.runtime op)] := by
  refine ⟨?_, by simp [Linker.emitted, Linker.emittedOne]⟩
  intro op' h'; simp [operations, callees] at h'; rw [h']; exact h

theorem Clean.free {op : RuntimeOp} (h : nameless op = true) : Clean p cached [.call (.runtime op)] := by
  refine .op ⟨?_, ?_⟩
  · intro f eq; cases op <;> contradiction
  · intro n k eq; cases eq; cases h

theorem Clean.block {l : FVarId} {b : Code} (h : Clean p cached b) : Clean p cached [.block l b] := by
  refine ⟨?_, by simp [Linker.emitted, Linker.emittedOne, h.emitted]⟩
  intro op h'; exact h.names op (by simpa [operations, callees] using h')

theorem Clean.ifElse {a b : Code} (ha : Clean p cached a) (hb : Clean p cached b) : Clean p cached [.ifElse a b] := by
  refine ⟨?_, by simp [Linker.emitted, Linker.emittedOne, ha.emitted, hb.emitted]⟩
  intro op h
  have : op ∈ operations a ++ operations b := by simpa [operations, callees, List.filterMap_append] using h
  exact (List.mem_append.mp this).elim (ha.names op) (hb.names op)

/-- Code of plain instructions. -/
theorem Clean.plain {c : Code} (h : ∀ i ∈ c, leaf i = true) : Clean p cached c := by
  induction c with
  | nil => exact .nil
  | cons i c ih => exact .cons (.flat (h i (by simp))) (ih fun j hj => h j (by simp [hj]))

theorem getLocal_flat {ctx : Fir.Wasm.Context} {x : FVarId} {r : Instr × AbiKind} (ok : getLocal ctx x = .ok r) : leaf r.1 = true := by
  unfold getLocal at ok; split at ok <;> cases ok; rfl

/-! Values, arguments and jumps -/

/-- A fold in `Except` keeps an invariant. -/
theorem fold_keeps {α β ε : Type} {f : β → α → Except ε β} {P : β → Prop} (step : ∀ s a s', P s → f s a = .ok s' → P s')
    {l : List α} {s s' : β} (h : P s) (ok : l.foldlM f s = .ok s') : P s' := by
  induction l generalizing s with
  | nil => cases ok; exact h
  | cons a l ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨t, one, ok⟩ := ok_bind ok
    exact ih (step _ _ _ h one) ok

theorem compileArg_clean {ctx : Fir.Wasm.Context} {a : LCNF.Arg .impure} {r : Code × AbiKind} (ok : compileArg ctx a = .ok r) :
    Clean p cached r.1 := by
  unfold compileArg at ok
  split at ok
  · cases ok; exact .flat rfl
  · split at ok <;> cases ok; exact .flat rfl
  · contradiction

theorem compileArgs_clean {ctx : Fir.Wasm.Context} {as : Array (LCNF.Arg .impure)} {r : Code × Array AbiKind}
    (ok : compileArgs ctx as = .ok r) : Clean p cached r.1 := by
  unfold compileArgs at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (P := fun r => Clean p cached r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨r, one, step⟩ := ok_bind step
  cases step
  exact h.append (compileArg_clean one)

theorem compileDeclarationArgument_clean {ctx : Fir.Wasm.Context} {q : LCNF.Param .impure} {a : LCNF.Arg .impure}
    {r : Code × AbiKind} (ok : compileDeclarationArgument ctx q a = .ok r) : Clean p cached r.1 := by
  unfold compileDeclarationArgument at ok
  obtain ⟨q, first, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  split at ok <;> cases ok
  · exact .flat rfl
  · exact compileArg_clean first

theorem compileDeclarationArguments_clean {ctx : Fir.Wasm.Context} {d : LCNF.Decl .impure} {as : Array (LCNF.Arg .impure)}
    {r : Code × Array AbiKind} (ok : compileDeclarationArguments ctx d as = .ok r) : Clean p cached r.1 := by
  unfold compileDeclarationArguments at ok
  split at ok
  · cases ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (P := fun r => Clean p cached r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨_, _, step⟩ := ok_bind step
  obtain ⟨r, one, step⟩ := ok_bind step
  split at step
  · cases step; exact h.append (compileDeclarationArgument_clean one)
  · cases step

theorem compilePartialArguments_clean {ctx : Fir.Wasm.Context} {d : LCNF.Decl .impure} {as : Array (LCNF.Arg .impure)}
    {r : Code × Array AbiKind} (ok : compilePartialArguments ctx d as = .ok r) : Clean p cached r.1 := by
  unfold compilePartialArguments at ok
  split at ok
  · cases ok
  dsimp only at ok
  obtain ⟨ks, _, ok⟩ := ok_bind ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (P := fun r => Clean p cached r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨r, one, step⟩ := ok_bind step
  cases step
  refine h.append ?_
  unfold compilePartialArgument at one
  obtain ⟨q, first, one⟩ := ok_bind one
  dsimp only at one
  split at one
  · cases one
  · cases one; exact compileDeclarationArgument_clean first

theorem compileJump_clean {ctx : Fir.Wasm.Context} {x : FVarId} {as : Array (LCNF.Arg .impure)} {c : Code}
    (ok : compileJump ctx x as = .ok c) : Clean p cached c := by
  unfold compileJump at ok
  split at ok
  case h_2 => cases ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨args, fold, ok⟩ := ok_bind ok
  cases ok
  refine .append (.append ?_ (.plain ?_)) (.flat rfl)
  · rw [← Array.foldlM_toList] at fold
    refine fold_keeps (P := fun r => Clean p cached r) ?_ .nil fold
    intro s a s' h step
    obtain ⟨k, _, step⟩ := ok_bind step
    split at step
    · obtain ⟨q, one, step⟩ := ok_bind step
      cases one
      split at step
      · cases step; exact h.append (.flat rfl)
      · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (.flat rfl)
        · cases step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (compileArg_clean one)
        · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · cases step; exact h.append (compileArg_clean one)
      · cases step
  · intro i hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; rfl

/-! Application of a closure -/

theorem candidate_clean {x y : FVarId} {k : AbiKind} {ac : Code} {ks : Array AbiKind} {d : LCNF.Decl .impure}
    {ps : Array AbiKind} {fixed : Nat} {r : Code × Code} (known : d ∈ p.decls) (args : Clean p cached ac)
    (ok : compileClosureCandidateAt x y k ac ks d ps fixed = some r) : Clean p cached r.1 ∧ Clean p cached r.2 := by
  have named : ∀ op, op.closureTarget? = some d.name → Emitted p cached op := by
    intro op h
    refine ⟨fun f eq => ⟨d, known, Option.some.inj (h.symm.trans eq)⟩, ?_⟩
    intro n k eq; subst eq; cases h
  have fields : Clean p cached (compileFixedClosureFields y d ps.size fixed ps ++ ac) := by
    refine .append ?_ args
    unfold compileFixedClosureFields
    generalize List.range fixed = l
    induction l with
    | nil => exact .nil
    | cons i l ih =>
      rw [List.flatMap_cons]
      refine .append ?_ ih
      unfold compileFixedClosureField
      split
      · exact .flat rfl
      · exact .cons (.flat rfl) (.op (named _ rfl))
      · exact .nil
  unfold compileClosureCandidateAt at ok
  split at ok
  · cases ok
  dsimp only at ok
  split at ok
  · cases ok
  have matcher : Clean p cached [.localGet y, .call (.runtime (.closureMatches d.name ps.size fixed))] :=
    .cons (.flat rfl) (.op (named _ rfl))
  split at ok
  · split at ok
    · cases ok
    · cases ok
      exact ⟨matcher, fields.append (.cons (.op (named _ rfl)) (.flat rfl))⟩
  · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok
    · cases ok
      exact ⟨matcher, fields.append (.cons (.declaration _) (.flat rfl))⟩

theorem chainFrom_clean {final : Code} {l : List (Code × Code)} (last : Clean p cached final)
    (h : ∀ r ∈ l, Clean p cached r.1 ∧ Clean p cached r.2) :
    Clean p cached (compileClosureCandidateChainFrom final l) := by
  unfold compileClosureCandidateChainFrom
  induction l with
  | nil => exact last
  | cons r l ih =>
    exact (h r (by simp)).1.append (.ifElse (h r (by simp)).2 (ih fun q hq => h q (by simp [hq])))

theorem chain_clean {l : List (Code × Code)} (h : ∀ r ∈ l, Clean p cached r.1 ∧ Clean p cached r.2) :
    Clean p cached (compileClosureCandidateChain l) := by
  rw [compileClosureCandidateChain_eq]; exact chainFrom_clean (.flat rfl) h

theorem Clean.of_append_right {a b : Code} (h : Clean p cached (a ++ b)) : Clean p cached b := by
  refine ⟨fun op mem => h.names op (by rw [operations_append]; exact List.mem_append_right _ mem), ?_⟩
  have := h.emitted
  rw [Linker.emitted_append, Bool.and_eq_true] at this
  exact this.2

theorem Clean.head {i : Instr} {c : Code} (h : Clean p cached (i :: c)) : Clean p cached [i] := by
  refine ⟨fun op mem => h.names op (by
    rw [operations_cons]; exact List.mem_append_left _ mem), ?_⟩
  have := (Linker.emitted_append [i] c).symm.trans h.emitted
  rw [Bool.and_eq_true] at this
  exact this.1

theorem fallback_clean {ctx : Fir.Wasm.Context} {x y : FVarId} {k : AbiKind} {ac : Code} {ks : Array AbiKind}
    (args : Clean p cached ac) : Clean p cached (compileClosureFallback ctx x y k ac ks) := by
  unfold compileClosureFallback
  split
  · refine .append (.append (.flat rfl) ?_) (.cons (.declaration _) (.flat rfl))
    generalize ks.toList = kinds
    clear * - args
    induction ac generalizing kinds with
    | nil => exact .nil
    | cons i ac ih =>
      cases kinds with
      | nil => exact .nil
      | cons kind kinds =>
        refine .cons ?_ (ih (args.of_append_right (a := [i])) kinds)
        dsimp only
        split
        · exact .flat rfl
        · exact args.head
  · exact .flat rfl

theorem applyArguments_clean {expected : Array AbiKind} {r : Code × Array AbiKind}
    (ok : applyArguments expected = some r) : Clean p cached r.1 :=
  .plain fun i mem => by
    rcases applyArguments_mem ok i mem with rfl | ⟨_, rfl⟩ <;> rfl

/-- The code of an apply function names only declarations of the program. -/
theorem applyFunction_clean (n : Nat) : Clean p cached (applyFunction p p.decls n).body := by
  refine .append (chain_clean ?_) (.cons (.flat rfl) (.flat rfl))
  intro r mem
  obtain ⟨d, hd, mem⟩ := List.mem_flatMap.mp mem
  split at mem
  · cases mem
  obtain ⟨_, _, ok⟩ := List.mem_filterMap.mp mem
  have known : d ∈ p.decls := by simpa using hd
  unfold applyCandidateAt at ok
  dsimp only at ok
  obtain ⟨args, passed, ok⟩ := Option.bind_eq_some_iff.mp ok
  have code := applyArguments_clean (p := p) (cached := cached) passed
  have excess : ∀ taken, Clean p cached (applyExcess n taken) := fun taken =>
    .append (.append (.flat rfl) (.plain (by
      intro i mem; obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; rfl)))
      (.cons (.declaration _) (.flat rfl))
  split at ok
  · obtain ⟨row, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨matcher, body⟩ := candidate_clean known code one
    have body : Clean p cached (row.2 ++ [.i32Const .tobject 0, .localSet applyResultId]) :=
      body.append (.cons (.flat rfl) (.flat rfl))
    split at ok
    · cases ok; exact ⟨matcher, body.append (excess _)⟩
    · cases ok; exact ⟨matcher, body⟩
  · obtain ⟨row, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨matcher, body⟩ := candidate_clean known code one
    split at ok
    · cases ok; exact ⟨matcher, body.append (excess _)⟩
    · cases ok; exact ⟨matcher, body⟩

/-- Lowering looks for the target of a closure in the declarations of the program. -/
def Targets (ctx : Fir.Wasm.Context) : Prop := ∀ cs, ctx.closureCandidates? = some cs → ∀ d ∈ cs, d ∈ ctx.program.decls

theorem dispatch_clean {ctx : Fir.Wasm.Context} (T : Targets ctx) {x y : FVarId} {k : AbiKind} {ac : Code} {ks : Array AbiKind}
    (args : Clean ctx.program cached ac) : Clean ctx.program cached (compileClosureDispatch ctx x y k ac ks) := by
  unfold compileClosureDispatch
  dsimp only
  refine .append (chainFrom_clean (fallback_clean args) ?_) (.flat rfl)
  intro r h
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
  have known : d ∈ ctx.program.decls := by
    exact Fir.Wasm.Context.TargetsKnown.mem T (by simpa using hd)
  unfold compileClosureCandidatesForTarget at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
  exact candidate_clean known args h

/-! Values -/

theorem compileLiteral_clean (k : AbiKind) (v : LCNF.LitValue) : Clean p cached (compileLiteral k v) := by
  cases v <;> first | exact .flat rfl | exact .free rfl

theorem compileLetValue_clean {ctx : Fir.Wasm.Context} (T : Targets ctx) {d : LCNF.LetDecl .impure} {c : Code}
    (ok : compileLetValue ctx d = .ok c) : Clean ctx.program ctx.cachedDeclarations c := by
  unfold compileLetValue at ok
  obtain ⟨k, _, ok⟩ := ok_bind ok
  have one : ∀ {x : FVarId} {op : RuntimeOp} {r : Instr × AbiKind}, getLocal ctx x = .ok r → nameless op = true →
      Clean ctx.program ctx.cachedDeclarations [r.1, .call (.runtime op)] :=
    fun h free => .cons (.flat (getLocal_flat h)) (.free free)
  split at ok
  · dsimp only at ok
    split at ok
    · cases ok; exact compileLiteral_clean _ _
    · cases ok
  · cases ok; exact .flat rfl
  · contradiction
  · contradiction
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨as, args, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact .flat (getLocal_flat get)
    · cases ok; exact dispatch_clean T (compileArgs_clean args)
  · dsimp only at ok
    split at ok
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok; exact (compileArgs_clean args).append (.free rfl)
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get rfl
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get rfl
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get rfl
  · split at ok
    case h_2 => cases ok
    next target found =>
    dsimp only at ok
    split at ok
    · split at ok
      case h_2 => cases ok
      next kind result =>
      split at ok
      case h_2 => cases ok
      next slot at_ =>
      cases ok
      refine .cons (.flat rfl) (.cons (.ifElse .nil (.cons (.declaration _) (.cons (.op ⟨?_, ?_⟩) ?_))) (.flat rfl))
      · intro f eq; cases eq
      · intro n k eq; cases eq
        refine ⟨?_, target, found, result⟩
        obtain ⟨lt, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp at_
        rw [← eq_of_beq same]; exact Array.getElem_mem lt
      · exact .plain (by simp [leaf, FirTalos.Renaming.flat, Linker.emittedOne])
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok; exact (compileDeclarationArguments_clean args).append (.declaration _)
  · split at ok
    case h_2 => cases ok
    next target found =>
    dsimp only at ok
    split at ok
    · cases ok
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok
      refine (compilePartialArguments_clean args).append (.op ⟨?_, ?_⟩)
      · intro f eq; cases eq
        exact ⟨target, Array.mem_of_find?_eq_some found, by simpa using Array.find?_some found⟩
      · intro n k eq; cases eq
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get rfl
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨as, args, ok⟩ := ok_bind ok
    cases ok; exact .cons (.flat (getLocal_flat get)) ((compileArgs_clean args).append (.free rfl))
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    split at ok
    · cases ok
    · cases ok; exact one get rfl
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get rfl
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get rfl
    · cases ok

/-! Code -/

theorem core_bind {α β : Type} {x : CompileM α} {f : α → CompileM β} {b : β} (h : (x >>= f) = some (.ok b)) :
    ∃ a, x = some (.ok a) ∧ f a = some (.ok b) := by
  cases x with
  | none => cases h
  | some r => cases r with
    | error => cases h
    | ok a => exact ⟨a, rfl, h⟩

theorem lifted {α : Type} {r : Except CompileError α} {a : α} (h : liftCompileResult r = some (.ok a)) : r = .ok a :=
  Option.some.inj h

theorem alt_sizeOf {cs : LCNF.Cases .impure} {a : LCNF.Alt .impure} (h : a ∈ cs.alts.toList) :
    sizeOf a < sizeOf (LCNF.Code.cases cs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp h)
  rcases cs with ⟨n, t, x, as⟩
  rw [Fir.LeanIR.CoreBodies.cases_alts_mk] at this
  simp_wf; omega

theorem fun_sizeOf (d : LCNF.FunDecl .impure) (k : LCNF.Code .impure) : sizeOf d.value < sizeOf (LCNF.Code.jp d k) := by
  cases d; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; simp_wf; omega

theorem tagTest_clean (mode : CaseDiscriminatorMode) (x : FVarId) (i : LCNF.CtorInfo) : Clean p cached (caseTagTest mode x i) := by
  unfold caseTagTest
  split <;> first
    | exact .cons (.flat rfl) (.cons (.free rfl) (.flat rfl))
    | exact .plain (by simp [leaf, FirTalos.Renaming.flat, Linker.emittedOne])

theorem chainWith_clean {f : LCNF.Code .impure → CompileM Code} {mode : CaseDiscriminatorMode} {x : FVarId}
    {l : List (LCNF.Alt .impure)} {fb out : Code} (one : ∀ i c o, .ctorAlt i c ∈ l → f c = some (.ok o) → Clean p cached o)
    (last : Clean p cached fb) (ok : compileCaseChainWithM f mode x l fb = some (.ok out)) : Clean p cached out := by
  induction l generalizing out with
  | nil => rw [compileCaseChainWithM.eq_def] at ok; cases ok; exact last
  | cons a l ih =>
    have ih := fun {o} => ih (out := o) fun i c o h => one i c o (List.mem_cons_of_mem _ h)
    cases a with
    | alt _ _ _ h => contradiction
    | default c => rw [compileCaseChainWithM.eq_def] at ok; exact ih ok
    | ctorAlt i c =>
      rw [compileCaseChainWithM.eq_def] at ok
      dsimp only at ok
      split at ok
      · obtain ⟨a, ha, ok⟩ := core_bind ok
        obtain ⟨b, hb, ok⟩ := core_bind ok
        cases ok
        refine (tagTest_clean _ _ _).append (.cons ?_ (.ifElse (one i c a (by simp) ha) (ih hb)))
        unfold caseTagEq; split <;> exact .flat rfl
      · cases ok

/-- Every operation in compiled code is an `Emitted` one. -/
theorem core_clean (code : LCNF.Code .impure) {ctx : Fir.Wasm.Context} (T : Targets ctx) {c : Code}
    (ok : compileCodeCore ctx code = some (.ok c)) : Clean ctx.program ctx.cachedDeclarations c := by
  rw [compileCodeCore.eq_def] at ok
  have get : ∀ {x : FVarId} {r : Instr × AbiKind}, liftCompileResult (getLocal ctx x) = some (.ok r) →
      Clean ctx.program ctx.cachedDeclarations [r.1] := fun h => .flat (getLocal_flat (lifted h))
  cases code with
  | «let» d k =>
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    exact ((compileLetValue_clean T (lifted hv)).append (.flat rfl)).append (core_clean k T hr)
  | «fun» _ _ h => contradiction
  | jp d k =>
    obtain ⟨e, he, ok⟩ := core_bind ok
    obtain ⟨b, hb, ok⟩ := core_bind ok
    cases ok
    have := fun_sizeOf d k
    exact .cons (.block (core_clean k (ctx := { ctx with joins := (d.fvarId, d) :: ctx.joins }) T he))
      (core_clean d.value (ctx := { ctx with joins := (d.fvarId, d) :: ctx.joins }) T hb)
  | jmp x as => exact compileJump_clean (lifted ok)
  | cases cs =>
    obtain ⟨fb, hf, ok⟩ := core_bind ok
    refine chainWith_clean (fun i c o mem h => ?_) ?_ ok
    · have : sizeOf c < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf) (alt_sizeOf mem)
      exact core_clean c T h
    · unfold compileCaseFallbackWithM at hf
      split at hf
      · next d found =>
        have : sizeOf d < sizeOf (LCNF.Code.cases cs) :=
          Nat.lt_trans (by simp_wf) (alt_sizeOf (List.mem_of_find?_eq_some found))
        exact core_clean d T hf
      · contradiction
      · cases hf; exact .flat rfl
      · cases hf; exact .flat rfl
  | «return» x =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok; exact .cons (get hr) (.flat rfl)
  | unreach => cases ok; exact .flat rfl
  | oset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.append (.cons (get hr) (compileArg_clean (lifted hv))) (.free rfl)) (core_clean k T hc)
  | uset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.free rfl))) (core_clean k T hc)
  | sset x i j a t k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.free rfl))) (core_clean k T hc)
  | setTag x t k | del x k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.free rfl)) (core_clean k T hc)
  | inc x n b q k | dec x n b q o k =>
    obtain ⟨c', hc, ok⟩ := core_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact core_clean k T hc
    · obtain ⟨r, hr, ok⟩ := core_bind ok
      cases ok
      exact .append (.cons (get hr) (.free rfl)) (core_clean k T hc)
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first | assumption | decreasing_tactic

end FirTalos.Renaming
