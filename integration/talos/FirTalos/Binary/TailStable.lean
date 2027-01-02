module

public import FirTalos.Binary.HelperStays
public import FirTalos.Binary.LinkerTable
public import FirTalos.Binary.BinaryNamesProgram
import all Fir.Wasm.Emit.TailCall

/-!
# Stability of the second self-tail pass

A second pass can see a new tail call if the first makes an implicit
return explicit. Lowered bodies end in an explicit terminator or a
structured conditional. Replacing a tail call ends the list with a branch.
Neither change can expose a call just before the optional extra return.
-/

@[expose] public section

set_option autoImplicit false
open Fir.Wasm.Emit.TailCall (zeroValue)
private theorem restart_zero (k : Fir.Wasm.AbiKind) (i : Fir.Wasm.Instruction)
    (h : i ∈ zeroValue k) :
    (∃ t v, i = .i32Const t v) ∨ (∃ t v, i = .i64Const t v) ∨
      i = .f64Const 0 ∨ i = .f32ReinterpretI32 .float32 := by
  cases k <;> simp [zeroValue] at h <;> rcases h with (rfl | rfl) <;> simp

namespace FirTalos.Linker

open Lean (Name FVarId)
open Lean.Compiler Fir.LeanIR Fir.Wasm.Emit
open Fir.Wasm.Emit.TailCall (localInitializations parameterAssignments)
open Fir.Wasm.Emit.TailCall (sameFVar)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  rewriteInstructions rewriteInstruction functionBodyFallsThrough freshLoopLabel)
open Fir.Wasm.Emit.TailCall (restartInstructions)

/-- The second tail call pass has no direct self call left to rewrite. -/
def TailStable (f : Fn) : Prop := containsDirectSelfTailCall f f.body = false

namespace Stability

variable {f : Fn} {i : Ins} {p q : List Ins} {l : FVarId}

private def Last : Ins → Prop
  | .ret | .br _ | .unreachable | .ifElse .. => True
  | _ => False

private def Ends (p : List Ins) : Prop := ∃ xs i, p = xs ++ [i] ∧ Last i

private theorem Ends.append (h : Ends p) (pre : List Ins) : Ends (pre ++ p) := by
  obtain ⟨xs, i, rfl, hi⟩ := h
  exact ⟨pre ++ xs, i, by rw [List.append_assoc], hi⟩

private theorem Ends.cons (h : Ends p) (i : Ins) : Ends (i :: p) := h.append [i]

private theorem Ends.cases (h : Ends (i :: p)) : (p = [] ∧ Last i) ∨ Ends p := by
  obtain ⟨xs, j, eq, hj⟩ := h
  cases xs with
  | nil => cases eq; exact .inl ⟨rfl, hj⟩
  | cons k xs => exact .inr ⟨xs, j, (List.cons.inj eq).2, hj⟩

private def Quiet (f : Fn) (p : List Ins) : Prop :=
  containsDirectSelfTailCall f p = false

private theorem quiet_cons (a : instructionContainsDirectSelfTailCall f i = false)
    (b : Quiet f p)
    (two : ∀ n, i = .call (.declaration n) → p = [.ret] → (n == f.name) = false)
    (four : ∀ n x y, i = .call (.declaration n) →
      p = [.localSet x, .localGet y, .ret] →
      (n == f.name && sameFVar x y && f.results.size == 1) = false) :
    Quiet f (i :: p) := by
  unfold Quiet containsDirectSelfTailCall
  split
  · next eq => cases eq; exact two _ rfl rfl
  · next eq => cases eq; exact four _ _ _ rfl rfl
  · next eq => cases eq; rw [a, b]; rfl
  · rfl

private def PlainInit (i : Ins) : Prop :=
  (∀ n, i ≠ .call (.declaration n)) ∧
  (∀ f, instructionContainsDirectSelfTailCall f i = false) ∧ emittedOne i = true

private theorem init_quiet (h : ∀ i ∈ p, PlainInit i) (f : Fn) :
    Quiet f p ∧ emitted p = true := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons i p ih =>
    obtain ⟨nc, ok, allowed⟩ := h i (by simp)
    obtain ⟨rest, code⟩ := ih fun j mem => h j (List.mem_cons_of_mem _ mem)
    exact ⟨quiet_cons (ok _) rest (fun n e => (nc n e).elim) (fun n _ _ e => (nc n e).elim),
      by rw [emitted, allowed, code]; rfl⟩

private theorem restart_quiet (f : Fn) (l : FVarId) :
    Quiet f (restartInstructions f l) ∧ emitted (restartInstructions f l) = true := by
  apply init_quiet
  intro i mem
  simp only [restartInstructions, parameterAssignments, localInitializations, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_singleton] at mem
  rcases mem with ((⟨x, _, rfl⟩ | ⟨⟨x, k⟩, _, mem⟩) | rfl)
  · exact ⟨by simp, fun _ => rfl, rfl⟩
  · split at mem
    · simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with hz | rfl
      · rcases restart_zero _ _ hz with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl) <;>
          exact ⟨by simp, fun _ => rfl, rfl⟩
      · exact ⟨by simp, fun _ => rfl, rfl⟩
    · contradiction
  · exact ⟨by simp, fun _ => rfl, rfl⟩

private def Short : Ins → Prop
  | .ret | .localSet _ | .localGet _ => True
  | _ => False

private structure Good (f : Fn) (p q : List Ins) : Prop where
  quiet : Quiet f q
  ends : Ends p → Ends q
  reflect : (∀ i ∈ q, Short i) → q = p
  code : emitted p = true → emitted q = true

private structure GoodOne (f : Fn) (i j : Ins) : Prop where
  quiet : instructionContainsDirectSelfTailCall f j = false
  last : Last i → Last j
  reflect : Short j → j = i
  call : ∀ n, j = .call (.declaration n) → i = .call (.declaration n)
  code : emittedOne i = true → emittedOne j = true

private theorem restart_good (p : List Ins) (f : Fn) (l : FVarId) :
    Good f p (restartInstructions f l) := by
  obtain ⟨safe, code⟩ := restart_quiet f l
  refine ⟨safe, fun _ => ⟨_, .br l, rfl, trivial⟩, ?_, fun _ => code⟩
  intro h
  exact False.elim (h (.br l) (by simp [restartInstructions]))

private theorem good_cons {j : Ins} (a : GoodOne f i j) (b : Good f p q)
    (two : ∀ n, i = .call (.declaration n) → p ≠ [.ret])
    (four : ∀ n x y, i = .call (.declaration n) → p ≠ [.localSet x, .localGet y, .ret])
    (nil : p = [] → q = []) :
    Good f (i :: p) (j :: q) := by
  refine ⟨quiet_cons a.quiet b.quiet ?_ ?_, ?_, ?_, ?_⟩
  · rintro n h rfl
    have eq := b.reflect (by simp [Short])
    exact (two n (a.call n h) eq.symm).elim
  · rintro n x y h rfl
    have eq := b.reflect (by simp [Short])
    exact (four n x y (a.call n h) eq.symm).elim
  · intro ends
    rcases ends.cases with ⟨empty, last⟩ | rest
    · rw [nil empty]; exact ⟨[], j, rfl, a.last last⟩
    · exact (b.ends rest).cons j
  · intro all
    rw [a.reflect (all j (by simp)), b.reflect (fun k h => all k (List.mem_cons_of_mem _ h))]
  · simp only [emitted, Bool.and_eq_true]
    exact fun h => ⟨a.code h.1, b.code h.2⟩

mutual
private theorem rewritten (f : Fn) (l : FVarId) (p : List Ins) :
    Good f p (rewriteInstructions f l (restartInstructions f l) p).1 := by
  rw [rewriteInstructions.eq_def]
  split
  · split
    · exact restart_good _ _ _
    · next h =>
      exact ⟨by unfold Quiet; rw [containsDirectSelfTailCall]; simpa using h, id, fun _ => rfl, id⟩
  · split
    · exact restart_good _ _ _
    · next h =>
      exact ⟨by unfold Quiet; rw [containsDirectSelfTailCall]; simpa using h, id, fun _ => rfl, id⟩
  · next i p a b =>
    exact good_cons (rewrittenOne f l i) (rewritten f l p)
      (fun n h e => by cases h; cases e; exact a _ rfl rfl)
      (fun n x y h e => by cases h; cases e; exact b _ _ _ rfl rfl)
      (fun h => by cases h; rw [rewriteInstructions.eq_def])
  · exact ⟨rfl, id, fun _ => rfl, id⟩
termination_by sizeOf p
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  omega

private theorem rewrittenOne (f : Fn) (l : FVarId) (i : Ins) :
    GoodOne f i (rewriteInstruction f l (restartInstructions f l) i).1 := by
  rw [rewriteInstruction.eq_def]
  split
  · next x p =>
    exact ⟨by simp only [instructionContainsDirectSelfTailCall]; exact (rewritten f l p).quiet,
      id, fun h => False.elim h, by simp, (rewritten f l p).code⟩
  · next x p =>
    exact ⟨by simp only [instructionContainsDirectSelfTailCall]; exact (rewritten f l p).quiet,
      id, fun h => False.elim h, by simp, (rewritten f l p).code⟩
  · next a b =>
    refine ⟨?_, id, fun h => False.elim h, by simp, ?_⟩
    simp only [instructionContainsDirectSelfTailCall, Bool.or_eq_false_iff]
    exact ⟨(rewritten f l a).quiet, (rewritten f l b).quiet⟩
    simp only [emittedOne, Bool.and_eq_true]
    exact fun h => ⟨(rewritten f l a).code h.1, (rewritten f l b).code h.2⟩
  · next j h1 h2 h3 =>
    refine ⟨?_, id, fun _ => rfl, fun _ => id, id⟩
    rw [instructionContainsDirectSelfTailCall.eq_def]
    split <;> simp_all
termination_by sizeOf i
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  omega
end

private theorem parts (h : Quiet f (i :: p)) :
    instructionContainsDirectSelfTailCall f i = false ∧ Quiet f p := by
  unfold Quiet containsDirectSelfTailCall at h
  split at h
  · next e => cases e; exact ⟨rfl, rfl⟩
  · next e => cases e; exact ⟨rfl, rfl⟩
  · next e => cases e; exact Bool.or_eq_false_iff.mp h
  · contradiction

private theorem quiet_ret (h : Quiet f p) (ends : Ends p) : Quiet f (p ++ [.ret]) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨a, b⟩ := parts h
    rw [List.cons_append]
    apply quiet_cons a
    · rcases ends.cases with ⟨rfl, _⟩ | tail
      · rfl
      · exact ih b tail
    · rintro n rfl eq
      have empty : p = [] := List.append_cancel_right eq
      subst p
      rcases ends.cases with ⟨_, bad⟩ | ⟨xs, j, impossible, _⟩
      · contradiction
      · simp at impossible
    · rintro n x y rfl eq
      have pair : p = [.localSet x, .localGet y] := List.append_cancel_right eq
      subst p
      rcases ends.cases with ⟨bad, _⟩ | rest
      · contradiction
      rcases rest.cases with ⟨bad, _⟩ | rest
      · contradiction
      rcases rest.cases with ⟨_, bad⟩ | ⟨xs, j, impossible, _⟩
      · contradiction
      · simp at impossible

private theorem tail_stable (f : Fn) (ends : Ends f.body) :
    TailStable (TailCall.rewriteFunction f).1 := by
  unfold TailCall.rewriteFunction
  split
  · next h => simpa [TailStable] using h
  · let l := freshLoopLabel f
    let body := (rewriteInstructions f l (restartInstructions f l) f.body).1
    have ok : Quiet f body ∧ Ends body := ⟨(rewritten f l _).quiet, (rewritten f l _).ends ends⟩
    let newBody := if functionBodyFallsThrough f then body ++ [.ret] else body
    have inner : Quiet f newBody := by
      unfold newBody
      split
      · exact quiet_ret ok.1 ok.2
      · exact ok.1
    have loop : Quiet f [.loop l newBody] :=
      quiet_cons (by rw [instructionContainsDirectSelfTailCall]; exact inner)
        rfl (by simp) (by simp)
    change containsDirectSelfTailCall { f with body := [.loop l newBody] } [.loop l newBody] = false
    rw [FirTalos.Binary.HelperStays.tail_congr (f := f) (g := { f with body := [.loop l newBody] }) rfl rfl]
    exact loop

open FirTalos.Renaming Fir.Wasm Fir.Compiler.Contract Fir.Compiler.Coverage
open FirTalos.Correctness

private theorem jump_ends {ctx : Fir.Wasm.Context} {x : FVarId} {args : Array (LCNF.Arg .impure)}
    (ok : compileJump ctx x args = .ok p) : Ends p := by
  unfold compileJump at ok
  split at ok
  case h_2 => cases ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  cases ok
  exact ⟨_, .br _, rfl, trivial⟩

private theorem chain_ends {compile : LCNF.Code .impure → CompileM (List Ins)}
    {mode : CaseDiscriminatorMode} {x : FVarId} {alts : List (LCNF.Alt .impure)}
    (last : Ends p) (ok : compileCaseChainWithM compile mode x alts p = some (.ok q)) :
    Ends q := by
  induction alts generalizing q with
  | nil => rw [compileCaseChainWithM.eq_def] at ok; cases ok; exact last
  | cons a alts ih =>
    rw [compileCaseChainWithM.eq_def] at ok
    cases a with
    | alt _ _ _ h => contradiction
    | default c => exact ih ok
    | ctorAlt i c =>
      dsimp only at ok
      split at ok
      · obtain ⟨a, _, ok⟩ := core_bind ok
        obtain ⟨b, _, ok⟩ := core_bind ok
        cases ok
        apply Ends.append
        exact ⟨[_], .ifElse a b, rfl, trivial⟩
      · cases ok

private theorem core_ends (code : LCNF.Code .impure) {ctx : Fir.Wasm.Context} {out : List Ins}
    (ok : compileCodeCore ctx code = some (.ok out)) : Ends out := by
  rw [compileCodeCore.eq_def] at ok
  cases code with
  | «fun» _ _ h => contradiction
  | «let» d k | setTag _ _ k | del _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, tail, ok⟩ := core_bind ok
    cases ok
    exact (core_ends k tail).append _
  | jp d k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, tail, ok⟩ := core_bind ok
    cases ok
    have := fun_sizeOf d k
    exact (core_ends d.value tail).cons _
  | jmp _ _ => exact jump_ends (lifted ok)
  | cases cs =>
    obtain ⟨fb, h, ok⟩ := core_bind ok
    refine chain_ends ?_ ok
    unfold compileCaseFallbackWithM at h
    split at h
    · next d found =>
      have : sizeOf d < sizeOf (LCNF.Code.cases cs) :=
        Nat.lt_trans (by simp_wf) (alt_sizeOf (List.mem_of_find?_eq_some found))
      exact core_ends d h
    · contradiction
    · cases h; exact ⟨[], .unreachable, rfl, trivial⟩
    · cases h; exact ⟨[], .unreachable, rfl, trivial⟩
  | «return» _ =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    cases ok
    exact ⟨[_], .ret, rfl, trivial⟩
  | unreach => cases ok; exact ⟨[], .unreachable, rfl, trivial⟩
  | oset _ _ _ k | uset _ _ _ k | sset _ _ _ _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, tail, ok⟩ := core_bind ok
    cases ok
    exact (core_ends k tail).append _
  | inc _ _ _ _ k | dec _ _ _ _ _ k =>
    obtain ⟨_, tail, ok⟩ := core_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact core_ends k tail
    · obtain ⟨_, _, ok⟩ := core_bind ok
      cases ok
      exact (core_ends k tail).append _
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first | assumption | decreasing_tactic

private theorem lowered_ends {prog : ImpureProgram} {cached : Array Name}
    {d : LCNF.Decl .impure}
    (ok : lowerDeclWithClosureCandidates prog cached none d = .ok (some f)) :
    Ends f.body := by
  unfold lowerDeclWithClosureCandidates at ok
  split at ok
  · cases ok
  · next c eq =>
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    dsimp only at ok
    obtain ⟨_, code, ok⟩ := ok_bind ok
    have ends := core_ends c (finishCompileResult_eq_ok_iff.mp code)
    split at ok
    · cases ok; exact ends
    · split at ok
      · cases ok; exact ends
      · cases ok

private theorem lowered_member {prog : ImpureProgram} {m : Mod}
    (ok : lowerWithTailCalls prog = .ok m) (mem : f ∈ m.functions) :
    ∃ g, f = (TailCall.rewriteFunction g).1 ∧
      ((∃ d, lowerDeclWithClosureCandidates prog (cachedDeclarationNames prog) none d = .ok (some g)) ∨
        ∃ n, g = applyFunction prog prog.decls n) := by
  obtain ⟨raw, lower, valid⟩ := (lowerWithTailCalls_success_iff prog).mp ⟨m, ok⟩
  have out := Except.ok.inj (ok.symm.trans (lowerWithTailCalls_eq_of_valid lower valid))
  have rows : m.functions = raw.functions.map fun g => (TailCall.rewriteFunction g).1 := by rw [out]
  rw [rows] at mem
  obtain ⟨g, atG, rfl⟩ := Array.mem_map.mp mem
  obtain ⟨_, _, declared, functions, _⟩ := lower_tables lower
  rw [functions] at atG
  rcases Array.mem_append.mp atG with atG | atG
  · obtain ⟨d, _, made⟩ := (collected_array declared).1 _ atG
    exact ⟨g, rfl, .inl ⟨d, made⟩⟩
  · obtain ⟨n, rfl⟩ := mem_applyFunctions atG
    exact ⟨_, rfl, .inr ⟨n + 1, rfl⟩⟩

/-- The first pass already removes all direct self tails, including
those under loops, blocks and both arms of any conditional. -/
theorem lowered_stable {prog : ImpureProgram} {m : Mod}
    (ok : lowerWithTailCalls prog = .ok m) (mem : f ∈ m.functions) : TailStable f := by
  obtain ⟨_, rfl, ⟨_, made⟩ | ⟨n, rfl⟩⟩ := lowered_member ok mem
  · exact tail_stable _ (lowered_ends made)
  · exact tail_stable _ ⟨compileClosureCandidateChain (applyCandidates prog prog.decls n) ++
      [.localGet applyResultId], .ret, by simp [applyFunction], trivial⟩

private theorem renCode_eq_ret {ρ : Name → Name} {p : List Ins}
    (h : renCode ρ p = [.ret]) : p = [.ret] := by
  cases p with
  | nil => rw [renCode_nil] at h; cases h
  | cons i rest =>
    rw [renCode_cons] at h
    injection h with hi hr
    have hRest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => rw [renCode_cons] at hr; cases hr
    subst hRest
    cases i <;> simp [renInstr] at hi
    rfl

private theorem renCode_eq_set_get_ret {ρ : Name → Name} {p : List Ins} {x y : FVarId}
    (h : renCode ρ p = [.localSet x, .localGet y, .ret]) :
    ∃ x₀ y₀, p = [.localSet x₀, .localGet y₀, .ret] ∧
      Fir.Wasm.Symbol.binaryLocalName x₀ = x ∧ Fir.Wasm.Symbol.binaryLocalName y₀ = y := by
  cases p with
  | nil => rw [renCode_nil] at h; cases h
  | cons i1 r1 =>
    rw [renCode_cons] at h
    injection h with hi1 hr1
    cases r1 with
    | nil => rw [renCode_nil] at hr1; cases hr1
    | cons i2 r2 =>
      rw [renCode_cons] at hr1
      injection hr1 with hi2 hr2
      have hR2 := renCode_eq_ret hr2
      subst hR2
      cases i1 <;> simp [renInstr] at hi1
      cases i2 <;> simp [renInstr] at hi2
      exact ⟨_, _, rfl, hi1, hi2⟩

private theorem ren_call {ρ : Name → Name} {n : Name}
    (h : renInstr ρ i = .call (.declaration n)) :
    ∃ k, i = .call (.declaration k) ∧ ρ k = n := by
  cases i with
  | call t => cases t <;> simp [renInstr, renTarget] at h ⊢; exact h
  | _ => cases h

private def Reflects (ρ : Name → Name) (f : Fn) (p : List Ins) : Prop :=
  ∀ n, .declaration n ∈ callees p → ρ n = ρ f.name → n = f.name

private theorem Reflects.eq {ρ : Name → Name} {n : Name}
    (h : Reflects ρ f [.call (.declaration n)]) :
    (ρ n == (renFun ρ f).name) = (n == f.name) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨h n (by simp [callees]), congrArg ρ⟩

mutual
private theorem ren_quiet (ρ : Name → Name) (p : List Ins)
    (names : Reflects ρ f p) (h : Quiet f p) : Quiet (renFun ρ f) (renCode ρ p) := by
  cases p with
  | nil => rw [renCode_nil]; rfl
  | cons i p =>
    have one : Reflects ρ f [i] := fun n atI => names n
      (by rw [callees_cons]; exact List.mem_append_left _ atI)
    have rest : Reflects ρ f p := fun n atP => names n
      (by rw [callees_cons]; exact List.mem_append_right _ atP)
    obtain ⟨a, b⟩ := parts h
    rw [renCode_cons]
    refine quiet_cons (ren_quiet_one ρ i one a) (ren_quiet ρ p rest b) ?_ ?_
    · intro n call eq
      obtain ⟨k, rfl, rfl⟩ := ren_call call
      have hp := renCode_eq_ret eq
      subst hp
      rw [one.eq]
      unfold Quiet at h
      rw [containsDirectSelfTailCall] at h
      exact h
    · intro n x y call eq
      obtain ⟨k, rfl, rfl⟩ := ren_call call
      obtain ⟨x₀, y₀, hp, rfl, rfl⟩ := renCode_eq_set_get_ret eq
      subst hp
      rw [one.eq]
      have hSame : (k == f.name &&
          ((Fir.Wasm.Symbol.binaryLocalName x₀).name == (Fir.Wasm.Symbol.binaryLocalName y₀).name) &&
          (renFun ρ f).results.size == 1) =
          (k == f.name && (x₀.name == y₀.name) && f.results.size == 1) := by
        rw [binaryLocalName_name_beq x₀ y₀]; rfl
      unfold Quiet at h
      rw [containsDirectSelfTailCall] at h
      exact hSame.trans h

private theorem ren_quiet_one (ρ : Name → Name) (i : Ins)
    (names : Reflects ρ f [i]) (h : instructionContainsDirectSelfTailCall f i = false) :
    instructionContainsDirectSelfTailCall (renFun ρ f) (renInstr ρ i) = false := by
  cases i with
  | block _ b | loop _ b =>
    simp only [renInstr, instructionContainsDirectSelfTailCall] at h ⊢
    exact ren_quiet ρ b (by simpa [Reflects, callees] using names) h
  | ifElse a b =>
    simp only [renInstr, instructionContainsDirectSelfTailCall, Bool.or_eq_false_iff] at h ⊢
    simp only [Reflects, callees, List.append_nil] at names
    exact ⟨ren_quiet ρ a (fun n mem => names n (List.mem_append_left _ mem)) h.1,
      ren_quiet ρ b (fun n mem => names n (List.mem_append_right _ mem)) h.2⟩
  | _ => rfl
end

private theorem reflects_reference {m : Mod} (valid : validateModule m = .ok ())
    (bare : m.imports = #[]) (mem : f ∈ m.functions) :
    Reflects (BinaryNames.reference m) f f.body := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule m f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := validateFunction_facts ok
  intro n called eq
  obtain ⟨_, sig⟩ := checked_calls checked _ called
  obtain ⟨_, idx⟩ := resolved_of_signature ((checkIndex_signature m (.declaration n)).symm.trans sig)
  obtain ⟨i, lt, name, _⟩ := defined_target idx (by simp [bare])
  have src : f.name ∈ defined m := List.mem_map.mpr ⟨f, by simpa using mem, rfl⟩
  have dst : n ∈ defined m := List.mem_map.mpr
    ⟨m.functions[i], by simp, (CallTarget.declaration.inj name).symm⟩
  rw [reference_defined src, reference_defined dst] at eq
  exact binaryName_injective eq

/-- Names of both the caller and the callee refer to definitions. Hence
preparing the module for linking cannot turn a different call into a
direct self call, even if an external name would collide. -/
theorem prepared_stable {prog : ImpureProgram} {m : Mod}
    (ok : lowerWithTailCalls prog = .ok m) (bare : m.imports = #[])
    (mem : f ∈ (BinaryNames.prepare m).functions) : TailStable f := by
  rw [prepare_eq, renMod_eq] at mem
  obtain ⟨g, atG, rfl⟩ := Array.mem_map.mp mem
  exact ren_quiet _ _ (reflects_reference (validateModule_of_lowerWithTailCalls_success ok)
    bare atG) (lowered_stable ok atG)

private theorem rewritten_emitted (f : Fn) (code : emitted f.body = true) :
    emitted (TailCall.rewriteFunction f).1.body = true := by
  unfold TailCall.rewriteFunction
  split
  · exact code
  · have body := (rewritten f (freshLoopLabel f) f.body).code code
    dsimp only
    rw [emitted, emittedOne]
    split
    · rw [emitted_append, body]; rfl
    · rw [body]; rfl

mutual
private theorem rename_emitted (ρ : Name → Name) (p : List Ins) :
    emitted (renCode ρ p) = emitted p := by
  cases p with
  | nil => rw [renCode_nil]
  | cons i p =>
    rw [renCode_cons, emitted, emitted, rename_emitted_one, rename_emitted]
termination_by sizeOf p
private theorem rename_emitted_one (ρ : Name → Name) (i : Ins) :
    emittedOne (renInstr ρ i) = emittedOne i := by
  cases i with
  | block _ p | loop _ p => exact rename_emitted ρ p
  | ifElse a b =>
    simp only [renInstr, emittedOne, rename_emitted ρ a, rename_emitted ρ b]
  | _ => rfl
termination_by sizeOf i
end

/-- Lowering produces instructions supported by the linking simulation.
Tail elimination and binary name preparation preserve that vocabulary. -/
theorem prepared_emitted {prog : ImpureProgram} {m : Mod}
    (ok : lowerWithTailCalls prog = .ok m)
    (mem : f ∈ (BinaryNames.prepare m).functions) : emitted f.body = true := by
  rw [prepare_eq, renMod_eq] at mem
  obtain ⟨g, atG, rfl⟩ := Array.mem_map.mp mem
  dsimp only [renFun]
  rw [rename_emitted]
  obtain ⟨_, rfl, ⟨_, made⟩ | ⟨n, rfl⟩⟩ := lowered_member ok atG
  · rcases function_row made with ⟨_, _, no⟩ | ⟨_, _, _, eq, _, clean, _⟩
    · cases no
    · cases eq
      exact rewritten_emitted _ clean.emitted
  · exact rewritten_emitted _ (applyFunction_clean (cached := #[]) n).emitted

end Stability
end FirTalos.Linker
