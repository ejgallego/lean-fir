import Fir.Compiler.CacheCalls
import FirTalos.HostedCacheEvaluator

/-!
# The common cache guard in compiled lets and routed exports

Both producers emit the same physical pair of globals. Only the evaluator
name and the continuation differ. Invert successful adaptation to recover
both numeric call indices and the exact guard at any label depth.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation

variable {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {ctx : Fir.Wasm.Context} {name evaluator : Name} {slot : Nat} {kind : AbiKind}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {tail : Spec.Code}
  {code : List Fir.Wasm.Instruction} {program : Wasm.Program}

/-- The three instructions common to an export and a local binding. -/
def cacheGuard (name evaluator : Name) (slot : Nat) (kind : AbiKind) :
    List Fir.Wasm.Instruction :=
  [.globalGet (2 * slot) .uint32,
   .ifElse [] [.call (.declaration evaluator), .call (.runtime (.cacheSet name kind)),
     .globalSet (2 * slot + 1) kind, .i32Const .uint32 1, .globalSet (2 * slot) .uint32],
   .globalGet (2 * slot + 1) kind]

def cacheGuardProgram (slot evalId setId : Nat) : Wasm.Program :=
  [.globalGet (2 * slot),
   .iff 0 0 [] [.call evalId, .call setId, .globalSet (2 * slot + 1), .const 1,
      .globalSet (2 * slot)],
   .globalGet (2 * slot + 1)]

theorem cacheGuard_adapted
    (ok : instructions source fn labels (cacheGuard name evaluator slot kind) = .ok program) :
    ∃ evalId setId, callIndex? source (.declaration evaluator) = some evalId ∧
      callIndex? source (.runtime (.cacheSet name kind)) = some setId ∧
      program = cacheGuardProgram slot evalId setId := by
  simp only [cacheGuard, instructions, instruction, bind, Except.bind, pure, Except.pure] at ok
  cases e : callIndex? source (.declaration evaluator) with
  | none => simp [e, throw] at ok
  | some i =>
    cases u : callIndex? source (.runtime (.cacheSet name kind)) with
    | none => simp [e, u, throw] at ok
    | some j =>
      simp only [e, u, Except.ok.injEq] at ok
      exact ⟨i,j,rfl,rfl,ok.symm⟩

theorem cachedExport_adapted {f : Wasm.Function}
    (body : fn.body = Fir.Wasm.Emit.CachedExport.loadBody name slot kind evaluator)
    (adapted : FirTalos.function source fn = .ok f) :
    ∃ evalId setId, callIndex? source (.declaration evaluator) = some evalId ∧
      callIndex? source (.runtime (.cacheSet name kind)) = some setId ∧
      f.body = cacheGuardProgram slot evalId setId ++ .ret :: functionTerminal source fn := by
  have shape : fn.body = cacheGuard name evaluator slot kind ++ [.ret] := body
  unfold FirTalos.function at adapted
  cases eq : instructions source fn [] fn.body with
  | error => simp [eq, bind, Except.bind] at adapted
  | ok code =>
    simp [eq, bind, Except.bind, pure, Except.pure] at adapted
    subst f
    rw [shape] at eq
    obtain ⟨_,last,guard,ret,rfl⟩ := split_program eq
    obtain ⟨i,j,ei,ej,rfl⟩ := cacheGuard_adapted guard
    simp [instructions, instruction, bind, Except.bind, pure, Except.pure] at ret
    subst last
    exact ⟨i,j,ei,ej,rfl⟩

theorem cachedLet_adapted
    (value : d.value = .fap name #[])
    (found : ctx.program.findDecl? name = some decl)
    (nullary : decl.params.isEmpty = true)
    (result : effectiveDeclarationResultKind? decl = some kind)
    (index : ctx.cachedDeclarations.findIdx? (· == name) = some slot)
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program) :
    ∃ evalId setId dest rest last, callIndex? source (.declaration name) = some evalId ∧
      callIndex? source (.runtime (.cacheSet name kind)) = some setId ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest ∧
      compileCode ctx tail = .ok rest ∧ instructions source fn labels rest = .ok last ∧
      program = cacheGuardProgram slot evalId setId ++ .localSet dest :: last := by
  obtain ⟨head,rest,first,cont,rfl⟩ := compileCode_let_inv compiled
  have shape : head = cacheGuard name name slot kind := by
    unfold compileLetValue at first
    rw [value] at first
    cases k : letValueKind d with
    | error => simp [k, bind, Except.bind] at first
    | ok =>
      simp [k, found, nullary, result, index, bind, Except.bind, pure, Except.pure] at first
      exact first.symm
  rw [shape, List.append_assoc] at emitted
  obtain ⟨_,_,guard,later,rfl⟩ := split_program emitted
  obtain ⟨_,last,assign,final,rfl⟩ := split_program later
  obtain ⟨i,j,ei,ej,rfl⟩ := cacheGuard_adapted guard
  cases localSlot : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId with
  | none => simp [instructions, instruction, localSlot, bind, Except.bind, throw] at assign
  | some dst =>
    simp [instructions, instruction, localSlot, bind, Except.bind, pure, Except.pure] at assign
    subst_vars
    exact ⟨i,j,dst,rest,last,ei,ej,rfl,cont,final,rfl⟩

end FirTalos.HostedSteps
