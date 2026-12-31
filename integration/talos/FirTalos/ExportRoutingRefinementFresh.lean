module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.TailCall
public import FirTalos.ValidateCalls
import all Fir.Wasm.Emit.TailCall

/-!
# Fresh evaluator names cannot conceal self calls

Validation resolves every call in a function, including nested and
unreachable instruction lists. Giving a copy of a checked function an
unused declaration name cannot turn a call in its body into a self call.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.TailCall
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)
open FirTalos.ValidateLaws (checkIndex_callSignature_eq)

mutual
  def mentionsDecl (y : Name) : Instruction → Bool
    | .call (.declaration z) => z == y
    | .block _ body | .loop _ body => mentionsDecls y body
    | .ifElse t e => mentionsDecls y t || mentionsDecls y e
    | _ => false
  def mentionsDecls (y : Name) : List Instruction → Bool
    | [] => false
    | x :: xs => mentionsDecl y x || mentionsDecls y xs
end

private theorem bindOk {ε α β : Type} {a : Except ε α} {k : α → Except ε β} {b : β}
    (h : (a >>= k) = .ok b) : ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem blockBodyLt (label : FVarId) (body rest : List Instruction) :
    sizeOf body < sizeOf (Instruction.block label body :: rest) := by
  calc
    sizeOf body < sizeOf (Instruction.block label body) := by simp_wf <;> omega
    _ < sizeOf (Instruction.block label body :: rest) :=
      List.sizeOf_lt_of_mem (by simp)

private theorem loopBodyLt (label : FVarId) (body rest : List Instruction) :
    sizeOf body < sizeOf (Instruction.loop label body :: rest) := by
  calc
    sizeOf body < sizeOf (Instruction.loop label body) := by simp_wf <;> omega
    _ < sizeOf (Instruction.loop label body :: rest) :=
      List.sizeOf_lt_of_mem (by simp)

private theorem ifThenBodyLt (thenBody elseBody rest : List Instruction) :
    sizeOf thenBody < sizeOf (Instruction.ifElse thenBody elseBody :: rest) := by
  calc
    sizeOf thenBody < sizeOf (Instruction.ifElse thenBody elseBody) := by simp_wf <;> omega
    _ < sizeOf (Instruction.ifElse thenBody elseBody :: rest) :=
      List.sizeOf_lt_of_mem (by simp)

private theorem ifElseBodyLt (thenBody elseBody rest : List Instruction) :
    sizeOf elseBody < sizeOf (Instruction.ifElse thenBody elseBody :: rest) := by
  calc
    sizeOf elseBody < sizeOf (Instruction.ifElse thenBody elseBody) := by simp_wf <;> omega
    _ < sizeOf (Instruction.ifElse thenBody elseBody :: rest) :=
      List.sizeOf_lt_of_mem (by simp)

mutual

private theorem checkInstructions_no_target :
    ∀ (ctx : CheckContext) (stack : Option OperandStack)
      (code : List Instruction) (flow : Flow) (y : Name)
      (_absent : ctx.callSignature? (.declaration y) = none)
      (_checked : checkInstructions ctx stack code = .ok flow),
      mentionsDecls y code = false := by
  intro ctx stack code flow y absent checked
  cases codeEq : code with
  | nil => rfl
  | cons inst rest =>
    rw [codeEq, checkInstructions_cons] at checked
    obtain ⟨firstFlow, first, after⟩ := bindOk checked
    obtain ⟨tailFlow, tail, _⟩ := bindOk after
    have headFalse : mentionsDecl y inst = false := by
      cases inst with
      | call target =>
        cases target with
        | runtime op => rfl
        | declaration z =>
          by_cases eq : z = y
          · subst z
            simp [checkInstruction, absent] at first
          · simp [mentionsDecl, eq]
      | block label body =>
        have nestedSizeLt : sizeOf body < sizeOf (Instruction.block label body :: rest) :=
          blockBodyLt label body rest
        let innerCtx := {ctx with labels := {fvarId := label, stack? := stack} :: ctx.labels}
        cases inner : checkInstructions innerCtx stack body with
        | error err => simp [checkInstruction, innerCtx, inner, bind, Except.bind] at first
        | ok innerFlow =>
          have absent' : innerCtx.callSignature? (.declaration y) = none := by
            simpa [innerCtx, CheckContext.callSignature?] using absent
          have innerFalse := checkInstructions_no_target innerCtx stack body innerFlow y absent' inner
          simpa [mentionsDecl] using innerFalse
      | loop label body =>
        have nestedSizeLt : sizeOf body < sizeOf (Instruction.loop label body :: rest) :=
          loopBodyLt label body rest
        let innerCtx := {ctx with labels := {fvarId := label, stack? := stack} :: ctx.labels}
        cases inner : checkInstructions innerCtx stack body with
        | error err => simp [checkInstruction, innerCtx, inner, bind, Except.bind] at first
        | ok innerFlow =>
          have absent' : innerCtx.callSignature? (.declaration y) = none := by
            simpa [innerCtx, CheckContext.callSignature?] using absent
          have innerFalse := checkInstructions_no_target innerCtx stack body innerFlow y absent' inner
          simpa [mentionsDecl] using innerFalse
      | ifElse thenBody elseBody =>
        have thenSizeLt : sizeOf thenBody < sizeOf (Instruction.ifElse thenBody elseBody :: rest) :=
          ifThenBodyLt thenBody elseBody rest
        have elseSizeLt : sizeOf elseBody < sizeOf (Instruction.ifElse thenBody elseBody :: rest) :=
          ifElseBodyLt thenBody elseBody rest
        cases branchInput : stack.mapM fun s => popKinds ctx.function.name s [.uint32] with
        | error err => simp [checkInstruction, branchInput, bind, Except.bind] at first
        | ok input =>
          cases thenChecked : checkInstructions ctx input thenBody with
          | error err => simp [checkInstruction, branchInput, thenChecked, bind, Except.bind] at first
          | ok thenFlow =>
            cases elseChecked : checkInstructions ctx input elseBody with
            | error err => simp [checkInstruction, branchInput, thenChecked, elseChecked,
                bind, Except.bind] at first
            | ok elseFlow =>
              have thenFalse := checkInstructions_no_target ctx input thenBody thenFlow y absent thenChecked
              have elseFalse := checkInstructions_no_target ctx input elseBody elseFlow y absent elseChecked
              simp [mentionsDecl, thenFalse, elseFalse]
      | _ => rfl
    have restFalse := checkInstructions_no_target ctx firstFlow.fallthrough rest tailFlow y absent tail
    simp [mentionsDecls, headFalse, restFalse]
termination_by ctx stack code flow y _ _ => sizeOf code
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

end

private theorem noSelfDeclHead (f : Function) (callee : Name) (rest : List Instruction)
    (hc : (callee == f.name) = false)
    (hrest : containsDirectSelfTailCall f rest = false) :
    containsDirectSelfTailCall f (.call (.declaration callee) :: rest) = false := by
  cases rest with
  | nil =>
    change (instructionContainsDirectSelfTailCall f (.call (.declaration callee)) ||
      containsDirectSelfTailCall f []) = false
    simp only [instructionContainsDirectSelfTailCall, Bool.false_or]
    exact hrest
  | cons next more =>
    cases next with
    | ret =>
      cases more with
      | nil => simp [containsDirectSelfTailCall, hc]
      | cons next more =>
        change (instructionContainsDirectSelfTailCall f (.call (.declaration callee)) ||
          containsDirectSelfTailCall f (.ret :: next :: more)) = false
        simp only [instructionContainsDirectSelfTailCall, Bool.false_or]
        exact hrest
    | localSet result =>
      cases more with
      | nil =>
        change (instructionContainsDirectSelfTailCall f (.call (.declaration callee)) ||
          containsDirectSelfTailCall f [.localSet result]) = false
        simp only [instructionContainsDirectSelfTailCall, Bool.false_or]
        exact hrest
      | cons next more =>
        cases next with
        | localGet returned =>
          cases more with
          | nil =>
            change (instructionContainsDirectSelfTailCall f (.call (.declaration callee)) ||
              containsDirectSelfTailCall f [.localSet result, .localGet returned]) = false
            simp only [instructionContainsDirectSelfTailCall, Bool.false_or]
            exact hrest
          | cons next more =>
            cases next with
            | ret =>
              cases more with
              | nil => simp [containsDirectSelfTailCall, hc]
              | cons next more =>
                change (instructionContainsDirectSelfTailCall f (.call (.declaration callee)) ||
                  containsDirectSelfTailCall f
                    (.localSet result :: .localGet returned :: .ret :: next :: more)) = false
                simp only [instructionContainsDirectSelfTailCall, Bool.false_or]
                exact hrest
            | _ => exact hrest
        | _ => exact hrest
    | _ => exact hrest

mutual

private theorem noSelf_list :
    ∀ (f : Function) (code : List Instruction),
      mentionsDecls f.name code = false →
      containsDirectSelfTailCall f code = false := by
  intro f code noMention
  cases codeEq : code with
  | nil => rfl
  | cons inst rest =>
    rw [codeEq] at noMention
    have parts : mentionsDecl f.name inst = false ∧ mentionsDecls f.name rest = false := by
      simpa [mentionsDecls] using noMention
    have restTail := noSelf_list f rest parts.2
    cases inst with
    | call target =>
      cases target with
      | runtime op =>
        simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, restTail]
      | declaration callee =>
        have calleeNe : (callee == f.name) = false := by simpa [mentionsDecl] using parts.1
        exact noSelfDeclHead f callee rest calleeNe restTail
    | block label body =>
      have bodyNo : mentionsDecls f.name body = false := by simpa [mentionsDecl] using parts.1
      have bodyTail := noSelf_list f body bodyNo
      simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, bodyTail, restTail]
    | loop label body =>
      have bodyNo : mentionsDecls f.name body = false := by simpa [mentionsDecl] using parts.1
      have bodyTail := noSelf_list f body bodyNo
      simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, bodyTail, restTail]
    | ifElse thenBody elseBody =>
      have bodyNo : mentionsDecls f.name thenBody = false ∧ mentionsDecls f.name elseBody = false := by
        simpa [mentionsDecl] using parts.1
      have thenTail := noSelf_list f thenBody bodyNo.1
      have elseTail := noSelf_list f elseBody bodyNo.2
      simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, thenTail, elseTail, restTail]
    | _ =>
      simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, restTail]
termination_by f code _ => sizeOf code
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

end

private theorem validated_function_no_y (m : Fir.Wasm.Module) (f : Function) (y : Name)
    (valid : validateModule m = .ok ()) (member : f ∈ m.functions.toList)
    (fresh : y ∉ (m.functions.map (·.name) ++
      m.imports.filterMap (·.declaration?)).toList) :
    mentionsDecls y f.body = false := by
  have freshLists : y ∉ (m.functions.map (·.name)).toList ++
      (m.imports.filterMap (·.declaration?)).toList := by
    simpa only [Array.toList_append] using fresh
  have noFunction : m.functions.find? (fun fn => fn.name == y) = none := by
    apply Array.find?_eq_none.mpr
    intro fn fnMem
    by_cases found : fn.name == y
    · have fnMemList : fn ∈ m.functions.toList := Array.mem_toList_iff.mpr fnMem
      have fnNameMem : fn.name ∈ (m.functions.map (·.name)).toList := by
        simpa only [Array.toList_map] using
          (List.mem_map.mpr ⟨fn, fnMemList, rfl⟩)
      have yMem : y ∈ (m.functions.map (·.name)).toList := by
        simpa [beq_iff_eq.mp found] using fnNameMem
      exact False.elim (freshLists (List.mem_append_left _ yMem))
    · exact found
  have noImport : m.imports.find? (fun imp => imp.declaration? == some y) = none := by
    apply Array.find?_eq_none.mpr
    intro imp impMem
    by_cases found : imp.declaration? == some y
    · have impMemList : imp ∈ m.imports.toList := Array.mem_toList_iff.mpr impMem
      have yMem : y ∈ (m.imports.filterMap (·.declaration?)).toList := by
        simpa only [Array.toList_filterMap] using
          (List.mem_filterMap.mpr ⟨imp, impMemList, beq_iff_eq.mp found⟩)
      exact False.elim (freshLists (List.mem_append_right _ yMem))
    · exact found
  have absentPublic : m.callSignature? (.declaration y) = none := by
    simp [Module.callSignature?, noImport, noFunction]
  have absentIndex : m.checkIndex.callSignature? (.declaration y) = none := by
    rw [checkIndex_callSignature_eq]
    exact absentPublic
  have functionValid := validateFunction_ok_of_validateModule m f valid member
  obtain ⟨flow, checked⟩ := checkInstructions_ok_of_validateFunction m f functionValid
  have absentContext :
      (validationContext m.checkIndex m f).callSignature? (.declaration y) = none := by
    simp [validationContext, CheckContext.callSignature?, absentIndex]
  exact checkInstructions_no_target (validationContext m.checkIndex m f) (some [])
    f.body flow y absentContext checked

theorem freshName_noRewrite (m : Fir.Wasm.Module) (f : Function) (y : Name)
    (valid : validateModule m = .ok ()) (member : f ∈ m.functions.toList)
    (fresh : y ∉ (m.functions.map (·.name) ++
      m.imports.filterMap (·.declaration?)).toList) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction {f with name := y}).1 = {f with name := y} := by
  have bodyMentions := validated_function_no_y m f y valid member fresh
  have noSelf := noSelf_list {f with name := y} f.body bodyMentions
  simp [Fir.Wasm.Emit.TailCall.rewriteFunction, noSelf]

end FirTalos.ExportRoutingRefinement
