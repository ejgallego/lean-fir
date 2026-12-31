module

public import Fir.Compiler.HeapClosureCall
public import Fir.LeanIR.Spec.Ownership.Params

/-!
# Operand loads for boxed calls

Every captured variable needs a related local when read. No condition is
imposed on dead variables or on erased parameters that are never read.
An erased *argument* emits the Wasm32 zero word. A live argument passed
to an erased parameter still reads the original local before binding.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler

variable {m : AddrMap} {sc : Spec.Scope .bits32}
  {locals : FVarId → Option ConcreteValue}
  {raw : Array Spec.Arg} {xs : Array (Spec.Value .bits32)}

/-- Operand correspondence at the call site. -/
def ReadsLocals (m : AddrMap) (sc : Spec.Scope .bits32)
    (locals : FVarId → Option ConcreteValue) (raw : Array Spec.Arg) : Prop :=
  ∀ x v, (LCNF.Arg.fvar x : Spec.Arg) ∈ raw → sc.get x = .ok v →
    ∃ w, locals x = some w ∧ SpecValueRel m w v

/-- Each constructor describes one emitted instruction and the lane it
pushes, in argument order before reversing onto the operand stack. -/
inductive Loads (locals : FVarId → Option ConcreteValue) : Instruction → ConcreteValue → Prop
  | erased : Loads locals (.i32Const .erased 0) (.word32 Word32.zero)
  | localGet {x w} : locals x = some w → Loads locals (.localGet x) w

def operand : Spec.Arg → Instruction
  | .erased => .i32Const .erased 0
  | .fvar x => .localGet x

private theorem operand_read {arg : Spec.Arg} {v : Spec.Value .bits32}
    (read : ReadsLocals m sc locals raw) (member : arg ∈ raw)
    (source : sc.arg arg = .ok v) :
    ∃ w, Loads locals (operand arg) w ∧ SpecValueRel m w v := by
  cases arg with
  | erased => cases source; exact ⟨_, .erased, .erased⟩
  | fvar x =>
    obtain ⟨_, get, rel⟩ := read x v member source
    exact ⟨_, .localGet get, rel⟩
  | type _ h => nomatch h

private theorem prepend_rel {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    {as : List α} {bs : List β} (one : R a b) (rest : TraceRel R as.toArray bs.toArray) :
    TraceRel R (a :: as).toArray (b :: bs).toArray := by
  simp only [TraceRel, List.size_toArray, List.length_cons, List.getElem_toArray] at *
  refine ⟨congrArg Nat.succ rest.1, ?_⟩
  rintro (_ | i) ha hb
  · exact one
  · exact rest.2 i (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

theorem ReadsLocals.arguments (read : ReadsLocals m sc locals raw)
    (mapped : raw.mapM sc.arg = .ok xs) :
    ∃ args, TraceRel (Loads locals) (raw.map operand) args ∧
      TraceRel (SpecValueRel m) args xs := by
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases run : raw.toList.mapM sc.arg with
  | error => rw [run] at mapped; contradiction
  | ok values =>
    rw [run] at mapped
    cases mapped
    suffices aux : ∀ (as : List Spec.Arg) (vs : List (Spec.Value .bits32)),
        (∀ a ∈ as, a ∈ raw) → as.mapM sc.arg = .ok vs →
          ∃ ws : List ConcreteValue,
            TraceRel (Loads locals) (as.map operand).toArray ws.toArray ∧
            TraceRel (SpecValueRel m) ws.toArray vs.toArray by
      obtain ⟨ws, instructions, related⟩ := aux raw.toList values (by simp) run
      rw [← Array.toList_map, Array.toArray_toList] at instructions
      exact ⟨ws.toArray, instructions, related⟩
    intro as
    induction as with
    | nil =>
      intro vs _ done
      cases done
      exact ⟨[], by simp [TraceRel], by simp [TraceRel]⟩
    | cons a as ih =>
      intro vs mem done
      rw [List.mapM_cons] at done
      obtain ⟨v, source, done⟩ := Spec.bind_ok done
      obtain ⟨tail, rest, done⟩ := Spec.bind_ok done
      cases done
      obtain ⟨w, ins, rel⟩ := operand_read read (mem a List.mem_cons_self) source
      obtain ⟨ws, instructions, related⟩ := ih tail (fun x h => mem x (List.mem_cons_of_mem _ h)) rest
      exact ⟨w :: ws, prepend_rel ins instructions, prepend_rel rel related⟩

theorem checked_boxed_param {p : Spec.Param}
    (obj : (ImpureType.ofExpr? p.type).any (·.isObjectField) = true) :
    ∃ expected, checkedAbiKind? p.type = .ok (some expected) ∧
      expected.isObjectField = true := by
  have kind {ty : Expr} {k : AbiKind} (h : abiKind? ty = .ok (some k)) :
      checkedAbiKind? ty = .ok (some k) := by rw [checkedAbiKind?, h]; rfl
  generalize p.type = ty at obj ⊢
  unfold ImpureType.ofExpr? at obj
  split at obj <;> first
    | contradiction
    | exact ⟨.object, kind abiKind?_object, rfl⟩
    | exact ⟨.tagged, kind abiKind?_tagged, rfl⟩
    | exact ⟨.tobject, kind abiKind?_tobject, rfl⟩
    | exact ⟨.erased, kind abiKind?_erased, rfl⟩

theorem compileArg_operand {ctx : Fir.Wasm.Context} {arg : Spec.Arg}
    {code : List Instruction} {k : AbiKind}
    (ok : compileArg ctx arg = .ok (code, k)) : code = [operand arg] := by
  cases arg with
  | erased => cases ok; rfl
  | fvar x =>
    simp only [compileArg] at ok
    split at ok
    · cases ok; rfl
    · contradiction
  | type _ h => nomatch h

theorem partial_operand {ctx : Fir.Wasm.Context} {p : Spec.Param}
    {expected k : AbiKind} {arg : Spec.Arg} {code : List Instruction}
    (obj : (ImpureType.ofExpr? p.type).any (·.isObjectField) = true)
    (ok : compilePartialArgument ctx p expected arg = .ok (code, k)) :
    code = [operand arg] := by
  obtain ⟨ty, get, _⟩ := checked_boxed_param obj
  unfold compilePartialArgument compileDeclarationArgument at ok
  cases run : compileArg ctx arg with
  | error => simp [run, bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨part, kind⟩ := pair
    simp only [run, get, bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · contradiction
    · cases ok; exact compileArg_operand run

/-- A successful operand compilation appends one instruction per argument
in order. The accumulator may also carry ABI descriptors. -/
theorem fold_operands {α β : Type} {as : Array α} {init out : β}
    {run : β → α → Except CompileError β} (code : β → List Instruction)
    (arg : α → Spec.Arg) (ok : as.foldlM run init = .ok out) (empty : code init = [])
    (push : ∀ item ∈ as, ∀ before after, run before item = .ok after →
      code after = code before ++ [operand (arg item)]) :
    code out = ((as.map arg).map operand).toList := by
  suffices aux : ∀ (items : List α) (acc : β), (∀ x ∈ items, x ∈ as) →
      items.foldlM run acc = .ok out →
      code out = code acc ++ (items.map arg).map operand by
    rw [← Array.foldlM_toList] at ok
    simpa [empty] using aux as.toList init (by simp) ok
  intro items
  induction items with
  | nil =>
    intro acc _ done
    cases done
    simp
  | cons x rest ih =>
    intro acc mem done
    rw [List.foldlM_cons] at done
    cases step : run acc x with
    | error => simp [step, bind, Except.bind] at done
    | ok mid =>
      simp only [step, bind, Except.bind] at done
      have new := push x (mem x List.mem_cons_self) acc mid step
      rw [ih mid (fun y h => mem y (List.mem_cons_of_mem _ h)) done, new]
      simp

end Fir.Wasm.Concrete.SpecHeap
