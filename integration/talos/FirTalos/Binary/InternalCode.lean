module

public import FirTalos.Binary.ImportlessLayout
import all Fir.Wasm.Validate
import all FirTalos.TailCallRefinementSim

/-!
# The instructions reachable from an import-free entry

The absence of globals on the unlinked side rules out global writes,
including in nested branches. Transport that fact through the linker's
code relation. Only retained definitions can be called, even when the
linked module also contains allocating or reporting helpers.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Internal

open Wasm FirTalos.Linker
open Fir.Wasm (CheckContext Flow OperandStack checkInstructions checkInstruction)
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim

mutual
def NoWrite : Wasm.Program → Prop
  | [] => True
  | i :: rest => NoWriteOne i ∧ NoWrite rest
termination_by p => sizeOf p
def NoWriteOne : Wasm.Instruction → Prop
  | .globalSet _ => False
  | .block _ _ p _ _ | .loop _ _ p _ _ => NoWrite p
  | .iff _ _ p q _ _ => NoWrite p ∧ NoWrite q
  | _ => True
termination_by i => sizeOf i
end

theorem NoWrite.append {p q : Wasm.Program} (a : NoWrite p) (b : NoWrite q) :
    NoWrite (p ++ q) := by
  induction p with
  | nil => exact b
  | cons i p ih =>
    rw [NoWrite] at a
    rw [List.cons_append, NoWrite]
    exact ⟨a.1, ih a.2⟩

variable {m : Mod} {f : Fn}

mutual
theorem checked {ctx : CheckContext} {stack : Option OperandStack}
    {flow : Flow} {labels : LabelContext}
    {p : List Ins} {q : Wasm.Program}
    (valid : checkInstructions ctx stack p = .ok flow) (empty : ctx.globalKinds = #[]) (code : emitted p = true)
    (ok : instructions m f labels p = .ok q) : NoWrite q := by
  cases p with
  | nil => rw [instructions] at ok; cases ok; rw [NoWrite]; trivial
  | cons i is =>
    rw [checkInstructions] at valid
    obtain ⟨a, head, rest⟩ := bind_ok valid
    obtain ⟨b, tail, _⟩ := bind_ok rest
    obtain ⟨j, js, one, more, rfl⟩ := instructions_cons ok
    rw [emitted, Bool.and_eq_true] at code
    rw [NoWrite]
    exact ⟨checkedOne head empty code.1 one, checked tail empty code.2 more⟩
termination_by sizeOf p
theorem checkedOne {ctx : CheckContext} {stack : Option OperandStack}
    {flow : Flow} {labels : LabelContext}
    {i : Ins} {j : Wasm.Instruction}
    (valid : checkInstruction ctx stack i = .ok flow) (empty : ctx.globalKinds = #[]) (code : emittedOne i = true)
    (ok : instruction m f labels i = .ok j) : NoWriteOne j := by
  cases i with
  | globalSet idx kind =>
    rw [checkInstruction] at valid
    simp [empty] at valid
  | block l p | loop l p =>
    rw [checkInstruction] at valid
    obtain ⟨_, body, _⟩ := bind_ok valid
    rw [instruction] at ok
    obtain ⟨_, adapt, ok⟩ := bind_ok ok
    cases ok
    rw [NoWriteOne]
    exact checked body empty (by simpa [emittedOne] using code) adapt
  | ifElse p q =>
    rw [checkInstruction] at valid
    obtain ⟨_, _, rest⟩ := bind_ok valid
    obtain ⟨_, left, rest⟩ := bind_ok rest
    obtain ⟨_, right, _⟩ := bind_ok rest
    rw [instruction] at ok
    obtain ⟨_, a, ok⟩ := bind_ok ok
    obtain ⟨_, b, ok⟩ := bind_ok ok
    cases ok
    rw [emittedOne, Bool.and_eq_true] at code
    rw [NoWriteOne]
    exact ⟨checked left empty code.1 a, checked right empty code.2 b⟩
  | _ =>
    first
    | (simp only [emittedOne, Bool.false_eq_true] at code; done)
    | (rw [instruction] at ok
       try dsimp only at ok
       repeat' split at ok
       all_goals cases ok
       simp [NoWriteOne])
termination_by sizeOf i
end

theorem function_noWrite {w : Wasm.Function} (empty : m.globalKinds = #[])
    (valid : Fir.Wasm.validateModule m = .ok ()) (mem : f ∈ m.functions)
    (code : emitted f.body = true) (ok : function m f = .ok w) : NoWrite w.body := by
  have fn := Fir.Wasm.validateFunction_ok_of_validateModule m f valid (by simpa using mem)
  obtain ⟨flow, check⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction m f fn
  have good := (checkInstructions_unindexed_eq_indexed m f
    (Fir.Wasm.localNamesNodup_of_validateFunction m f fn) [] (some []) f.body).trans check
  unfold function at ok
  obtain ⟨p, body, ok⟩ := bind_ok ok
  cases ok
  apply NoWrite.append (checked good empty code body)
  rw [functionTerminal]
  dsimp only
  rw [good]
  repeat' split
  all_goals simp [NoWrite, NoWriteOne]

/-- Every non-control instruction that remains in the program preserves
the store, including on underflow and other local traps. -/
inductive Local : Wasm.Instruction → Prop
  | get (i : Nat) : Local (.localGet i)
  | set (i : Nat) : Local (.localSet i)
  | read (i : Nat) : Local (.globalGet i)
  | const (x : UInt32) : Local (.const x)
  | const64 (x : UInt64) : Local (.constI64 x)
  | float64 (x : UInt64) : Local (.f64Const x)
  | reinterpret32 : Local .f32ReinterpretI32
  | eq : Local .eq
  | eq64 : Local .eqI64
  | unreachable : Local .unreachable

theorem Local.unchanged {n : Wasm.Module} {i : Wasm.Instruction} {s t : Store Unit}
    {a b : Locals} {msg : String} (p : Local i)
    (step : execOne 1 n s a i {} = .Fallthrough t b ∨ execOne 1 n s a i {} = .Trap t msg) :
    t = s := by
  rcases step with step | step <;> rw [execOne.eq_def] at step <;> cases p
  all_goals dsimp only at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals rfl

inductive Static (live : Nat → Prop) : Wasm.Program → Prop
  | nil : Static live []
  | plain {i p} : Local i → Static live p → Static live (i :: p)
  | call {k p} : live k → Static live p → Static live (.call k :: p)
  | block {a r b p} : Static live b → Static live p → Static live (.block a r b :: p)
  | loop {a r b p} : Static live b → Static live p → Static live (.loop a r b :: p)
  | iff {a r b c p} : Static live b → Static live c → Static live p →
      Static live (.iff a r b c :: p)
  | br {k p} : Static live p → Static live (.br k :: p)
  | ret {p} : Static live p → Static live (.ret :: p)

def kept (T : Table) (k' : Nat) : Prop := ∃ k, T.kept k ∧ T.func k = k'

theorem static_of_code {T : Table} {w : Wasm.Module} {k : Nat} {p q : Wasm.Program}
    (bare : w.imports = []) (code : Code T w k p q) (safe : NoWrite p) :
    Static (kept T) q := by
  induction code with
  | nil => exact .nil
  | plain h _ ih =>
    rw [NoWrite] at safe
    apply Static.plain _ (ih safe.2)
    cases h <;> first | constructor | exact (show False by simpa [NoWriteOne] using safe.1).elim
  | operation at_ => simp [bare] at at_
  | call _ live _ ih => rw [NoWrite] at safe; exact .call ⟨_, live, rfl⟩ (ih safe.2)
  | block _ _ a b | loop _ _ a b =>
    rw [NoWrite, NoWriteOne] at safe
    first | exact .block (a safe.1) (b safe.2) | exact .loop (a safe.1) (b safe.2)
  | iff _ _ _ a b c =>
    rw [NoWrite, NoWriteOne] at safe
    exact .iff (a safe.1.1) (b safe.1.2) (c safe.2)
  | br _ ih => rw [NoWrite] at safe; exact .br (ih safe.2)
  | ret _ ih => rw [NoWrite] at safe; exact .ret (ih safe.2)

def ClosedCalls (live : Nat → Prop) (n : Wasm.Module) : Prop :=
  ∀ k, live k → ∀ f, n.funcs[k]? = some f → Static live f.body

theorem closedCalls {w n : Wasm.Module} {out : Mod} {c : Linker.Code} {ρ : Nat → Nat}
    (layout : Layout m out c ρ) (src : Rows m w) (dst : Rows out n)
    (bare : m.imports = #[]) (empty : m.globalKinds = #[]) :
    ClosedCalls (kept (table m out c ρ)) n := by
  rintro _ ⟨k, live, rfl⟩ g found
  have none : w.imports = [] := by rw [src.imports, bare]; rfl
  obtain ⟨f, atF, survives⟩ := live
  have at_ : m.functions[k]? = some f := by simpa [bare] using atF
  obtain ⟨before, atB, made⟩ := src.row _ _ at_
  obtain ⟨after, atA, linked⟩ := linked_funcs layout src dst k before
    ⟨f, atF, survives⟩ (by simp [none]) (by simpa [none] using atB)
  cases Option.some.inj (found.symm.trans atA)
  have mem := Array.mem_of_getElem? at_
  exact static_of_code none linked.body
    (function_noWrite empty src.valid mem (layout.emitted f mem) made)

end FirTalos.Linking.Internal
