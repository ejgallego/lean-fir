module

public import Fir.Wasm.Lower

/-!
# Instructions used by the linking simulation

This vocabulary is shared by lowering, the direct self-tail pass and
the proof that adaptation maps kept instructions to matching Talos code.
The float instructions arise when a loop restart clears locals.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker

abbrev Ins := Fir.Wasm.Instruction

mutual
/-- Code as the compiler emits it for a program. -/
def emitted : List Ins → Bool
  | [] => true
  | i :: is => emittedOne i && emitted is
termination_by structural p => p
def emittedOne : Ins → Bool
  | .localGet _ | .localGetObject _ | .localSet _ | .globalGet .. | .globalSet .. | .i32Const .. | .i64Const ..
  | .f64Const .. | .f32ReinterpretI32 .. | .i32Eq | .i64Eq | .unreachable | .ret | .br _ | .call _ => true
  | .block _ b | .loop _ b => emitted b
  | .ifElse a b => emitted a && emitted b
  | _ => false
termination_by structural i => i
end

theorem emitted_append (p q : List Ins) :
    emitted (p ++ q) = (emitted p && emitted q) := by
  induction p with
  | nil => simp [emitted]
  | cons i p ih => simp only [List.cons_append, emitted, ih, Bool.and_assoc]

end FirTalos.Linker
