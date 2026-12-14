import FirBlueprint.Targets.ClosureOrigin
import Fir.Wasm.WellFormed

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A direct call can also allocate a closure if given too few
arguments. The production named-call check supplies full arity. -/
def NamedEntry (p : ImpureProgram) (names : Array Name) (fn : Name) (n : Nat) : Prop :=
  ∀ target, p.findDecl? fn = some target → n < target.params.size → names.contains fn = true

def LetOrigin (p : ImpureProgram) (names : Array Name) : LCNF.LetValue .impure → Prop
  | .pap fn _ => names.contains fn = true
  | .fap fn args => NamedEntry p names fn args.size
  | _ => True

mutual
/-- Syntactic coverage of each potential source allocation site,
including saved continuations and join bodies. -/
def CodeOrigin (p : ImpureProgram) (names : Array Name) : LCNF.Code .impure → Prop
  | .let decl k => LetOrigin p names decl.value ∧ CodeOrigin p names k
  | .fun _ _ h => nomatch h
  | .jp decl k => CodeOrigin p names decl.value ∧ CodeOrigin p names k
  | .cases cs => ∀ alt, alt ∈ cs.alts → AltOrigin p names alt
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k => CodeOrigin p names k
  | .jmp .. | .return .. | .unreach .. => True
termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  · cases decl
    simp [LCNF.FunDecl.value]
    omega
  · rename_i member
    have := Array.sizeOf_lt_of_mem member
    cases cs
    simp [LCNF.Cases.alts] at *
    omega

def AltOrigin (p : ImpureProgram) (names : Array Name) : LCNF.Alt .impure → Prop
  | .ctorAlt _ code | .default code => CodeOrigin p names code
  | .alt _ _ _ h => nomatch h
termination_by alt => sizeOf alt
decreasing_by all_goals simp_all <;> omega
end

def ProgramOrigin (p : ImpureProgram) (names : Array Name) : Prop :=
  ∀ fn decl body, p.findDecl? fn = some decl → decl.value = .code body → CodeOrigin p names body

def JoinOrigins (p : ImpureProgram) (names : Array Name) (joins : JoinEnv) : Prop :=
  ∀ j ∈ joins, CodeOrigin p names j.2.value

def FrameOrigin (p : ImpureProgram) (names : Array Name) : Frame → Prop
  | .bind _ k _ joins => CodeOrigin p names k ∧ JoinOrigins p names joins
  | .apply _ | .cache _ => True

def ControlOrigin (p : ImpureProgram) (names : Array Name) : Control → Prop
  | .code code => CodeOrigin p names code
  | .invokeName fn args => NamedEntry p names fn args.size
  | .invokeValue .. | .yielded .. => True

structure StateOrigin (p : ImpureProgram) (names : Array Name) (s : MachineState) : Prop where
  /-- The current program is the one whose names we checked. -/
  program : s.program = p
  /-- All live closure payloads have covered origins. -/
  heap : ClosureHeap (ClosureOrigin p names) s.runtime.heap
  /-- The pending instruction respects the selected names. -/
  control : ControlOrigin p names s.control
  /-- Every stored join body is covered. -/
  joins : JoinOrigins p names s.joins
  /-- Every saved continuation is covered. -/
  frames : ∀ frame ∈ s.frames, FrameOrigin p names frame

def ResultOrigin (p : ImpureProgram) (names : Array Name) : CoreResult → Prop
  | .next s | .external _ s => StateOrigin p names s
  | .done _ => True

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
