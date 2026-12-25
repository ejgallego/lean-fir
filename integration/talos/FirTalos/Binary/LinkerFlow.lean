import FirTalos.Binary.LinkerAdapt
import FirTalos.Binary.CompiledAbi

/-!
# Where code ends

The adapter puts `unreachable` behind a body that never reaches its end. The
checker decides this. Here it is read from the code alone, so that the linked
function gets this instruction exactly when the function of the program does.
-/

set_option autoImplicit false
namespace FirTalos.Linker
open Lean
open Fir.Wasm (Instruction CheckContext Flow OperandStack checkInstruction checkInstructions SymbolicError)
open private checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical from Fir.Wasm.Validate

mutual
/-- Can the end be reached if the start can (`r`), and which labels does the code jump to? -/
def flows (r : Bool) : List Ins → Bool × List Name
  | [] => (r, [])
  | i :: is =>
    let a := flowsOne r i
    let b := flows a.1 is
    (b.1, a.2 ++ b.2)
termination_by p => sizeOf p
def flowsOne (r : Bool) : Ins → Bool × List Name
  | .block l b => let a := flows r b; (r && (a.1 || a.2.contains l.name), a.2.filter (· != l.name))
  | .loop l b => let a := flows r b; (r && a.1, a.2.filter (· != l.name))
  | .ifElse a b => let x := flows r a; let y := flows r b; (x.1 || y.1, x.2 ++ y.2)
  | .br l => (false, if r then [l.name] else [])
  | .ret | .unreachable => (false, [])
  | _ => (r, [])
termination_by i => sizeOf i
end

set_option maxHeartbeats 4000000 in
theorem simple_branches {ctx : CheckContext} {stack : Option OperandStack} {i : Ins} {flow : Flow}
    (simple : i.hasSimpleFallthrough) (ok : checkInstruction ctx stack i = .ok flow) : flow.branches = [] := by
  cases i <;> simp only [Instruction.hasSimpleFallthrough] at simple
  all_goals simp only [checkInstruction, checkUnaryPhysical, checkBinaryPhysical,
    checkLoadPhysical, checkStorePhysical] at ok
  all_goals peel ok
  all_goals (cases ok; rfl)

theorem flowsOne_simple {i : Ins} (simple : i.hasSimpleFallthrough) (r : Bool) : flowsOne r i = (r, []) := by
  cases i <;> first | (cases simple; done) | simp only [flowsOne]

theorem simple_reads {ctx : CheckContext} {stack : Option OperandStack} {i : Ins} {flow : Flow}
    (simple : i.hasSimpleFallthrough) (ok : checkInstruction ctx stack i = .ok flow) :
    flow.fallthrough.isSome = stack.isSome ∧ flow.branches = [] := by
  refine ⟨?_, simple_branches simple ok⟩
  cases stack with
  | none => rw [Fir.Wasm.checkInstruction_fallthrough_none_of_unreachable_simple ctx i flow simple ok]
  | some s => exact Fir.Wasm.checkInstruction_fallthrough_some_of_simple ctx s i simple flow ok

/-- `out` describes what the checker found. -/
def Reads (flow : Flow) (out : Bool × List Name) : Prop :=
  flow.fallthrough.isSome = out.1 ∧ flow.branches.map (·.name) = out.2

theorem names_filter (l : FVarId) (bs : List FVarId) :
    (bs.filter (·.name != l.name)).map (·.name) = (bs.map (·.name)).filter (· != l.name) := by
  rw [List.filter_map]; rfl

theorem names_any (l : FVarId) (bs : List FVarId) :
    bs.any (·.name == l.name) = (bs.map (·.name)).contains l.name := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.any_cons, List.map_cons, List.contains_cons, ih]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)

mutual
theorem checked_reads {ctx : CheckContext} {stack : Option OperandStack} : ∀ {p : List Ins} {flow : Flow},
    checkInstructions ctx stack p = .ok flow → Reads flow (flows stack.isSome p)
  | [], flow, ok => by
    rw [checkInstructions] at ok; cases ok
    exact ⟨by rw [flows], by rw [flows]; rfl⟩
  | i :: is, flow, ok => by
    rw [checkInstructions] at ok
    obtain ⟨a, one, ok⟩ := bind_ok ok
    obtain ⟨b, rest, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨a₁, a₂⟩ := checkedOne_reads one
    obtain ⟨b₁, b₂⟩ := checked_reads rest
    rw [a₁] at b₁ b₂
    exact ⟨by rw [flows]; exact b₁, by rw [flows, List.map_append, a₂, b₂]⟩
termination_by p => sizeOf p
theorem checkedOne_reads {ctx : CheckContext} {stack : Option OperandStack} : ∀ {i : Ins} {flow : Flow},
    checkInstruction ctx stack i = .ok flow → Reads flow (flowsOne stack.isSome i)
  | i, flow, ok => by
    by_cases simple : i.hasSimpleFallthrough
    · obtain ⟨a, b⟩ := simple_reads simple ok
      exact ⟨by rw [flowsOne_simple simple]; exact a, by rw [flowsOne_simple simple, b]; rfl⟩
    cases i with
    | block l b =>
        rw [checkInstruction] at ok
        obtain ⟨inner, body, ok⟩ := bind_ok ok
        obtain ⟨h₁, h₂⟩ := checked_reads body
        dsimp only at h₁ h₂ ok
        obtain ⟨normal, value, rfl⟩ : ∃ n : Bool, n = (stack.isSome && inner.fallthrough.isSome) ∧
            flow = { fallthrough := if n || inner.branches.any (·.name == l.name) then stack else none, branches := inner.branches.filter (·.name != l.name) } := by
          split at ok
          · split at ok <;> cases ok; exact ⟨true, by simp only [*, Option.isSome_some, Bool.and_self], rfl⟩
          · cases ok
          · cases ok; exact ⟨false, by simp only [*, Option.isSome_none, Bool.and_false], rfl⟩
        refine ⟨?_, by rw [flowsOne, names_filter, h₂]⟩
        rw [flowsOne, names_any, h₂]
        dsimp only
        rw [← h₁]
        rw [value]
        cases stack <;> cases inner.fallthrough <;> simp <;> split <;> simp_all
    | loop l b =>
        rw [checkInstruction] at ok
        obtain ⟨inner, body, ok⟩ := bind_ok ok
        obtain ⟨h₁, h₂⟩ := checked_reads body
        dsimp only at h₁ h₂ ok
        obtain ⟨normal, value, rfl⟩ : ∃ n : Bool, n = (stack.isSome && inner.fallthrough.isSome) ∧
            flow = { fallthrough := if n then stack else none, branches := inner.branches.filter (·.name != l.name) } := by
          split at ok
          · split at ok <;> cases ok; exact ⟨true, by simp only [*, Option.isSome_some, Bool.and_self], rfl⟩
          · cases ok
          · cases ok; exact ⟨false, by simp only [*, Option.isSome_none, Bool.and_false], rfl⟩
        refine ⟨?_, by rw [flowsOne, names_filter, h₂]⟩
        rw [flowsOne]
        dsimp only
        rw [← h₁]
        rw [value]
        cases stack <;> cases inner.fallthrough <;> simp
    | ifElse x y =>
        rw [checkInstruction] at ok
        obtain ⟨start, popped, ok⟩ := bind_ok ok
        have live : start.isSome = stack.isSome := by
          cases stack with
          | none => cases popped; rfl
          | some s => obtain ⟨_, _, popped⟩ := bind_ok popped; cases popped; rfl
        obtain ⟨f, left, ok⟩ := bind_ok ok
        obtain ⟨g, right, ok⟩ := bind_ok ok
        obtain ⟨out, merged, ok⟩ := bind_ok ok
        obtain ⟨f₁, f₂⟩ := checked_reads left
        obtain ⟨g₁, g₂⟩ := checked_reads right
        rw [live] at f₁ f₂ g₁ g₂
        have both : out.isSome = (f.fallthrough.isSome || g.fallthrough.isSome) := by
          unfold Fir.Wasm.mergeFallthrough at merged
          split at merged
          · next a b => cases merged; rw [a, b]; rfl
          · next a b => cases merged; rw [a, b]; rfl
          · next a b => cases merged; rw [a, b]; rfl
          · next a b =>
            split at merged
            · cases merged; rw [a, b]; rfl
            · cases merged
        have eq : flow = { fallthrough := out, branches := f.branches ++ g.branches } := by
          split at ok
          · split at ok <;> cases ok; rfl
          · cases ok
          · cases ok; rfl
        subst eq
        exact ⟨by rw [flowsOne]; dsimp only; rw [both, f₁, g₁], by rw [flowsOne, List.map_append, f₂, g₂]⟩
    | br l =>
        rw [checkInstruction] at ok
        have eq : flow = { fallthrough := none, branches := if stack.isSome then [l] else [] } := by
          peel ok
          all_goals (cases ok; rfl)
        subst eq
        exact ⟨by rw [flowsOne]; rfl, by rw [flowsOne]; cases stack <;> rfl⟩
    | ret =>
        unfold checkInstruction at ok
        have eq : flow = { fallthrough := none } := by
          peel ok
          all_goals (cases ok; rfl)
        subst eq
        exact ⟨by rw [flowsOne]; rfl, by rw [flowsOne]; rfl⟩
    | unreachable =>
        rw [checkInstruction] at ok; cases ok
        exact ⟨by rw [flowsOne]; rfl, by rw [flowsOne]; rfl⟩
    | _ => exact absurd True.intro simple
termination_by i => sizeOf i
end

/-- Whether the end of a checked body can be reached depends on its code alone. -/
theorem fallthrough_flows {ctx : CheckContext} {p : List Ins} {flow : Flow}
    (ok : checkInstructions ctx (some []) p = .ok flow) : flow.fallthrough.isSome = (flows true p).1 :=
  (checked_reads ok).1

/-- Code whose end can be reached and that does not jump out. Such code can
take the place of a call. -/
def Falls (p : List Ins) : Prop := flows true p = (true, [])

theorem flows_append (r : Bool) : ∀ p q,
    flows r (p ++ q) = ((flows (flows r p).1 q).1, (flows r p).2 ++ (flows (flows r p).1 q).2)
  | [], q => by rw [List.nil_append, flows]; rfl
  | i :: p, q => by
    rw [List.cons_append, flows, flows]
    dsimp only
    rw [flows_append _ p q]
    simp only [List.append_assoc]

end FirTalos.Linker
