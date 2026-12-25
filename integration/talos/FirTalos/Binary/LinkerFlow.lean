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
open Fir.Wasm (CallTarget Instruction CheckContext Flow OperandStack checkInstruction checkInstructions SymbolicError)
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

mutual
theorem flows_dead : ∀ p, flows false p = (false, [])
  | [] => by rw [flows]
  | i :: p => by rw [flows, flowsOne_dead i]; dsimp only; rw [flows_dead p]; rfl
termination_by p => sizeOf p
theorem flowsOne_dead (i : Ins) : flowsOne false i = (false, []) := by
  by_cases simple : i.hasSimpleFallthrough
  · exact flowsOne_simple simple false
  cases i with
  | block l b => rw [flowsOne, flows_dead b]; rfl
  | loop l b => rw [flowsOne, flows_dead b]; rfl
  | ifElse a b => rw [flowsOne, flows_dead a, flows_dead b]; rfl
  | br l => rw [flowsOne]; rfl
  | ret => rw [flowsOne]
  | unreachable => rw [flowsOne]
  | _ => exact absurd True.intro simple
termination_by sizeOf i
end

theorem Falls.any {p : List Ins} (h : Falls p) (r : Bool) : flows r p = (r, []) := by
  cases r with
  | true => exact h
  | false => exact flows_dead p

mutual
/-- The targets of all calls. -/
def targets : List Ins → List CallTarget
  | [] => []
  | i :: is => targetsOne i ++ targets is
termination_by p => sizeOf p
def targetsOne : Ins → List CallTarget
  | .call t => [t]
  | .block _ b | .loop _ b => targets b
  | .ifElse a b => targets a ++ targets b
  | _ => []
termination_by i => sizeOf i
end

mutual
/-- The replacement of calls keeps the flow. -/
theorem flows_subst {c : Code} : ∀ (p : List Ins) (r : Bool), (∀ t ∈ targets p, Falls (c t)) →
    flows r (subst c p) = flows r p
  | [], r, _ => by rw [subst]
  | i :: p, r, fine => by
    rw [targets] at fine
    rw [subst, flows_append, flows_substOne i r fun t mem => fine t (List.mem_append_left _ mem),
      flows_subst p _ fun t mem => fine t (List.mem_append_right _ mem), flows]
termination_by p => sizeOf p
theorem flows_substOne {c : Code} (i : Ins) (r : Bool) (fine : ∀ t ∈ targetsOne i, Falls (c t)) :
    flows r (substOne c i) = flowsOne r i := by
  have single : ∀ j, flows r [j] = flowsOne r j := fun j => by
    simp [flows]
  cases i with
  | call t =>
    rw [substOne, (fine t (by simp [targetsOne])).any, flowsOne_simple (i := .call t) True.intro]
  | block l b => rw [substOne, single, flowsOne, flowsOne, flows_subst b r (by simpa [targetsOne] using fine)]
  | loop l b => rw [substOne, single, flowsOne, flowsOne, flows_subst b r (by simpa [targetsOne] using fine)]
  | ifElse a b =>
    rw [targetsOne] at fine
    rw [substOne, single, flowsOne, flowsOne, flows_subst a r fun t mem => fine t (List.mem_append_left _ mem),
      flows_subst b r fun t mem => fine t (List.mem_append_right _ mem)]
  | _ => simp only [substOne]; exact single _
termination_by sizeOf i
end

mutual
theorem flows_regl (ρ : Nat → Nat) : ∀ (p : List Ins) (r : Bool), flows r (regl ρ p) = flows r p
  | [], r => by rw [regl]
  | i :: p, r => by rw [regl, flows, flows, flowsOne_regl ρ i r]; dsimp only; rw [flows_regl ρ p]
termination_by p => sizeOf p
theorem flowsOne_regl (ρ : Nat → Nat) (i : Ins) (r : Bool) : flowsOne r (reglOne ρ i) = flowsOne r i := by
  cases i with
  | block l b => rw [reglOne, flowsOne, flowsOne, flows_regl ρ b]
  | loop l b => rw [reglOne, flowsOne, flowsOne, flows_regl ρ b]
  | ifElse a b => rw [reglOne, flowsOne, flowsOne, flows_regl ρ a, flows_regl ρ b]
  | _ => simp only [reglOne, flowsOne]
termination_by sizeOf i
end

/-- The adapter's last instruction, from the code alone. -/
def terminal (p : List Ins) : Wasm.Program :=
  if (flows true p).1 then [] else
    match p.getLast? with
    | some .ret | some .unreachable | some (.br _) => []
    | _ => [.unreachable]

theorem functionTerminal_eq {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (ok : ∃ flow, checkInstructions { module := m, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body = .ok flow) :
    functionTerminal m f = terminal f.body := by
  obtain ⟨flow, ok⟩ := ok
  have eq := fallthrough_flows ok
  obtain ⟨normal, branches⟩ := flow
  unfold functionTerminal terminal
  dsimp only at eq ⊢
  rw [ok, ← eq]
  cases normal <;> rfl

/-- An instruction that ends the code by itself. -/
def ends : Ins → Bool
  | .ret | .unreachable | .br _ => true
  | _ => false

theorem ends_flows {i : Ins} (h : ends i = true) (r : Bool) : (flowsOne r i).1 = false := by
  cases i <;> first | (cases h; done) | simp only [flowsOne]

theorem Falls.last {p : List Ins} (h : Falls p) {i : Ins} (last : p.getLast? = some i) : ends i = false := by
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp last
  cases e : ends i with
  | false => rfl
  | true =>
    have := congrArg Prod.fst h
    rw [flows_append] at this
    simp only [flows, ends_flows e] at this
    cases this

theorem terminal_eq (p : List Ins) : terminal p =
    if (flows true p).1 || (p.getLast?.map ends).getD false then [] else [.unreachable] := by
  unfold terminal
  cases (flows true p).1 with
  | true => simp
  | false =>
    cases e : p.getLast? with
    | none => simp
    | some i => cases i <;> simp [ends]

theorem last_subst {c : Code} : ∀ (p : List Ins), (∀ t ∈ targets p, Falls (c t) ∧ c t ≠ []) →
    (((subst c p).getLast?).map ends).getD false = ((p.getLast?).map ends).getD false := by
  intro p fine
  cases e : p.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp e, subst]; rfl
  | some i =>
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp e
    rw [subst_append, subst_single]
    have mem : ∀ t ∈ targetsOne i, Falls (c t) ∧ c t ≠ [] := by
      intro t mem
      refine fine t ?_
      clear e fine
      induction q with
      | nil => rw [List.nil_append, targets, targets]; simpa using mem
      | cons j q ih => rw [List.cons_append, targets]; exact List.mem_append_right _ ih
    cases i with
    | call t =>
      obtain ⟨falls, some_⟩ := mem t (by simp [targetsOne])
      rw [substOne, List.getLast?_append_of_ne_nil _ some_]
      cases l : (c t).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp l) some_
      | some j => simpa [ends] using falls.last l
    | _ => simp [substOne, ends]

theorem last_regl (ρ : Nat → Nat) (p : List Ins) :
    (((regl ρ p).getLast?).map ends).getD false = ((p.getLast?).map ends).getD false := by
  cases e : p.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp e, regl]; rfl
  | some i =>
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp e
    rw [regl_append, regl, regl]
    cases i <;> simp [reglOne, ends]

/-- The linker does not change the adapter's last instruction. -/
theorem terminal_linked {c : Code} {ρ : Nat → Nat} {p : List Ins}
    (fine : ∀ t ∈ targets p, Falls (c t) ∧ c t ≠ []) : terminal (regl ρ (subst c p)) = terminal p := by
  rw [terminal_eq, terminal_eq, flows_regl, flows_subst p true fun t mem => (fine t mem).1, last_regl, last_subst p fine]

end FirTalos.Linker
