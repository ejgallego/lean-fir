module

public import Fir.LeanIR.Spec.Proofs.Closure
import Fir.LeanIR.CoreBodies

/-! Relate the two-array parameter loop of the machine to list induction.
This also recovers the ABI of every stored closure field from ObjectWF. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {ps : List Param} {vs : List (Value a)} {v : Value a}

private theorem stream {s : Subarray (Value a)} (e : s.toList = v :: vs) :
    ∃ rest, Std.Stream.next? s = some (v, rest) ∧ rest.toList = vs := by
  have pos : 0 < s.size := by rw [← Subarray.length_toList,e]; simp
  have lt : s.start < s.stop := by change 0 < s.stop - s.start at pos; omega
  have eq : s[0] = v := by rw [Subarray.getElem_eq_getElem_toList]; simp [e]
  refine ⟨s.drop 1,?_,?_⟩
  · simp [Subarray.getElem_eq_getElem_array] at eq
    rw [CoreBodies.stream_next?_drop lt, eq]
  · simp [Subarray.toList_drop,e]

private def loop (p : Param) (state : Env a × Subarray (Value a)) :
    Exec (ForInStep (Env a × Subarray (Value a))) := do
  match Std.Stream.next? state.2 with
  | none => return .done state
  | some (v, rest) =>
    let t ← need (ImpureType.ofExpr? p.type)
    return .yield ((p.fvarId, ← checkedValue v t) :: state.1, rest)

def bindList (env : Env a) : List Param → List (Value a) → Exec (Env a)
  | [], _ => .ok env
  | _, [] => .error .invalid
  | p :: ps, v :: vs => do
    let t ← need (ImpureType.ofExpr? p.type)
    bindList ((p.fvarId, ← checkedValue v t) :: env) ps vs

private theorem loop_eq (env : Env a) (s : Subarray (Value a)) (len : ps.length = vs.length)
    (e : s.toList = vs) :
    (do let r ← forIn ps (env,s) loop; pure r.1 : Exec _) = bindList env ps vs := by
  induction ps generalizing env s vs with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨rest,next,eq⟩ := stream e
      simp only [List.forIn_cons,loop,next,bindList]
      cases ty : need (ImpureType.ofExpr? p.type) with
      | error => rfl
      | ok t =>
        simp only [Bind.bind, Except.bind]
        cases ck : checkedValue v t with
        | error => rfl
        | ok w => exact ih _ rest (Nat.succ.inj len) eq

theorem bind_eq (env : Env a) {ps : Array Param} {vs : Array (Value a)}
    (len : ps.size = vs.size) : bindParams env ps vs = bindList env ps.toList vs.toList := by
  have h := loop_eq env (ps := ps.toList) (vs := vs.toList) vs[*...*]
    (by simpa using len) Array.toList_mkSlice_rii
  rw [Array.forIn_toList, ← CoreBodies.toStream_array] at h
  unfold bindParams
  rw [show ensure .fir (ps.size == vs.size) = .ok () by simp [len,ensure]]
  exact h

private theorem bindList_fields {env out : Env a}
    (ok : bindList env ps vs = .ok out) (len : ps.length = vs.length)
    (abi : ∀ p ∈ ps, (ImpureType.ofExpr? p.type).any (·.isObjectField)) :
    ∀ x ∈ vs, x.matchesType .tobject := by
  induction ps generalizing env vs with
  | nil => cases vs <;> simp_all
  | cons p ps ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [bindList] at ok
      obtain ⟨t,ty,rest⟩ := bind_ok ok
      obtain ⟨w,ck,rest⟩ := bind_ok rest
      have ref := abi p List.mem_cons_self
      rw [need_ok ty] at ref
      change t.isObjectField at ref
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · unfold checkedValue at ck
        split at ck
        · obtain ⟨_,test,_⟩ := bind_ok ck
          exact (Bool.and_eq_true_iff.mp (ensure_ok test)).2
        · obtain ⟨_,test,_⟩ := bind_ok ck
          have h := ensure_ok test
          cases t <;> cases x with
          | object o => cases o <;> rfl
          | scalar | erased => first | rfl | contradiction
      · exact ih rest (Nat.succ.inj len) (fun p h => abi p (List.mem_cons_of_mem _ h)) x mem

/-- A successful boxed prefix binding certifies the original captured
values, before an erased parameter can replace one in the environment. -/
theorem boxed_prefix_fields {d : Decl} {n : Nat} {fixed : Array (Value a)} {env : Env a}
    (abi : boxedABI d = true)
    (run : bindParams [] (d.params.extract 0 n) fixed = .ok env) :
    (d.params.extract 0 n).size = fixed.size ∧
      ∀ x ∈ fixed, x.matchesType .tobject = true := by
  have len : (d.params.extract 0 n).size = fixed.size := by
    unfold bindParams at run
    obtain ⟨_,test,_⟩ := bind_ok run
    exact beq_iff_eq.mp (ensure_ok test)
  rw [bind_eq _ len] at run
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp abi).1).2
  refine ⟨len, ?_⟩
  intro x mem
  apply bindList_fields run (by simpa using len) _ x (by simpa using mem)
  intro p mem
  refine (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp all p ?_)).2
  simp at mem
  simpa using List.mem_of_mem_take mem

theorem referenceFields {rt : Runtime a} {r : Roots} {slots : OpenSlots} (ok : Ownership m rt r slots) :
    ReferenceFields rt.heap := by
  intro i c cell live
  have wf := (ok.coherent i c cell live).1
  cases obj : c.object <;> rw [obj] at wf <;> simp only [ObjectWF] at wf <;>
    simp only [HeapObject.fields]
  case ctor => simpa using wf.2.2.2.2
  case array => simpa using wf
  case closure f n fixed =>
    obtain ⟨d,_,abi,_,_,_,env,run⟩ := wf
    simpa using (boxed_prefix_fields abi run).2
  all_goals simp

end Fir.LeanIR.Spec.RC
