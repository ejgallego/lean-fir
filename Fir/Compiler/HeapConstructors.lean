module

public import Fir.Compiler.HeapArguments
public import Fir.Compiler.WideCheck
public import Fir.Compiler.HeapLiterals

/-!
# Checked constructor lets and the precise operands they emit

A source allocation produces a fresh heap reference. The ownership
invariant after that step ensures every stored field is object-shaped.
It therefore suffices to relate individual local reads to recover the
complete ordered list of Wasm32 operands.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {info : LCNF.CtorInfo}
  {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
  {oracle : Spec.ExternalOracle .bits32} {st next : Spec.State .bits32}
  {sc : Spec.Scope .bits32} {tail : Spec.Code} {code : List Instruction}
  {raw : Array Spec.Arg} {xs : Array (Spec.Value .bits32)}
  {m : AddrMap} {locals : FVarId → Option ConcreteValue}

/-- A successful reference constructor step cannot erase the new object
when checking the let binder. -/
theorem step_constructor (ctor : decl.value = .ctor info raw)
    (ref : info.isRef = true) (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ xs, Spec.layoutFits .bits32 .leanC info = true ∧ raw.size = info.size ∧
      raw.mapM sc.arg = .ok xs ∧
      let result := Spec.alloc st.rt.heap (.ctor (newCtor info xs))
      next = { st with
        rt.heap := result.1
        control := .code {sc with env := (decl.fvarId, result.2) :: sc.env} tail } := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, _, eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [ctor] at eval
  simp only [ref, ↓reduceIte] at eval
  obtain ⟨_, guard, eval⟩ := Spec.bind_ok eval
  obtain ⟨fits, size⟩ := Bool.and_eq_true_iff.mp (Spec.ensure_ok guard)
  obtain ⟨xs, mapped, eval⟩ := Spec.bind_ok eval
  refine ⟨xs, fits, eq_of_beq size, mapped, ?_⟩
  simp only [pure_bind, Spec.continueLet, Spec.alloc] at eval
  obtain ⟨v, checked, eval⟩ := Spec.bind_ok eval
  have loc := Spec.checkedValue_loc checked
  cases eval
  cases v with
  | object ptr =>
    cases ptr with
    | tagged => contradiction
    | heap l =>
      simp [Spec.Value.loc?] at loc
      subst l
      rfl
  | _ => contradiction

theorem constructor_fields {γ o base}
    (own : Spec.Owned mod next γ o base)
    (allocated : next.rt.heap = (Spec.alloc st.rt.heap (.ctor (newCtor info xs))).1) :
    ∀ v ∈ xs, v.matchesType .tobject = true := by
  let fresh : Spec.HeapCell .bits32 := { object := .ctor (newCtor info xs) }
  have cell : next.rt.heap[st.rt.heap.size]? = some fresh := by
    rw [allocated]
    change (st.rt.heap.push fresh)[st.rt.heap.size]? = some fresh
    simp
  have valid : Spec.ObjectWF mod (.ctor (newCtor info xs)) :=
    (own.heap.coherent _ fresh cell rfl).1
  exact valid.2.2.2.2

/-- The lowerer emits one operand and one parameter kind for each
argument. Error propagation rules out a missing local in any position. -/
theorem compileArgs_shape {kinds : Array AbiKind}
    (compiled : compileArgs ctx raw = .ok (code, kinds)) :
    code = (raw.map operand).toList ∧ kinds.size = raw.size := by
  let run := fun (state : List Instruction × Array AbiKind) (arg : Spec.Arg) => do
    let (fragment, kind) ← compileArg ctx arg
    pure (state.1 ++ fragment, state.2.push kind)
  have go (args : List Spec.Arg) (inst : List Instruction) (ks : Array AbiKind)
      (ok : args.foldlM run (inst, ks) = .ok (code, kinds)) :
      code = inst ++ args.map operand ∧ kinds.size = ks.size + args.length := by
    induction args generalizing inst ks with
    | nil =>
      cases ok
      simp
    | cons a as ih =>
      rw [List.foldlM_cons] at ok
      cases part : compileArg ctx a with
      | error => simp [run, part, bind, Except.bind] at ok
      | ok pair =>
        obtain ⟨fragment, k⟩ := pair
        have one := compileArg_operand part
        simp only [run, part, bind, Except.bind, pure, Except.pure] at ok
        obtain ⟨eq, count⟩ := ih _ _ ok
        simp [eq, one, count, Nat.add_assoc, Nat.add_comm]
  unfold compileArgs at compiled
  rw [← Array.foldlM_toList] at compiled
  simpa using go raw.toList [] #[] compiled

theorem compiled_constructor (ctor : decl.value = .ctor info raw)
    (compiled : compileLetValue ctx decl = .ok code) :
    ∃ kinds result, code = (raw.map operand).toList ++
        [.call (.runtime (.allocCtor info kinds result))] ∧ kinds.size = raw.size := by
  unfold compileLetValue at compiled
  rw [ctor] at compiled
  cases res : letValueKind decl with
  | error => simp [res, bind, Except.bind] at compiled
  | ok result =>
    simp only [res, bind, Except.bind] at compiled
    split at compiled
    case isFalse => contradiction
    cases call : compileArgs ctx raw with
    | error => simp [call] at compiled
    | ok pair =>
      obtain ⟨inst, ks⟩ := pair
      simp only [call, pure, Except.pure, Except.ok.injEq] at compiled
      obtain ⟨emitted, count⟩ := compileArgs_shape call
      exact ⟨ks, result, by rw [← compiled, emitted], count⟩

private theorem word_of_related {c : ConcreteValue} {v : Spec.Value .bits32}
    (rel : SpecValueRel m c v) (field : v.matchesType .tobject = true) :
    c = .word32 (wordOf m v) ∧ SpecObjectRel m (wordOf m v) v := by
  cases rel with
  | tagged p b => exact ⟨rfl, .tagged p b⟩
  | heap l a map heap =>
    simp only [wordOf, map, Option.getD_some]
    exact ⟨trivial, .heap l a map heap⟩
  | erased => exact ⟨rfl, .erased⟩
  | _ => contradiction

/-- The words obtained from the source fields also describe every load in
the emitted operand sequence. -/
theorem ReadsLocals.fields (read : ReadsLocals m sc locals raw)
    (mapped : raw.mapM sc.arg = .ok xs)
    (objects : ∀ v ∈ xs, v.matchesType .tobject = true) :
    let fields := (xs.map (wordOf m)).toList
    xs.size = raw.size ∧ fields.length = raw.size ∧
    TraceRel (Loads locals) (raw.map operand) (fields.map ConcreteValue.word32).toArray ∧
    ∀ (i : Nat) v, xs[i]? = some v → ∃ w, fields.toArray[i]? = some w ∧ SpecObjectRel m w v := by
  obtain ⟨args, loads, vals⟩ := read.arguments mapped
  have len : xs.size = raw.size := by simpa using (loads.1.trans vals.1).symm
  have words (i : Nat) (j : i < args.size) (k : i < xs.size) :=
    word_of_related (vals.2 i j k) (objects _ (Array.getElem_mem k))
  have eq : args = (xs.map (wordOf m)).map ConcreteValue.word32 := by
    apply Array.ext
    · simpa using vals.1
    intro i j k
    have ix : i < xs.size := by simpa using k
    simpa using (words i j ix).1
  refine ⟨len, by simp [len], ?_, ?_⟩
  · rw [eq] at loads
    simpa only [← Array.toList_map, Array.toArray_toList] using loads
  · intro i v found
    obtain ⟨ix, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    exact ⟨_, by simp [ix], (words i (by rw [vals.1]; exact ix) ix).2⟩

/-- A checked constructor step supplies its complete operand segment,
the actual runtime call and the related field words. The only dynamic
environment premise is correspondence for locals read by this let. -/
theorem constructor_operands {entry : Name} {input : SourceInput} {n : Nat}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod policy oracle (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (ctor : decl.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod policy oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (read : ReadsLocals m sc locals raw) :
    ∃ (xs : Array (Spec.Value .bits32)) (fields : List Word32) (kinds : Array AbiKind) (result : AbiKind),
      Spec.layoutFits .bits32 .leanC info = true ∧ raw.size = info.size ∧
      xs.size = info.size ∧ fields.length = info.size ∧ fields.length = kinds.size ∧
      code = (raw.map operand).toList ++ [.call (.runtime (.allocCtor info kinds result))] ∧
      TraceRel (Loads locals) (raw.map operand) (fields.map ConcreteValue.word32).toArray ∧
      (∀ (i : Nat) v, xs[i]? = some v → ∃ w, fields.toArray[i]? = some w ∧ SpecObjectRel m w v) ∧
      let alloc := Spec.alloc st.rt.heap (.ctor (newCtor info xs))
      next = { st with rt.heap := alloc.1
                       control := .code {sc with env := (decl.fvarId, alloc.2) :: sc.env} tail } := by
  obtain ⟨_, _, _, valid, _⟩ := Spec.wide_preservation accepted.1 entryArgs initial admissible policy
  have own := valid.owned (n + 1) next (by rw [Spec.atTime, reached]; exact step)
  obtain ⟨xs, fits, arity, mapped, state⟩ := step_constructor ctor ref ctrl step
  have objects := constructor_fields (st := st) (xs := xs) (info := info) own (by rw [state])
  obtain ⟨size, len, loads, words⟩ := read.fields mapped objects
  obtain ⟨kinds, result, emitted, count⟩ := compiled_constructor ctor compiled
  exact ⟨xs, _, kinds, result, fits, arity, size.trans arity, len.trans arity,
    len.trans count.symm, emitted, loads, words, state⟩

end Fir.Wasm.Concrete.SpecHeap
