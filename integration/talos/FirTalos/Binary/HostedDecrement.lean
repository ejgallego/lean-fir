module

public import FirTalos.Binary.ReleaseRecursion
public import FirTalos.Binary.HelperStays
import all Fir.Wasm.Emit.ResidentRelease

/-!
# The decrement in the linked module

`operation_decrement_linked` closes the two assumptions of `release_linked`: the
code for closures is proved for any descriptor table (`closureCode`), and the
functions around the recursion are the emitted ones (`installed`). On every call
that the guard of the hosted model accepts, the emitted wrapper has the same
effect as the hosted decrement, for every kind of object.

One fact about linking stays a premise, `table`: the module was built with the
descriptor table that the hosts use. The checker allows only decrements by 1.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentRelease Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentAllocator (recycleName recycleFunction)
open private decrementOnceCall checkedDecrementCalls from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (objectParam checkParam addressLocal captureCountLocal
  descriptorLocal decrementWrapper)

/-! ## The code for closures -/

/-- One test for each descriptor. The branch releases the captured values and then the block. -/
def closureProgram (self recycle : Nat) : List (Array Fir.Wasm.AbiKind) → Nat → Program
  | [], _ => [.unreachable]
  | kinds :: rest, first =>
    [.localGet descriptorIndex, .const (UInt32.ofNat first), .eq,
      .iff 0 0 [.localGet captureCountIndex, .const (UInt32.ofNat kinds.size), .eq,
          .iff 0 0 (releaseChildrenProgramAt captureSlotBytes self (closureOwnedCaptureIndices 0 kinds.toList) ++ recycleEnd recycle)
            [.unreachable]]
        (closureProgram self recycle rest (first + 1))]

variable {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {self release recycle : Nat}

theorem captures_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (labels : FirTalos.LabelContext) (indices : List Nat) :
    FirTalos.instructions sm f labels (indices.flatMap releaseCaptureChild) =
      .ok (releaseChildrenProgramAt captureSlotBytes self indices) := by
  induction indices with
  | nil => simp [releaseChildrenProgramAt, FirTalos.instructions, pure, Except.pure]
  | cons i indices ih =>
    rw [List.flatMap_cons, FirTalos.Correctness.instructions_append, ih]
    simp [releaseCaptureChild, releaseChildrenProgramAt, releaseChildProgramAt, FirTalos.instructions, FirTalos.instruction, at_.x2, own,
      Fir.Wasm.Emit.ResidentRelease.u32, addressIndex, Bind.bind, Except.bind, pure, Except.pure]

theorem trap_adapted (labels : FirTalos.LabelContext) : FirTalos.instructions sm f labels [.unreachable] = .ok [.unreachable] := by
  simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]

theorem closure_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle) :
    ∀ (table : List (Array Fir.Wasm.AbiKind)) (first : Nat) (source : List Fir.Wasm.Instruction),
      descriptorReleaseBody true table first = .ok source →
      ∀ labels, FirTalos.instructions sm f labels source = .ok (closureProgram self recycle table first)
  | [], first, source, made, labels => by cases made; exact trap_adapted labels
  | kinds :: rest, first, source, made, labels => by
    unfold descriptorReleaseBody at made
    simp only [checkedWord, Fir.Wasm.Emit.ResidentRelease.u32, bind, Except.bind, pure, Except.pure] at made
    split at made
    · cases made
    next word is =>
    split at is
    swap
    · cases is
    cases is
    split at made
    · cases made
    next word is =>
    split at is
    swap
    · cases is
    cases is
    split at made
    · cases made
    next inner is =>
    cases made
    have inner := closure_adapted at_ own two rest (first + 1) _ is
    refine dispatch_adapted labels at_.x6 (fun labels => dispatch_adapted labels at_.x5 (fun labels => ?_) trap_adapted) inner
    rw [FirTalos.Correctness.instructions_append, end_adapted at_ two]
    have fields : descriptorOwnedFields kinds = (closureOwnedCaptureIndices 0 kinds.toList).flatMap releaseCaptureChild :=
      descriptorOwnedFieldsFrom_eq kinds.toList 0
    rw [fields, captures_adapted at_ own]
    rfl

theorem owned_all : ∀ (kinds : List Fir.Wasm.AbiKind) (first : Nat), (∀ k ∈ kinds, k.isObjectField = true) →
    closureOwnedCaptureIndices first kinds = List.range' first kinds.length
  | [], _, _ => rfl
  | k :: kinds, first, all => by
    simp only [closureOwnedCaptureIndices, all k (List.mem_cons_self ..), ite_true, List.length_cons, List.range'_succ]
    rw [owned_all kinds (first + 1) fun k mem => all k (List.mem_cons_of_mem _ mem)]

theorem closure_runs {n : Wasm.Module} {b b₁ b₂ : Store Unit} {object check flags refCount kind marker count captured : UInt32}
    {kinds : Array Fir.Wasm.AbiKind} (all : ∀ k ∈ kinds, k.isObjectField = true) (size : captured.toNat = kinds.size)
    (runs : ReleaseChildrenRunAt captureSlotBytes {} n self object (List.range kinds.size) b b₁)
    (last : TerminatesWith {} n recycle b₁ [.i32 object] fun final out => final = b₂ ∧ out = []) :
    ∀ (table : List (Array Fir.Wasm.AbiKind)) (first i : Nat) (Q : Assertion Unit), table[i]? = some kinds →
      first + table.length ≤ UInt32.size → Q (.Return b₂ []) →
      wp n (closureProgram self recycle table first) Q b
        (ownedEntry object check flags (UInt32.ofNat (first + i)) refCount kind marker count captured) {}
  | [], _, _, _, found, _, _ => by simp at found
  | head :: rest, first, i, Q, found, fits, done => by
    have first_ (l : List Value) : ({ ownedEntry object check flags (UInt32.ofNat (first + i)) refCount kind marker count captured with
        values := l } : Locals).get descriptorIndex = some (.i32 (UInt32.ofNat (first + i))) := rfl
    have second (l : List Value) : ({ ownedEntry object check flags (UInt32.ofNat (first + i)) refCount kind marker count captured with
        values := l } : Locals).get captureCountIndex = some (.i32 captured) := rfl
    have lt := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_cons] at fits lt
    unfold closureProgram
    simp only [Wasm.wp_localGet_cons, first_, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    cases i with
    | zero =>
      cases found
      rw [Nat.add_zero, ite_eq_left (c := UInt32.ofNat first = UInt32.ofNat first) rfl, ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, second, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (c := captured = _) (by rw [← size, UInt32.ofNat_toNat]), ite_eq_left (by decide)]
      refine ReleaseChildrenRunAt.wp (final := b₁) ?_ (wp_recycleEnd rfl rfl last done)
      rw [owned_all _ _ (by simpa using all), ← List.range_eq_range']
      simpa using runs
    | succ i =>
      have ne : UInt32.ofNat (first + (i + 1)) ≠ UInt32.ofNat first := by
        intro same
        have := congrArg UInt32.toNat same
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this
        omega
      rw [ite_eq_right (c := _ = _) ne, ite_eq_right (by decide)]
      have next := closure_runs (check := check) (flags := flags) (refCount := refCount) (kind := kind) (marker := marker) (count := count) all size runs last rest (first + 1) i (TerminalPost Q) found (by omega) done
      rw [show first + 1 + i = first + (i + 1) by omega] at next
      refine wp.conseq ?_ next
      intro c at_
      cases c <;> first | exact at_ | exact at_.elim

theorem closureCode {n : Wasm.Module} {descriptors : Array (Array Fir.Wasm.AbiKind)} (fits : descriptors.size ≤ UInt32.size) :
    ClosureCode descriptors n self recycle (closureProgram self recycle descriptors.toList 0) := by
  intro Q b b₁ b₂ object check flags descriptor refCount kind marker count captured kinds found size all runs last done
  have at_ : descriptors.toList[descriptor.toNat]? = some kinds := by simpa [ClosureDescriptorTable.lookup?] using found
  have := closure_runs (check := check) (flags := flags) (refCount := refCount) (kind := kind) (marker := marker) (count := count)
    all size runs last descriptors.toList 0 descriptor.toNat Q at_ (by simpa using fits) done
  simpa using this

/-! ## The functions around the recursion -/

mutual
theorem adapted_find {d e : Fir.Wasm.Function}
    (find : ∀ v, FirTalos.findFVar? (e.params.toList ++ e.locals.toList) v = FirTalos.findFVar? (d.params.toList ++ d.locals.toList) v) :
    ∀ (p : List Fir.Wasm.Instruction) (L : FirTalos.LabelContext), FirTalos.instructions sm e L p = FirTalos.instructions sm d L p
  | [], _ => by rw [FirTalos.instructions, FirTalos.instructions]
  | i :: p, L => by rw [FirTalos.instructions, FirTalos.instructions, adaptedOne_find find i L, adapted_find find p L]
termination_by p => sizeOf p
theorem adaptedOne_find {d e : Fir.Wasm.Function}
    (find : ∀ v, FirTalos.findFVar? (e.params.toList ++ e.locals.toList) v = FirTalos.findFVar? (d.params.toList ++ d.locals.toList) v) :
    ∀ (i : Fir.Wasm.Instruction) (L : FirTalos.LabelContext), FirTalos.instruction sm e L i = FirTalos.instruction sm d L i
  | i, L => by
    cases i with
    | block l b => rw [FirTalos.instruction, FirTalos.instruction, adapted_find find b]
    | loop l b => rw [FirTalos.instruction, FirTalos.instruction, adapted_find find b]
    | ifElse a b => rw [FirTalos.instruction, FirTalos.instruction, adapted_find find a, adapted_find find b]
    | _ => simp only [FirTalos.instruction, find]
termination_by i => sizeOf i
end

/-- The adapter sees only the names of the locals. -/
theorem adapted_same {d e : Fir.Wasm.Function} (same : FirTalos.Binary.HelperStays.Same d e) :
    ∀ (p : List Fir.Wasm.Instruction) (L : FirTalos.LabelContext), FirTalos.instructions sm e L p = FirTalos.instructions sm d L p := by
  have find : ∀ v, FirTalos.findFVar? (e.params.toList ++ e.locals.toList) v = FirTalos.findFVar? (d.params.toList ++ d.locals.toList) v := by
    have core : ∀ (xs ys : List (Lean.FVarId × Fir.Wasm.AbiKind)) (v : Lean.FVarId), xs.map (·.1) = ys.map (·.1) →
        FirTalos.findFVar? xs v = FirTalos.findFVar? ys v := by
      intro xs
      induction xs with
      | nil => intro ys v h; cases ys with | nil => rfl | cons => cases h
      | cons x xs ih =>
        intro ys v h
        cases ys with
        | nil => cases h
        | cons y ys =>
          rw [List.map_cons, List.map_cons] at h
          injection h with h t
          obtain ⟨x, _⟩ := x; obtain ⟨y, _⟩ := y
          dsimp only at h; subst h
          simp only [FirTalos.findFVar?, ih ys v t]
    intro v
    have names : e.locals.toList.map (·.1) = d.locals.toList.map (·.1) := by
      have := congrArg (List.map Prod.fst) same.locals
      simpa [Linker.slots, Function.comp_def] using this
    exact core _ _ v (by rw [List.map_append, List.map_append, same.params, names])
  exact adapted_find find

theorem installed {n : Wasm.Module} {g : Nat} {descriptors : Array (Array Fir.Wasm.AbiKind)} {d df : Fir.Wasm.Function} {gf rf cf : Function}
    (closed : n.imports = []) (made : decrementOnceFunction descriptors true = .ok d) (same : FirTalos.Binary.HelperStays.Same d df)
    (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (adapted : FirTalos.function sm df = .ok gf) (found : n.funcs[self]? = some gf)
    (releaseAdapted : FirTalos.function sm releaseHeaderFunction = .ok rf) (releaseFound : n.funcs[release]? = some rf)
    (recycleAdapted : FirTalos.function sm (recycleFunction g) = .ok cf) (recycleFound : n.funcs[recycle]? = some cf) :
    Installed n self release recycle g (closureProgram self recycle descriptors.toList 0) where
  enter {b b' w check} body := by
    have shape : gf.params = [.i32, .i32] ∧ gf.locals = List.replicate 10 .i32 ∧ gf.results = [] := by
      obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
      have kinds : df.locals.toList.map (fun x : Lean.FVarId × Fir.Wasm.AbiKind => FirTalos.abiKind x.2) = d.locals.toList.map (fun x : Lean.FVarId × Fir.Wasm.AbiKind => FirTalos.abiKind x.2) := by
        have := congrArg (List.map fun x : Lean.FVarId × Fir.Wasm.ValueType => FirTalos.valueType x.2) same.locals
        simpa [Linker.slots, Function.comp_def, FirTalos.abiKind] using this
      rw [same.params] at paramsEq
      rw [same.results] at resultsEq
      replace localsEq := localsEq.trans kinds
      unfold decrementOnceFunction at made
      split at made
      · cases made
      simp only [bind, Except.bind] at made
      split at made <;> cases made
      exact ⟨paramsEq, localsEq, resultsEq⟩
    obtain ⟨source, closures⟩ : ∃ source, descriptorReleaseBody true descriptors.toList 0 = .ok source := by
      cases c : descriptorReleaseBody true descriptors.toList 0 with
      | ok source => exact ⟨source, rfl⟩
      | error e =>
        unfold decrementOnceFunction at made
        split at made
        · cases made
        simp only [decrementOnceBody, alignedReleaseBody, liveReleaseBody, ordinaryReleaseBody, lastReferenceReleaseBody, ownedReleaseBody,
          c, bind, Except.bind] at made
        cases made
    have code := ResidentPrimitives.adaptedFunction_body_of_exact adapted
      ((adapted_same same _ _).trans <| same.body ▸ decrementOnce_adapted made own one two closures (closure_adapted (localsAt made) own two _ _ _ closures))
    obtain ⟨params, locals_, results⟩ := shape
    refine FirTalos.Correctness.terminatesWith_of_wp_body_at (by rw [closed]; rfl) (by rw [closed]; exact found) ?_
    rw [code]
    refine wp.conseq ?_ (FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (Q := fun c => c = .Return b' []) (by simp) (by
      have := body (fun c => c = .Return b' []) rfl
      simpa [Function.numParams, Function.toLocals, params, locals_, decrementEntry, ValueType.zero] using this))
    rintro _ rfl
    simp [FirTalos.Correctness.FunctionBodyPost, results, Function.numParams, params]
  header inside := releaseHeader_runs releaseAdapted closed releaseFound inside
  recycler here lists dead apart :=
    (recycle_push (env := {}) recycleAdapted (by rw [closed]; rfl) (by rw [closed]; exact recycleFound) here lists dead apart).2

/-! ## The wrapper -/

def wrapperProgram (self : Nat) (check : Bool) : Program :=
  if check then [.localGet 0, .eqz, .localGet 0, .const 1, .and, .or, .iff 0 0 [] [.localGet 0, .const 1, .call self], .ret]
  else [.localGet 0, .const 0, .call self, .ret]

theorem wrapper_adapted {ordinal : Nat} {check : Bool} (made : decrementWrapper ordinal 1 check = .ok f)
    (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self) :
    f.params.toList = [(objectParam, .tobject)] ∧ f.locals = #[] ∧ f.results = #[] ∧
      FirTalos.instructions sm f [] f.body = .ok (wrapperProgram self check) := by
  have x : FirTalos.findFVar? [(objectParam, Fir.Wasm.AbiKind.tobject)] objectParam = some 0 := by simp [FirTalos.findFVar?]
  unfold decrementWrapper at made
  simp only [checkedWord, show 1 < UInt32.size from by decide, ite_true, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at made
  subst made
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases check <;> simp [wrapperProgram, checkedDecrementCalls, decrementOnceCall, FirTalos.instructions, FirTalos.instruction, x, own,
    Bind.bind, Except.bind, pure, Except.pure]

theorem wrapper_runs {n : Wasm.Module} {b b' : Store Unit} {ordinal i : Nat} {check : Bool} {gf : Function} {w : UInt32} {tail : List Value}
    (made : decrementWrapper ordinal 1 check = .ok f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (adapted : FirTalos.function sm f = .ok gf) (closed : n.imports = []) (found : n.funcs[i]? = some gf)
    (body : ∀ Q : Assertion Unit, Q (.Return b' []) → wp n (wrapperProgram self check) Q b ⟨[.i32 w], [], []⟩ {}) :
    TerminatesWith {} n i b (.i32 w :: tail) fun final out => out = tail ∧ final = b' := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  obtain ⟨p, l, r, code⟩ := wrapper_adapted made own
  have code := ResidentPrimitives.adaptedFunction_body_of_exact adapted code
  have params : gf.params.length = 1 := by rw [paramsEq, p]; rfl
  have locals_ : gf.locals.map ValueType.zero = [] := by rw [localsEq, l]; rfl
  have results : gf.results.length = 0 := by rw [resultsEq, r]; rfl
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at (by rw [closed]; rfl) (by rw [closed]; exact found) ?_
  rw [code]
  simp only [Function.numParams, params, Function.toLocals, locals_, List.take_succ_cons, List.take_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append]
  refine wp.conseq ?_ (FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (Q := fun c => c = .Return b' []) (by simp) (body _ rfl))
  rintro _ rfl
  simp only [FirTalos.Correctness.FunctionBodyPost, results, Function.numParams, params, List.take_zero, List.nil_append,
    List.drop_succ_cons, List.drop_zero]
  trivial

/-- Values without a count return at once. -/
theorem wp_wrapper_skip {n : Wasm.Module} {b : Store Unit} {w : UInt32} {Q : Assertion Unit} (none_ : w = 0 ∨ 1 &&& w ≠ 0)
    (done : Q (.Return b [])) : wp n (wrapperProgram self true) Q b ⟨[.i32 w], [], []⟩ {} := by
  have get (l : List Value) : (⟨[.i32 w], [], l⟩ : Locals).get 0 = some (.i32 w) := rfl
  simp only [wrapperProgram, ite_true, Wasm.wp_localGet_cons, get, Wasm.wp_eqz_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by
    rcases none_ with rfl | odd
    · decide
    · intro zero; exact odd (UInt32.or_eq_zero_iff.mp zero).2)]
  simp only [Wasm.wp_nil]
  simpa using done

theorem wp_wrapper_call {n : Wasm.Module} {b b' : Store Unit} {w : UInt32} {check : Bool} {Q : Assertion Unit} (nonzero : w ≠ 0)
    (even : 1 &&& w = 0) (run : TerminatesWith {} n self b [.i32 (checkWord check), .i32 w] fun final out => final = b' ∧ out = [])
    (done : Q (.Return b' [])) : wp n (wrapperProgram self check) Q b ⟨[.i32 w], [], []⟩ {} := by
  have get (l : List Value) : (⟨[.i32 w], [], l⟩ : Locals).get 0 = some (.i32 w) := rfl
  cases check with
  | false =>
    simp only [wrapperProgram, Bool.false_eq_true, ite_false, Wasm.wp_localGet_cons, get, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw run
    rintro _ _ ⟨rfl, rfl⟩
    rw [Wasm.wp_ret_cons]
    exact done
  | true =>
    simp only [wrapperProgram, ite_true, Wasm.wp_localGet_cons, get, Wasm.wp_eqz_cons, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_or_cons]
    apply Wasm.wp_iff_cons rfl
    rw [even, ite_eq_right (c := w = 0) nonzero, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw run
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_nil]
    simpa using done

theorem tagged_odd {p : Nat} {small : p ≤ WordSize.bits32.maxTaggedPayload} :
    (1 : UInt32) &&& UInt32.ofNat (Word32.encodeImmediate p small).value ≠ 0 := by
  have odd : (Word32.encodeImmediate p small).value % 2 = 1 := by simp [Word32.encodeImmediate]
  intro zero
  have := congrArg UInt32.toNat zero
  rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using (Word32.encodeImmediate p small).isLt), Nat.and_comm] at this
  have mask : (Word32.encodeImmediate p small).value &&& (1 : UInt32).toNat = _ := Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [mask] at this
  simp at this
  omega

theorem heap_word {w : Word32} (class_ : w.classify = .heap) :
    UInt32.ofNat w.value ≠ 0 ∧ (1 : UInt32) &&& UInt32.ofNat w.value = 0 := by
  have shape : w.value ≠ 0 ∧ w.value % 2 ≠ 1 := by
    unfold Word32.classify at class_
    split at class_ <;> try cases class_
    split at class_ <;> try cases class_
    exact ⟨by assumption, by assumption⟩
  have word : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
  refine ⟨fun zero => shape.1 (by rw [← word, zero]; rfl), ?_⟩
  apply UInt32.toNat_inj.mp
  rw [UInt32.and_comm, UInt32.toNat_and, word]
  exact (Nat.and_two_pow_sub_one_eq_mod w.value 1).trans (by simp; omega)

/-! ## The operation -/

variable {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k i start g : Nat} {imp : ImportDecl} {gf : Function}

/-- The decrement in the linked module does what the hosted decrement does. The checker allows only the amount 1.
`table` says that the linked module was built with the descriptor table that the hosts use. -/
theorem operation_decrement_linked {ordinal : Nat} {check : Bool} {known : Option Nat} {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (writing : Writing R ends start g)
    (table : ∀ {a b}, R a b → a.host.closureDescriptors = descriptors) (closed : n.imports = []) (emitted : Emitted n)
    (wrapper : decrementWrapper ordinal 1 check = .ok f) (wrapperAdapted : FirTalos.function sm f = .ok gf) (found : n.funcs[i]? = some gf)
    (small : descriptors.size ≤ UInt32.size)
    (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (functions : Installed n self release recycle g (closureProgram self recycle descriptors.toList 0))
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.dec 1 check known)
      { decrementFn 1 check known with invoke := decrementReuse 1 check })) :
    Operation m n env R view full ends z k [.call i] := by
  have main {a : Store Host} {b : Store Unit} {args : List Value} (rel : R a b) (ok : Justified (.dec 1 check known) a args) :
      ∃ (w : Word32) (r' : MemoryState × ReleasedBlockIndex) (mem' : Mem), args = [objectArg w] ∧ decrementReuse 1 check a [objectArg w] = .Return [] (setHeap a r'.1 r'.2) ∧
        StoreView start g (setHeap a r'.1 r'.2) { b with mem := mem' } ∧
        NoAlloc start a.host.runtime.heap { r'.1 with released := r'.2 } b.mem mem' ∧
        ∀ Q : Assertion Unit, Q (.Return { b with mem := mem' } []) →
          wp n (wrapperProgram self check) Q b ⟨[.i32 (UInt32.ofNat w.value)], [], []⟩ {} := by
    obtain ⟨tables, h, am, mem, descs, w, v, h', rfl, val, step⟩ := ok
    have same : tables.descriptors = descriptors := descs.symm.trans (table rel)
    obtain ⟨checks, step⟩ := spec_release_decompose step
    have view₀ : StoreView start g (setHeap a a.host.runtime.heap a.host.runtime.heap.released) b := by
      have cleared := writing.store (writing.clear rel)
      exact cleared
    have host_ {r' : MemoryState × ReleasedBlockIndex}
        (ok : releaseFuel tables.descriptors (a.host.runtime.heap.heapCursor / headerBytes + 1)
          (a.host.runtime.heap, a.host.runtime.heap.released) w check = .ok r') :
        decrementReuse 1 check a [objectArg w] = .Return [] (setHeap a r'.1 r'.2) := by
      rw [← descs] at ok
      simp only [decrementReuse, objectArg, releaseStep, releaseMany, releaseOnce, clearFailure, Word32.ofUInt32_ofNat_value,
        List.replicate_succ, List.replicate_zero, List.foldlM_cons, List.foldlM_nil, ok, bind, Except.bind, pure, Except.pure]
      rfl
    cases val with
    | erased =>
      have chk := checks (.inl rfl); subst chk
      refine ⟨_, (a.host.runtime.heap, a.host.runtime.heap.released), b.mem, rfl, host_ ?_, view₀, ⟨rfl, rfl, fun _ => .inl, .refl⟩, fun Q done => wp_wrapper_skip (.inl rfl) done⟩
      simp only [releaseFuel, decrementReferenceOnceFuel, Word32.classify_zero]; rfl
    | tagged p small_ =>
      have chk := checks (.inr ⟨p, small_, rfl⟩); subst chk
      refine ⟨_, (a.host.runtime.heap, a.host.runtime.heap.released), b.mem, rfl, host_ ?_, view₀, ⟨rfl, rfl, fun _ => .inl, .refl⟩, fun Q done => wp_wrapper_skip (.inr ?_) done⟩
      · simp only [releaseFuel, decrementReferenceOnceFuel, classify_encodeImmediate_bits32]; rfl
      · exact tagged_odd
    | heap l _ map class_ =>
      obtain ⟨r', mem', ok, near, _, state, keeps, run⟩ := release_linked (held := []) (tables := tables)
        (r := (a.host.runtime.heap, a.host.runtime.heap.released)) functions (by rw [same]; exact closureCode small) writing.base h.size (by simp) ⟨mem.1, mem.2, view₀⟩ (.heap l w map class_) (Nat.le_trans mem.1.liveCount_le_fuel (Nat.le_succ _)) checks step
      exact ⟨w, r', mem', rfl, host_ ok, state.view, ⟨near.size, near.cursor, near.blocks, keeps⟩, fun Q done => wp_wrapper_call (heap_word class_).1 (heap_word class_).2 run done⟩
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    left
    obtain ⟨ok, raw⟩ := strict_return ran
    obtain ⟨w, r', mem', rfl, invoked, after, quiet, body⟩ := main rel ok
    change decrementReuse 1 check a [objectArg w] = .Return vs a' at raw
    rw [invoked] at raw
    injection raw with e₁ e₂
    subst e₁ e₂
    obtain ⟨N, runs⟩ := wrapper_runs (tail := tail) wrapper own wrapperAdapted closed found body
    refine ⟨N, fun fuel le => ?_⟩
    obtain ⟨out, final, ran, rfl, rfl⟩ := runs fuel le
    exact ⟨_, _, ran, by simp, writing.replace (s' := { r'.1 with released := r'.2 }) rel quiet after⟩
  · intro a a' b args tail msg rel ran ended
    rcases strict_trap ran with rfl | ⟨ok, raw⟩
    · exact absurd ended (writing.refusal _)
    obtain ⟨w, r', mem', rfl, invoked, _⟩ := main rel ok
    change decrementReuse 1 check a [objectArg w] = .Trap a' msg at raw
    rw [invoked] at raw
    cases raw

end FirTalos.Linking
