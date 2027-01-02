module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedApplyStep
public import FirTalos.HostedLocalKinds
import all FirTalos.HostedContinuation
import all FirTalos.HostedEntry
import all FirTalos.HostedDirectCallContract
import all FirTalos.HostedGeneralSimulation
import all FirTalos.HostedGeneralClosureCall

/-!
# The apply functions in the general simulation

Two steps of `SimStateRel` that go through the functions `apply_n`.

- `general_step_apply_return`: a function returns that a site or a row of an
  apply function has called. With a forwarding frame the result goes to the
  site. With a pending frame the source applies the result to the arguments
  that are left, and the row calls the next apply function.
- `general_step_fallback`: `let d := x raw` at a site that has no row for the
  closure. The site calls `apply_n`. The closure can take too few arguments,
  enough or too many, so this is also the step for too many arguments.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private split_program from FirTalos.HostedContinuation
open private bind_success from FirTalos.HostedEntry
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract
open private binderNamesUnique_let_step from FirTalos.HostedGeneralSimulation
open private mapM_at args_kind from FirTalos.HostedGeneralClosureCall

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-! ## Returning -/

/-- **Returning into the frames of an application.** -/
theorem general_step_apply_return {targets : Array Spec.Decl}
    (known : ApplyModule mod entry art tables hosts caches closureCands CustomFrame reuse targets)
    {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g true lax)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {x : FVarId} (hBody : st.body = .return x)
    (frame : ApplyFrame mod art caches closureCands (GeneralFrameStackRel mod art caches closureCands CustomFrame)
      st.sFrames st.restWasm st.am st.retKind) : Nonempty (GeneralStepOutcome st) := by
  have around := st.around
  generalize sfEq : st.sFrames = sf at frame
  generalize wfEq : st.restWasm = wf at frame
  generalize amEq : st.am = am at frame
  generalize kEq : st.retKind = k at frame
  cases frame with
  | result frame =>
    rcases frame.passable with direct | passes
    · subst sfEq wfEq amEq kEq
      exact general_step_closure_return (CustomFrame := CustomFrame) preserved known.mono st hBody direct
    · rcases return_value preserved st hBody (kEq ▸ passes) (wfEq ▸ frame.top) with
        fault | ⟨v, w, time, later, kind, val, source, back⟩
      · exact ⟨.sourceFault (st.n + 1) st.rt.trace fault rfl .here⟩
      · rw [sfEq] at source
        rw [wfEq] at back
        rw [amEq] at val around
        rw [kEq] at kind
        exact finish_result (CustomFrame := CustomFrame) known.mono st frame rfl around kind (Nat.le_succ _)
          (Nat.le_of_lt later) val source back
  | @pending sf wf _ _ n taken callee ls outer extra fields depth slots passes more count loads values called below =>
    rcases return_value preserved st hBody (kEq ▸ passes) (wfEq ▸ ⟨_, _, _, rfl⟩) with
      fault | ⟨v, w, time, later, kind, val, source, back⟩
    · exact ⟨.sourceFault (st.n + 1) st.rt.trace fault rfl .here⟩
    rw [sfEq] at source
    rw [wfEq] at back
    rw [amEq] at val around
    rw [kEq] at kind
    -- the source applies the result
    have next : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt)
        (st.n + 2) = .inr ⟨.apply v extra, sf, st.rt⟩ := by
      rw [Spec.atTime, source]; rfl
    -- the row stores the result and loads the arguments
    obtain ⟨_, _, _, eq, at_⟩ := back
    cases eq
    obtain ⟨out, time', w', le, empty, slots', load, keep, val', _, at'⟩ := store_result slots passes kind val at_
    have fieldCount : fields.length = n - taken := by
      have := values.1
      simp only [List.size_toArray, List.length_map] at this
      omega
    have all : List.Forall₂ (LoadsWord out)
        (.localGet (n + 1) :: (List.range (n - taken)).map fun i => .localGet (taken + i + 1)) (w' :: fields) := by
      refine .cons (.inr ⟨_, rfl, load⟩) (List.forall₂_iff_get.mpr ⟨by simp [fieldCount], fun i left right => ?_⟩)
      have lt : i < n - taken := by simpa using left
      refine .inr ⟨taken + i + 1, by simp, ?_⟩
      rw [keep _ (by omega)]
      exact loads i _ (List.getElem?_eq_getElem right)
    have atCall := load_words all [] time' (rest := [.call callee, .localSet (n + 1)]) (by
      rw [show ({ out with values := [] } : Wasm.Locals) = out by rw [← empty]]
      simpa [excessProg] using at')
    rw [List.append_nil] at atCall
    exact apply_step (CustomFrame := CustomFrame) (ls := out) (fields := fields) (rest := [.localSet (n + 1)]) known
      preserved st rfl rfl rfl around
      (.forward (k := .tobject) (ls := { out with values := (fieldValues (w' :: fields)).reverse }) depth slots'
        (.inr rfl) below) val' values (by omega) (by omega) next (by rw [count]; exact called) atCall

/-! ## A site without a row -/

/-- The code of the arguments in the call of an apply function. -/
def fallbackArguments (ac : List Instruction) (aks : Array AbiKind) : List Instruction :=
  (ac.zip aks.toList).map fun (instruction, kind) => if kind == .erased then .i32Const .tobject 0 else instruction

private theorem load_flow {ctx : CheckContext} {s : OperandStack} {i : Instruction} {flow : Flow}
    (shape : (∃ k c, i = .i32Const k c) ∨ ∃ y, i = .localGet y)
    (ok : checkInstruction ctx (some s) i = .ok flow) : ∃ k, flow.fallthrough = some (s ++ [k]) := by
  rcases shape with ⟨k, c, rfl⟩ | ⟨y, rfl⟩
  · simp only [checkInstruction] at ok
    split at ok
    · cases ok; exact ⟨_, rfl⟩
    · cases ok
  · rw [symbolicValidatorLocalGet] at ok
    split at ok
    · cases ok
    · cases ok; exact ⟨_, rfl⟩

private theorem loads_flow {ctx : CheckContext} : ∀ (code : List Instruction)
    (_ : ∀ i ∈ code, (∃ k c, i = .i32Const k c) ∨ ∃ y, i = .localGet y) (s : OperandStack) (flow : Flow),
    checkInstructions ctx (some s) code = .ok flow →
    ∃ t, flow.fallthrough = some t ∧ t.length = s.length + code.length := by
  intro code
  induction code with
  | nil =>
    intro _ s flow ok
    simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at ok
    subst flow
    exact ⟨s, rfl, rfl⟩
  | cons i code ih =>
    intro shaped s flow ok
    obtain ⟨f1, f2, first, rest, rfl⟩ := checkInstructions_cons_ok ok
    obtain ⟨k, eq⟩ := load_flow (shaped i (by simp)) first
    rw [eq] at rest
    obtain ⟨t, reach, count⟩ := ih (fun j mem => shaped j (by simp [mem])) _ _ rest
    exact ⟨t, reach, by rw [count]; simp; omega⟩

theorem fallbackArguments_shape {raw : Array Spec.Arg} {ac : List Instruction} {aks : Array AbiKind}
    {ctx : Fir.Wasm.Context} (compiled : compileArgs ctx raw = .ok (ac, aks)) :
    (fallbackArguments ac aks).length = aks.size ∧
      ∀ i ∈ fallbackArguments ac aks, (∃ k c, i = .i32Const k c) ∨ ∃ y, i = .localGet y := by
  obtain ⟨code, count⟩ := Fir.Wasm.Concrete.SpecHeap.compileArgs_shape compiled
  constructor
  · simp [fallbackArguments, code, count]
  · intro i mem
    obtain ⟨⟨j, k⟩, inZip, rfl⟩ := List.mem_map.mp mem
    dsimp only
    split
    · exact .inl ⟨_, _, rfl⟩
    · have := (List.of_mem_zip inZip).1
      rw [code, Array.toList_map] at this
      obtain ⟨arg, _, rfl⟩ := List.mem_map.mp this
      cases arg with
      | erased => exact .inl ⟨_, _, rfl⟩
      | fvar y => exact .inr ⟨y, rfl⟩
      | type _ h => nomatch h

/-- The call of the apply function leaves the empty stack, and its result fits the slot. -/
theorem fallback_flow {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : List LabelTarget}
    {raw : Array Spec.Arg} {ac : List Instruction} {aks : Array AbiKind} {ctx : Fir.Wasm.Context} {x y : FVarId}
    {sig : Signature} {flow : Flow} (compiled : compileArgs ctx raw = .ok (ac, aks))
    (known : (fnCheckContextWithLabels source fn labels).callSignature? (.declaration (applyName aks.size)) = some sig)
    (params : sig.params.size = aks.size + 1) (results : sig.results = #[.tobject])
    (ok : checkInstructions (fnCheckContextWithLabels source fn labels) (some [])
      ([.localGet x] ++ fallbackArguments ac aks ++ [.call (.declaration (applyName aks.size)), .localSet y]) = .ok flow) :
    flow.fallthrough = some [] ∧ ∃ ky, (fnCheckContextWithLabels source fn labels).localKind? y = some ky ∧
      AbiKind.leanCompatible .tobject ky = true := by
  obtain ⟨len, shaped⟩ := fallbackArguments_shape compiled
  have simple : ∀ i ∈ [.localGet x] ++ fallbackArguments ac aks, (∃ k c, i = .i32Const k c) ∨ ∃ y, i = .localGet y := by
    intro i mem
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_singleton] at mem; exact .inr ⟨x, mem⟩
    · exact shaped i mem
  refine ⟨?_, row_result (fun i mem => by rcases simple i mem with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> trivial) known results ok⟩
  rw [checkInstructions_append] at ok
  obtain ⟨f1, first, ok⟩ := bind_success ok
  obtain ⟨f2, second, eq⟩ := bind_success ok
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  subst flow
  obtain ⟨t, reach, count⟩ := loads_flow _ simple [] f1 first
  rw [reach, show ([.call (.declaration (applyName aks.size)), .localSet y] : List Instruction) =
    [.call (.declaration (applyName aks.size))] ++ [.localSet y] from rfl, checkInstructions_append] at second
  obtain ⟨f3, call, second⟩ := bind_success second
  obtain ⟨f4, set, eq⟩ := bind_success second
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  subst f2
  rw [(checkInstructions_call_exact_result_labels known results call).1] at set
  have zero : t.length - sig.params.size = 0 := by simp [len] at count; omega
  rw [zero, List.take_zero, List.nil_append] at set
  obtain ⟨f5, f6, one, done, rfl⟩ := checkInstructions_cons_ok set
  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at done
  subst f6
  dsimp only
  rw [symbolicValidatorLocalSet] at one
  split at one
  · cases one
  · obtain ⟨r, popped, eq⟩ := bind_success one
    cases eq
    simp only [Option.mapM, Functor.map, Except.map] at popped
    split at popped
    · cases popped
    · next stack pop =>
      cases popped
      unfold popKinds at pop
      split at pop
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at pop
      · simp only [bind, Except.bind, pure, Except.pure] at pop
        split at pop
        · cases pop; rfl
        · cases pop

private theorem slot_kind : ∀ {rows : LocalKinds} {x : FVarId} {i : Nat}, findFVar? rows x = some i →
    ∃ k, findLocalKind? rows x = some k := by
  intro rows
  induction rows with
  | nil => intro x i found; cases found
  | cons r rows ih =>
    intro x i found
    obtain ⟨y, k⟩ := r
    unfold findFVar? at found
    unfold findLocalKind?
    split
    · exact ⟨k, rfl⟩
    · next other =>
      rw [ite_eq_right other] at found
      obtain ⟨j, later, _⟩ := Option.map_eq_some_iff.mp found
      exact ih later

private theorem closureTargets_eq (ctx : Fir.Wasm.Context) :
    ctx.closureTargets = ctx.closureCandidates?.getD ctx.program.decls := by
  unfold Context.closureTargets
  cases ctx.closureCandidates? <;> rfl

/-- **The site needs an apply function** if the closure is one of its targets and it has no row for it. -/
theorem needs_apply {ctx : Fir.Wasm.Context} {d : LCNF.LetDecl .impure} {x : FVarId} {rk : AbiKind}
    {ac : List Instruction} {aks : Array AbiKind} {decl : Spec.Decl} {params : Array AbiKind} {k kx : AbiKind}
    {fixed : Nat} (some_ : aks.isEmpty = false) (fields : aks.all AbiKind.isObjectField = true)
    (result : rk.isObjectLike = true) (slot : findLocalKind? ctx.localKinds x = some kx) (closure : kx.isObjectLike = true)
    (inTargets : decl ∈ ctx.closureTargets) (kinds : declarationParameterKinds? ctx.program decl = some params)
    (pass : ∀ p ∈ params, Passable p) (lt : fixed < params.size)
    (resultKind : effectiveDeclarationResultKind? decl = some k) (passes : Passable k)
    (no : ∀ r ∈ kindRows ctx d x rk ac aks, r.1 ≠ rowTest x decl.name params.size fixed) :
    needsApply ctx d.fvarId x rk ac aks = true := by
  unfold needsApply
  simp only [some_, fields, result, slot, Option.any_some, closure, Bool.not_false, Bool.true_and]
  rw [Array.any_eq_true']
  refine ⟨decl, inTargets, ?_⟩
  simp only [kinds]
  rw [List.any_eq_true]
  refine ⟨fixed, List.mem_range.mpr lt, ?_⟩
  rw [applyCandidateAt_eq pass lt resultKind passes, Option.isSome_some, Bool.and_true, Option.isNone_iff_eq_none]
  cases made : compileClosureCandidateAt d.fvarId x rk ac aks decl params fixed with
  | none => rfl
  | some r =>
    refine (no r (List.mem_flatMap.mpr ⟨decl, Array.mem_toList_iff.mpr inTargets, ?_⟩) (candidate_shape made).1).elim
    have small : ¬ (fixed + aks.size > params.size) := by
      intro big
      unfold compileClosureCandidateAt at made
      simp [big] at made
    unfold compileClosureCandidatesForTarget
    simp only [kinds]
    rw [ite_eq_right (by simp only [some_, Bool.false_or, decide_eq_true_eq]; omega)]
    exact List.mem_filterMap.mpr ⟨fixed, List.mem_range.mpr (by omega), made⟩

/-- Emitting loads. -/
theorem loads_emitted {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext} {ls : Wasm.Locals}
    {l : List Instruction} {words : List Word32}
    (loads : List.Forall₂ (fun i w => (∃ k, i = .i32Const k 0 ∧ w = Word32.zero) ∨ ∃ y slot, i = .localGet y ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) y = some slot ∧ ls.get slot = some (objectArg w)) l words) :
    ∀ {code : Wasm.Program}, instructions source fn labels l = .ok code → List.Forall₂ (LoadsWord ls) code words := by
  induction loads with
  | nil =>
    intro code emit
    simp only [instructions, pure, Except.pure, Except.ok.injEq] at emit
    subst code; exact .nil
  | cons one _ ih =>
    intro code emit
    rw [← List.singleton_append] at emit
    obtain ⟨first, later, emitFirst, emitLater, rfl⟩ := split_program emit
    rcases one with ⟨k, rfl, rfl⟩ | ⟨y, slot, rfl, found, load⟩
    · simp only [instructions, instruction, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitFirst
      subst first
      exact .cons (.inl ⟨rfl, rfl⟩) (ih emitLater)
    · simp only [instructions, instruction, found, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitFirst
      subst first
      exact .cons (.inr ⟨_, rfl, load⟩) (ih emitLater)

/-- **The words that the site passes are the words of the arguments.** -/
theorem fallback_words {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {ls : Wasm.Locals} {am : AddrMap}
    {sc : Spec.Scope .bits32} {raw : Array Spec.Arg} {ac : List Instruction} {aks : Array AbiKind}
    {args : Array (Spec.Value .bits32)} (image : LocalImage am sc (fun _ => True) fn ls)
    (sound : KindSound ctx.localKinds sc) (compiled : compileArgs ctx raw = .ok (ac, aks))
    (mapped : raw.mapM sc.arg = .ok args) (objects : ∀ v ∈ args, v.matchesType .tobject = true) :
    ∃ words : List Word32, TraceRel (SpecValueRel am) (words.map ConcreteValue.word32).toArray args ∧
      List.Forall₂ (fun i w => (∃ k, i = .i32Const k 0 ∧ w = Word32.zero) ∨ ∃ y slot, i = .localGet y ∧
        findFVar? (fn.params.toList ++ fn.locals.toList) y = some slot ∧ ls.get slot = some (objectArg w))
        (fallbackArguments ac aks) words := by
  obtain ⟨fields, _, _, fieldCount, loads, values⟩ :=
    closureApplyArgumentWords compiled (image.arguments (fun _ _ => trivial)) mapped objects
  have kindCount := (Fir.Wasm.Concrete.SpecHeap.compileArgs_shape compiled).2
  have codeCount : ac.length = fields.length := by simpa using loads.1
  obtain ⟨argCount, argAt⟩ := mapM_at mapped
  refine ⟨(fields.zip aks.toList).map fun p => passedWord p.2 p.1, ⟨by simp [fieldCount, kindCount, argCount],
    fun i left right => ?_⟩, List.forall₂_iff_get.mpr ⟨by simp [fallbackArguments, codeCount], fun i left right => ?_⟩⟩
  · have inRaw : i < raw.size := by omega
    have rel := values.2 i (by simp; omega) right
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_zip, Array.getElem_toList] at rel ⊢
    unfold passedWord
    split
    · next gone =>
      have kind : aks[i]? = some .erased := by
        rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (by simpa using gone)
      obtain ⟨v, atV, read⟩ := argAt i _ (Array.getElem?_eq_getElem inRaw)
      have here : args[i] = v := by rw [Array.getElem?_eq_getElem right] at atV; exact Option.some.inj atV
      have empty : v = .erased := by
        rcases args_kind compiled (Array.getElem?_eq_getElem inRaw) kind with ⟨e, _⟩ | ⟨y, e, found⟩
        · rw [e] at read; exact (Except.ok.inj read).symm
        · rw [e] at read; exact sound read found
      rw [here, empty]
      exact .erased
    · exact rel
  · have inCode : i < ac.length := by simp [fallbackArguments] at left; omega
    have one := loads.2 i (by simpa using inCode) (by simp; omega)
    simp only [List.getElem_toArray, List.getElem_map] at one
    simp only [fallbackArguments, passedWord, List.get_eq_getElem, List.getElem_map, List.getElem_zip,
      Array.getElem_toList]
    split
    · exact .inl ⟨_, rfl, rfl⟩
    · generalize ac[i] = instruction at one ⊢
      generalize fields[i]'(by omega) = w at one ⊢
      cases one with
      | erased => exact .inl ⟨_, rfl, rfl⟩
      | localGet read =>
        obtain ⟨slot, found, load⟩ := image.physical read
        exact .inr ⟨_, slot, rfl, found, load⟩

/-- The emitted code of the call. -/
theorem fallback_emitted {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext} {x y : FVarId}
    {before : List Instruction} {callee : CallTarget} {code : Wasm.Program}
    (emit : instructions source fn labels ([.localGet x] ++ before ++ [.call callee, .localSet y]) = .ok code) :
    ∃ index argCode callId dest, findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      instructions source fn labels before = .ok argCode ∧ callIndex? source callee = some callId ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) y = some dest ∧
      code = .localGet index :: argCode ++ [.call callId, .localSet dest] := by
  obtain ⟨front, last, emitFront, emitLast, rfl⟩ := split_program emit
  obtain ⟨first, argCode, emitFirst, emitArgs, rfl⟩ := split_program emitFront
  cases found : findFVar? (fn.params.toList ++ fn.locals.toList) x with
  | none => simp [instructions, instruction, found, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at emitFirst
  | some index =>
  cases called : callIndex? source callee with
  | none => simp [instructions, instruction, called, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at emitLast
  | some callId =>
  cases slot : findFVar? (fn.params.toList ++ fn.locals.toList) y with
  | none =>
    simp [instructions, instruction, called, slot, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at emitLast
  | some dest =>
    simp only [instructions, instruction, found, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitFirst
    simp only [instructions, instruction, called, slot, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitLast
    subst first last
    exact ⟨index, argCode, callId, dest, rfl, emitArgs, rfl, rfl, by simp⟩

/-- A kind that holds an object value is a kind of objects. -/
theorem object_kind {k : AbiKind} {v : Spec.Value .bits32} (free : k ≠ .reuseToken) (kind : ValueMatchesKind k v)
    (object : v.matchesType .tobject = true) : k.isObjectField = true := by
  cases k with
  | object | tagged | tobject | erased => rfl
  | reuseToken => exact (free rfl).elim
  | uint8 | uint16 | uint32 | uint64 | usize | float32 | float =>
    obtain ⟨u, rfl⟩ := kind
    cases object

/-- **Calling a closure at a site without a row for it.** The site calls `apply_n`, for every number of arguments. -/
theorem general_step_fallback {targets : Array Spec.Decl}
    (known : ApplyModule mod entry art tables hosts caches closureCands CustomFrame reuse targets)
    (sameTargets : targets = closureCands.getD mod.program.decls)
    {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g true lax)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {x : FVarId} {raw : Array Spec.Arg}
    (hBody : st.body = .let d tail) (hVal : d.value = .fvar x raw)
    {loc : Spec.Location} {c : Spec.HeapCell .bits32} {f : Name} {arity : Nat} {fixed : Array (Spec.Value .bits32)}
    (read : st.sc.get x = .ok (.object (.heap loc))) (live : Spec.live st.rt.heap loc = .ok c)
    (shape : c.object = .closure f arity fixed)
    (no : ∀ r ∈ siteRows st.ctx d x raw, r.1 ≠ rowTest x f arity fixed.size) : Nonempty (GeneralStepOutcome st) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp : compileCode st.ctx (.let d tail) = .ok st.code := by have h := st.compiled; rwa [hBody] at h
  have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
  obtain ⟨tDecl, g', hTyDecl, hLetCheck, hChkRest⟩ := check_let_tail_dc' hChk0
  have hProducer : Spec.RC.KeptProducer mod st.sc d true lax := preserved.represented st.n _ hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  obtain ⟨⟨nonempty, vs, used, mappedVs, passedVs⟩, hLetKept⟩ := hProducer
  -- the source
  rcases apply_take hSrcAt hVal read live shape with ⟨N, later, fault, origin⟩ |
    ⟨ty, args, decl, env, heap, type, mapped, found, boxed, flag, count, lt, bound, transfer, at1, _⟩
  · exact ⟨.sourceFault N st.rt.trace fault rfl origin⟩
  cases Option.some.inj (hTyDecl.symm.trans type)
  have same : vs = args := Except.ok.inj (mappedVs.symm.trans mapped)
  subst vs
  have objects : ∀ v ∈ args, v.matchesType .tobject = true := fun v mem =>
    passedVs.fields_ok.2 v (Array.mem_toList_iff.mpr mem)
  have declName : decl.name = f := by simpa using Array.find?_some found
  subst f
  obtain ⟨roots, wf⟩ : ∃ roots, Spec.HeapWF mod st.rt roots := ⟨_, _, (preserved.owned _ _ at1).heap⟩
  obtain ⟨w, inLocals, related⟩ := st.image.reads trivial read
  obtain ⟨index, lookup, physical⟩ := st.image.physical inLocals
  obtain ⟨a, rfl⟩ : ∃ a, w = .word32 a := by cases related; exact ⟨_, rfl⟩
  have tests := match_call st.dispatch st.descriptors st.ready st.idle st.heapRel wf related live shape lt transfer
    known.accepts
  obtain ⟨params, k, paramKinds, paramCount, passes, resultKind, passK⟩ :=
    boxed_kinds (program := mod.program) boxed
  rw [count] at paramCount
  have inTargets : decl ∈ st.ctx.closureTargets := by
    obtain ⟨_, _, _, yes⟩ := tests decl.name arity fixed.size
    obtain ⟨_, ks, _, _, _, _, _, packed⟩ := yes (by simp)
    have := known.covers found (known.tablesEq ▸ packed)
    rw [sameTargets] at this
    rw [closureTargets_eq]
    exact this
  -- the kinds at the site
  obtain ⟨_, gDecl, _, _, declCheck⟩ := (Spec.checkModule_sound known.checked).typed.declarations st.decl st.declMem
  rw [st.declCode] at declCheck
  have free := lowered_token st.declCode declCheck st.lowered
  have tyField : tDecl.isObjectField = true := by
    rw [hVal] at hLetCheck
    unfold Spec.Check.letDecl at hLetCheck
    replace hLetCheck := Spec.Check.after_require hLetCheck
    obtain ⟨_, required, _⟩ := bind_success hLetCheck
    simp only [Spec.Check.requireThat] at required
    split at required
    · next h => simp only [Bool.and_eq_true] at h; exact h.2
    · cases required
  have needs : ∀ rk ac aks, letValueKind d = .ok rk → compileArgs st.ctx raw = .ok (ac, aks) →
      needsApply st.ctx d.fvarId x rk ac aks = true := by
    intro rk ac aks hKind hArgs
    have kindCount := (Fir.Wasm.Concrete.SpecHeap.compileArgs_shape hArgs).2
    obtain ⟨argCount, argAt⟩ := mapM_at mapped
    have some_ : aks.isEmpty = false := by
      rw [Array.isEmpty_eq_false_iff_exists_mem] at nonempty ⊢
      obtain ⟨_, mem⟩ := nonempty
      have : 0 < aks.size := by rw [kindCount]; exact Array.size_pos_of_mem mem
      exact ⟨aks[0], Array.getElem_mem this⟩
    have fields : aks.all AbiKind.isObjectField = true := by
      rw [Array.all_eq_true]
      intro i lt'
      have inRaw : i < raw.size := by omega
      rcases args_kind hArgs (Array.getElem?_eq_getElem inRaw) (Array.getElem?_eq_getElem lt') with ⟨_, here⟩ | ⟨y, e, slotY⟩
      · rw [here]; rfl
      · obtain ⟨v, atV, readV⟩ := argAt i _ (Array.getElem?_eq_getElem inRaw)
        rw [e] at readV
        obtain ⟨z, mem⟩ := find_mem slotY
        exact object_kind (free _ mem) (st.kindSound readV slotY) (objects v (Array.mem_of_getElem? atV))
    have result : rk.isObjectLike = true := by
      unfold letValueKind at hKind
      rw [hVal] at hKind
      dsimp only at hKind
      unfold checkedAbiKind Fir.Wasm.abiKind at hKind
      rw [abiKind?_eq_impureType_ofExpr? _ _ hTyDecl] at hKind
      have kept := hLetKept tDecl hTyDecl
      cases tDecl with
      | object | tagged | tobject => cases hKind; rfl
      | erased => exact (kept.1 rfl).elim
      | void => exact (kept.2 rfl).elim
      | scalar s => cases tyField
    obtain ⟨kx, slotX⟩ : ∃ kx, findLocalKind? st.ctx.localKinds x = some kx := slot_kind lookup
    have closure : kx.isObjectLike = true := by
      obtain ⟨z, mem⟩ := find_mem slotX
      have kindX := st.kindSound read slotX
      have field := object_kind (free _ mem) kindX rfl
      cases kx <;> first | rfl | (cases field; done) | (simp [ValueMatchesKind] at kindX; done)
    obtain ⟨rk', ac', aks', _, _, hKind', hArgs', rowsEq, _⟩ := site_code hVal nonempty hComp
    cases hKind.symm.trans hKind'
    cases hArgs.symm.trans hArgs'
    exact needs_apply some_ fields result slotX closure inTargets paramKinds passes (by rw [paramCount]; exact lt)
      resultKind passK (by rw [paramCount, ← rowsEq]; exact no)
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  -- the call is the fallback, and the module has the function
  have entry_ : ∀ {rk ac aks labels code}, letValueKind d = .ok rk → compileArgs st.ctx raw = .ok (ac, aks) →
      instructions art.symbolic st.fn labels (compileClosureFallback st.ctx d.fvarId x rk ac aks) = .ok code →
      aks.size = args.size ∧ compileClosureFallback st.ctx d.fvarId x rk ac aks =
        [.localGet x] ++ fallbackArguments ac aks ++ [.call (.declaration (applyName aks.size)), .localSet d.fvarId] ∧
      ∃ sig, (∀ cl, (fnCheckContextWithLabels art.symbolic st.fn cl).callSignature? (.declaration (applyName aks.size)) =
        some sig) ∧ sig.params.size = aks.size + 1 ∧ sig.results = #[.tobject] := by
    intro rk ac aks labels code hKind hArgs emit
    have eq : compileClosureFallback st.ctx d.fvarId x rk ac aks = [.localGet x] ++ fallbackArguments ac aks ++
        [.call (.declaration (applyName aks.size)), .localSet d.fvarId] := by
      unfold compileClosureFallback; rw [needs rk ac aks hKind hArgs]; rfl
    rw [eq] at emit
    obtain ⟨_, _, _, _, _, _, called, _⟩ := fallback_emitted emit
    obtain ⟨e, _⟩ := known.applies called
    refine ⟨by rw [(Fir.Wasm.Concrete.SpecHeap.compileArgs_shape hArgs).2, (mapM_at mapped).1], eq, _, fun cl =>
      fnCheckContextWithLabels_callSignature?_decl hValidatedMod e.noImport (Array.mem_of_getElem? e.symAt) rfl, ?_, ?_⟩
    · simp [Function.signature, applyFunction, Nat.add_comm]
    · simp [Function.signature, applyFunction]
  have falls : siteRows st.ctx d x raw ≠ [] ∨ ∀ rk ac aks inner, letValueKind d = .ok rk →
      compileArgs st.ctx raw = .ok (ac, aks) →
      checkInstructions (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels) (some [])
        (compileClosureFallback st.ctx d.fvarId x rk ac aks) = .ok inner → inner.fallthrough = some [] := by
    by_cases none_ : siteRows st.ctx d x raw = []
    · refine .inr fun rk ac aks inner hKind hArgs ok => ?_
      obtain ⟨rk', ac', aks', last, rest, hKind', hArgs', _, _, lastEq, codeEq⟩ := site_code hVal nonempty hComp
      cases hKind.symm.trans hKind'
      cases hArgs.symm.trans hArgs'
      have emitted := st.emitted
      rw [codeEq, none_, List.append_assoc, List.append_assoc] at emitted
      obtain ⟨front, _, emitFront, _, _⟩ := split_program emitted
      change instructions _ _ _ last = _ at emitFront
      rw [lastEq] at emitFront
      obtain ⟨_, eq, sig, signature, ps, rs⟩ := entry_ hKind hArgs emitFront
      rw [eq] at ok
      exact (fallback_flow hArgs (signature _) ps rs ok).1
    · exact .inl none_
  -- the code of the site
  obtain ⟨rk, ac, aks, last, rest, chain, dest, restProg, ky, flowRest, hKind, hArgs, rowsEq, hRest, emitChain, progEq,
    slot, emitRest, hFindY, hValRest, hBr, rowOk, lastEq, inner, lastOk⟩ :=
      site_split hVal nonempty falls hComp st.emitted st.validated st.nodup
  have reached := st.targetAt
  rw [progEq, List.append_assoc] at reached
  rcases run_rows tests lookup art.adaptedFromSource known.resolved physical st.emptyStack _ (fun r mem => (rowOk r mem).1)
    _ _ _ _ _ emitChain reached with ⟨_, r, _, _, _, _, _, _, mem, same, _⟩ | ⟨_, labels', body, emitLast, atLast⟩
  · exact (no r mem same).elim
  rw [lastEq] at emitLast lastOk
  obtain ⟨size, eq, sig, signature, ps, rs⟩ := entry_ hKind hArgs emitLast
  rw [eq] at emitLast lastOk
  obtain ⟨_, ky', slotKind, compat⟩ := fallback_flow hArgs (signature _) ps rs lastOk
  rw [fnCheckContextWithLabels_localKind?_eq st.nodup] at slotKind
  cases Option.some.inj (slotKind.symm.trans hFindY)
  obtain ⟨index', argCode, callId, dest', lookup', emitArgs, called, slot', rfl⟩ := fallback_emitted emitLast
  cases Option.some.inj (lookup'.symm.trans lookup)
  cases Option.some.inj (slot'.symm.trans slot)
  -- the arguments
  obtain ⟨fields, values, loads⟩ := fallback_words st.image st.kindSound hArgs mapped objects
  have all : List.Forall₂ (LoadsWord st.ls) (.localGet index :: argCode) (a :: fields) :=
    .cons (.inr ⟨_, rfl, physical⟩) (loads_emitted loads emitArgs)
  have load : ∀ {time frames code}, atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial time =
        .inr ⟨st.store, .running st.ls ((.localGet index :: argCode ++ [.call callId, .localSet dest]) ++ code), frames⟩ →
      atTime (returnMachine (readInstance art init) (services.trap tgt) art.adapted.wasmModule hosts.env) initial
        (time + (Wasm.Instruction.localGet index :: argCode).length) = .inr ⟨st.store, .running
          { st.ls with values := (fieldValues (a :: fields)).reverse } (.call callId :: .localSet dest :: code),
            frames⟩ := by
    intro time frames code at_
    have := load_words all [] time (rest := .call callId :: .localSet dest :: code) (by
      rw [show ({ st.ls with values := [] } : Wasm.Locals) = st.ls by rw [← st.emptyStack]]
      simpa using at_)
    rw [List.append_nil] at this
    exact this
  have callerImage : LocalImage st.am st.sc (fun _ => True) st.fn
      { st.ls with values := (fieldValues (a :: fields)).reverse } :=
    { locals := st.image.locals, shape := st.image.shape, reads := st.image.reads, physical := st.image.physical }
  have caller : Nonempty (KeptCaller mod art caches closureCands st.sc d.fvarId tDecl tail
      { st.ls with values := (fieldValues (a :: fields)).reverse } dest (restProg ++ st.outer) st.curLabels st.am .tobject
      st.retKind) := ⟨{
        decl := st.decl, body := st.declBody, fn := st.fn, labels := st.labels, joinsCtx := st.joinsCtx
        checkLabels := st.checkLabels, flow := flowRest, resTy := st.resTy, code := rest, prog := restProg
        outer := st.outer, ky := ky
        mem := st.declMem, isCode := st.declCode, lowered := st.lowered, results := st.results
        tailSub := .letTail (hBody ▸ st.bodySub), check := ⟨g', hChkRest⟩
        declTy := st.declTy, resEq := st.resEq, kept := hLetKept tDecl hTyDecl
        compiled := hRest, emitted := emitRest, restEq := rfl
        validated := hValRest, slot := slot, slotKind := hFindY, compat := compat, nodup := st.nodup
        retSound := st.retSound, image := callerImage, kindSound := st.kindSound, hygiene := hHyg
        labelStack := st.labelStack.weakenFlow hBr }⟩
  rw [size] at called
  cases count_ : (siteRows st.ctx d x raw).length with
  | zero =>
    rw [count_] at atLast
    exact apply_step (CustomFrame := CustomFrame) known preserved st rfl rfl rfl (st.around)
      (.bare caller (.refl _) st.stackRel) related values (Nat.le_succ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) at1 called (load atLast)
  | succ depth =>
    rw [count_] at atLast
    exact apply_step (CustomFrame := CustomFrame) known preserved st rfl rfl rfl (st.around)
      (.site (.exact depth caller (.refl _) st.stackRel)) related values (Nat.le_succ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) at1 called
      (load (code := []) (by simpa using atLast))

end FirTalos.HostedSteps
