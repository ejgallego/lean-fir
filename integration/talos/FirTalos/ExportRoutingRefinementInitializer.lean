import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Lower
import Fir.Wasm.LoweredCalls
import Fir.Compiler.Coverage
import Fir.Wasm.Emit.TailCall
import FirTalos.ConcreteCompilerCorrectness
import FirTalos.HostedResetReuse
import FirTalos.ConcreteDeclarationNames
import FirTalos.ConcreteDeclarationValidation

set_option autoImplicit false

/-!
# Stable initializer bodies under lowering

A valid lowered module restricts initializer functions to nullary source declarations.
The compiler emits no direct self-tail call for such declarations, so the tail-call
rewrite leaves each initializer function unchanged. This lemma supports composing
export routing with initializer reordering.
-/

namespace FirTalos.ExportRoutingRefinement.Initializer

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit.TailCall
open private compileJump_flat from FirTalos.HostedResetReuse
open private declarationNames_nodup from Fir.Wasm.Validate

private theorem publicCallSignature_self
    {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (validated : validateModule m = .ok ()) (member : f ∈ m.functions) :
    m.callSignature? (.declaration f.name) = some f.signature := by
  have unique := declarationNames_nodup validated
  rw [Array.toList_append] at unique
  have uniqueParts := List.nodup_append.mp unique
  have importAbsent : f.name ∉ (m.imports.filterMap (·.declaration?)).toList := by
    intro h
    have fnMember : f.name ∈ (m.functions.map (·.name)).toList := by
      simp only [Array.mem_toList_iff, Array.mem_map]
      exact ⟨f, member, rfl⟩
    exact uniqueParts.2.2 f.name h f.name fnMember rfl
  have importLookup : m.imports.find? (fun imp => imp.declaration? == some f.name) = none := by
    apply Array.find?_eq_none.mpr
    intro imp impMember found
    have declarationEq : imp.declaration? = some f.name := beq_iff_eq.mp found
    apply importAbsent
    simp only [Array.mem_toList_iff, Array.mem_filterMap]
    exact ⟨imp, impMember, declarationEq⟩
  have fnNamesUnique : (m.functions.map (·.name)).toList.Nodup := uniqueParts.2.1
  have functionLookup : m.functions.find? (fun g => g.name == f.name) = some f := by
    obtain ⟨before, after, decomposition, fNotBefore⟩ :=
      List.eq_append_cons_of_mem (Array.mem_toList_iff.mpr member)
    have namesUnique : (m.functions.toList.map (·.name)).Nodup := by
      simpa only [Array.toList_map] using fnNamesUnique
    simp only [decomposition, List.map_append, List.map_cons] at namesUnique
    have parts := List.nodup_append.mp namesUnique
    apply Array.find?_eq_some_iff_append.mpr
    refine ⟨by simp, before.toArray, after.toArray, ?_, ?_⟩
    · apply Array.toList_inj.mp
      simp [decomposition, List.append_assoc]
    · intro g gMember
      have inPrefix : g ∈ before := by simpa using gMember
      have neq : g.name ≠ f.name := by
        intro same
        have inPrefixName : g.name ∈ before.map (·.name) :=
          List.mem_map.mpr ⟨g, inPrefix, rfl⟩
        exact parts.2.2 g.name inPrefixName f.name (by simp) same
      simp [neq]
  unfold Fir.Wasm.Module.callSignature?
  simp [importLookup, functionLookup]

private theorem initializerFunctionParamsEmpty
    {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (validated : validateModule m = .ok ())
    (member : f ∈ m.functions)
    (initializer : f.name ∈ m.initializers) : f.params.isEmpty = true := by
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule validated
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  have row := (Array.all_eq_true'.mp summary.2) f.name (by simpa using initializer)
  rw [publicCallSignature_self validated member] at row
  have rowParts : f.params.isEmpty = true ∧ f.results.size == 1 := by
    simpa [Fir.Wasm.Function.signature] using row
  exact rowParts.1

private def addDeclarationParamStep (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (locals : Fir.Wasm.LocalKinds) (param : LCNF.Param .impure) :
    Except Fir.Wasm.CompileError Fir.Wasm.LocalKinds := do
  let kind ← Fir.Wasm.checkedDeclarationParamKind program decl param
  return Fir.Wasm.insertLocal locals param.fvarId kind

private theorem addDeclarationParamStep_ok_ne_nil
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {locals : Fir.Wasm.LocalKinds} {param : LCNF.Param .impure} {next : Fir.Wasm.LocalKinds}
    (step : addDeclarationParamStep program decl locals param = .ok next) : next ≠ [] := by
  unfold addDeclarationParamStep at step
  cases kind : Fir.Wasm.checkedDeclarationParamKind program decl param with
  | error err =>
      rw [kind] at step
      cases step
  | ok abi =>
      rw [kind] at step
      change Except.ok (Fir.Wasm.insertLocal locals param.fvarId abi) = Except.ok next at step
      cases step
      simp [Fir.Wasm.insertLocal]

private theorem addDeclarationParamFold_ne_nil
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    {params : List (LCNF.Param .impure)} {locals result : Fir.Wasm.LocalKinds}
    (initial : locals ≠ [])
    (folded : params.foldlM (addDeclarationParamStep program decl) locals = .ok result) :
    result ≠ [] := by
  induction params generalizing locals result with
  | nil =>
      have eq : locals = result := by
        change Except.ok locals = Except.ok result at folded
        exact Except.ok.inj folded
      subst result
      exact initial
  | cons param rest ih =>
      rw [List.foldlM_cons] at folded
      cases head : addDeclarationParamStep program decl locals param with
      | error err =>
          rw [head] at folded
          change Except.error err = .ok result at folded
          cases folded
      | ok next =>
          rw [head] at folded
          change rest.foldlM (addDeclarationParamStep program decl) next = .ok result at folded
          exact ih (addDeclarationParamStep_ok_ne_nil head) folded

private theorem addDeclarationParams_ne_nil_of_params_ne_nil
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {locals : Fir.Wasm.LocalKinds}
    (added : Fir.Wasm.addDeclarationParams program decl = .ok locals)
    (paramsNonempty : decl.params.toList ≠ []) : locals ≠ [] := by
  cases params : decl.params.toList with
  | nil => exact (paramsNonempty params).elim
  | cons param rest =>
      have folded : decl.params.toList.foldlM (addDeclarationParamStep program decl) [] = .ok locals := by
        unfold Fir.Wasm.addDeclarationParams at added
        rw [← Array.foldlM_toList] at added
        exact added
      rw [params] at folded
      rw [List.foldlM_cons] at folded
      cases head : addDeclarationParamStep program decl [] param with
      | error err =>
          rw [head] at folded
          change Except.error err = .ok locals at folded
          cases folded
      | ok next =>
          rw [head] at folded
          change rest.foldlM (addDeclarationParamStep program decl) next = .ok locals at folded
          exact addDeclarationParamFold_ne_nil program decl
            (addDeclarationParamStep_ok_ne_nil head) folded

private theorem addDeclarationParams_empty_of_params_empty
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {locals : Fir.Wasm.LocalKinds}
    (added : Fir.Wasm.addDeclarationParams program decl = .ok locals)
    (empty : locals = []) : decl.params = #[] := by
  by_cases paramsNonempty : decl.params.toList ≠ []
  · exact False.elim (addDeclarationParams_ne_nil_of_params_ne_nil added paramsNonempty empty)
  · apply Array.toList_inj.mp
    have paramsEmpty : decl.params.toList = [] := by
      cases h : decl.params.toList with
      | nil => rfl
      | cons param rest => exact False.elim (paramsNonempty (by simp [h]))
    simpa using paramsEmpty

open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

def noTopSelfCall (fn : Fir.Wasm.Function) (code : List Fir.Wasm.Instruction) : Prop :=
  ∀ instruction, instruction ∈ code → instruction ≠ .call (.declaration fn.name)

def Flat (fn : Fir.Wasm.Function) (code : List Fir.Wasm.Instruction) : Prop :=
  ∀ instruction, instruction ∈ code →
    instructionContainsDirectSelfTailCall fn instruction = false ∧
      instruction ≠ .call (.declaration fn.name)

private theorem noTopSelfCall_append (fn : Fir.Wasm.Function)
    {left right : List Fir.Wasm.Instruction}
    (leftSafe : noTopSelfCall fn left) (rightSafe : noTopSelfCall fn right) :
    noTopSelfCall fn (left ++ right) := by
  intro instruction member
  rcases List.mem_append.mp member with leftMember | rightMember
  · exact leftSafe instruction leftMember
  · exact rightSafe instruction rightMember

private theorem flat_append (fn : Fir.Wasm.Function)
    {left right : List Fir.Wasm.Instruction}
    (leftFlat : Flat fn left) (rightFlat : Flat fn right) : Flat fn (left ++ right) := by
  intro instruction member
  rcases List.mem_append.mp member with leftMember | rightMember
  · exact leftFlat instruction leftMember
  · exact rightFlat instruction rightMember

private theorem noTopSelfCall_of_flat (fn : Fir.Wasm.Function) {code : List Fir.Wasm.Instruction}
    (flat : Flat fn code) : noTopSelfCall fn code :=
  fun instruction member => (flat instruction member).2

private theorem singletonFlat (fn : Fir.Wasm.Function) (instruction : Fir.Wasm.Instruction)
    (nested : instructionContainsDirectSelfTailCall fn instruction = false)
    (notSelf : instruction ≠ .call (.declaration fn.name)) :
    Flat fn [instruction] := by
  intro candidate member
  simp only [List.mem_singleton] at member
  subst candidate
  exact ⟨nested, notSelf⟩

private theorem flat_localGet (fn : Fir.Wasm.Function) (id : FVarId) :
    Flat fn [.localGet id] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_localGetObject (fn : Fir.Wasm.Function) (id : FVarId) :
    Flat fn [.localGetObject id] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_br (fn : Fir.Wasm.Function) (id : FVarId) :
    Flat fn [.br id] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_localSet (fn : Fir.Wasm.Function) (id : FVarId) :
    Flat fn [.localSet id] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_i32Const (fn : Fir.Wasm.Function) (kind : AbiKind) (value : UInt32) :
    Flat fn [.i32Const kind value] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_i64Const (fn : Fir.Wasm.Function) (kind : AbiKind) (value : UInt64) :
    Flat fn [.i64Const kind value] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_globalGet (fn : Fir.Wasm.Function) (index : Nat) (kind : AbiKind) :
    Flat fn [.globalGet index kind] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_globalSet (fn : Fir.Wasm.Function) (index : Nat) (kind : AbiKind) :
    Flat fn [.globalSet index kind] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_runtimeCall (fn : Fir.Wasm.Function) (operation : RuntimeOp) :
    Flat fn [.call (.runtime operation)] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem flat_unreachable (fn : Fir.Wasm.Function) :
    Flat fn [.unreachable] := by
  apply singletonFlat
  · rfl
  · intro equal
    cases equal

private theorem compileLiteral_flat (fn : Fir.Wasm.Function) (kind : Fir.Wasm.AbiKind)
    (literal : LCNF.LitValue) : Flat fn (Fir.Wasm.compileLiteral kind literal) := by
  cases literal with
  | nat value => exact flat_runtimeCall fn (.literal (.nat value) kind)
  | str value => exact flat_runtimeCall fn (.literal (.str value) kind)
  | uint8 value => exact flat_i32Const fn .uint8 (UInt32.ofNat value.toNat)
  | uint16 value => exact flat_i32Const fn .uint16 (UInt32.ofNat value.toNat)
  | uint32 value => exact flat_i32Const fn .uint32 value
  | uint64 value => exact flat_i64Const fn .uint64 value
  | usize value => exact flat_i32Const fn .usize (UInt32.ofNat value.toNat)

private theorem compileArg_flat (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (arg : LCNF.Arg .impure) {code : List Fir.Wasm.Instruction} {kind : Fir.Wasm.AbiKind}
    (compiled : Fir.Wasm.compileArg context arg = .ok (code, kind)) : Flat fn code := by
  cases arg with
  | type type impossible => nomatch impossible
  | erased =>
      simp only [Fir.Wasm.compileArg, Except.ok.injEq, Prod.mk.injEq] at compiled
      obtain ⟨rfl, rfl⟩ := compiled
      exact flat_i32Const fn .erased 0
  | fvar id =>
      cases localKind : Fir.Wasm.findLocalKind? context.localKinds id with
      | none => simp [Fir.Wasm.compileArg, localKind] at compiled
      | some localKind =>
          simp only [Fir.Wasm.compileArg, localKind, Except.ok.injEq, Prod.mk.injEq] at compiled
          obtain ⟨rfl, rfl⟩ := compiled
          exact flat_localGet fn id

private theorem listFoldlM_flat
    {α γ : Type} {error : Type} (fn : Fir.Wasm.Function)
    (step : (List Fir.Wasm.Instruction × γ) → α → Except error (List Fir.Wasm.Instruction × γ))
    (stepFlat : ∀ {state item next}, Flat fn state.1 → step state item = .ok next → Flat fn next.1)
    {items : List α} {init result : List Fir.Wasm.Instruction × γ}
    (initFlat : Flat fn init.1)
    (folded : items.foldlM step init = .ok result) : Flat fn result.1 := by
  induction items generalizing init result with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at folded
      subst result
      exact initFlat
  | cons item rest ih =>
      cases head : step init item with
      | error error =>
          rw [List.foldlM_cons, head] at folded
          change Except.error error = .ok result at folded
          cases folded
      | ok next =>
          rw [List.foldlM_cons, head] at folded
          change rest.foldlM step next = .ok result at folded
          exact ih (stepFlat initFlat head) folded

private theorem compileArgs_flat (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (args : Array (LCNF.Arg .impure)) {code : List Fir.Wasm.Instruction}
    {kinds : Array Fir.Wasm.AbiKind}
    (compiled : Fir.Wasm.compileArgs context args = .ok (code, kinds)) : Flat fn code := by
  unfold Fir.Wasm.compileArgs at compiled
  rw [← Array.foldlM_toList] at compiled
  apply listFoldlM_flat fn
    (fun state arg => do
      let (argument, kind) ← Fir.Wasm.compileArg context arg
      return (state.1 ++ argument, state.2.push kind))
    ?stepFlat (init := ([], #[])) (result := (code, kinds)) ?initFlat compiled
  · intro state arg next stateFlat step
    cases argCompiled : Fir.Wasm.compileArg context arg with
    | error error =>
      change Except.map (fun pair => (state.1 ++ pair.1, state.2.push pair.2))
        (Fir.Wasm.compileArg context arg) = .ok next at step
      rw [argCompiled] at step
      cases step
    | ok pair =>
      obtain ⟨argument, kind⟩ := pair
      have stepEq : next = (state.1 ++ argument, state.2.push kind) := by
        change Except.map (fun pair => (state.1 ++ pair.1, state.2.push pair.2))
          (Fir.Wasm.compileArg context arg) = .ok next at step
        rw [argCompiled] at step
        injection step with stepEq
        exact stepEq.symm
      subst next
      exact flat_append fn stateFlat (compileArg_flat fn context arg argCompiled)
  · intro instruction member
    simp at member

private theorem compileDeclarationArgument_flat (fn : Fir.Wasm.Function)
    (context : Fir.Wasm.Context) (param : LCNF.Param .impure) (arg : LCNF.Arg .impure)
    {code : List Fir.Wasm.Instruction} {kind : Fir.Wasm.AbiKind}
    (compiled : Fir.Wasm.compileDeclarationArgument context param arg = .ok (code, kind)) :
    Flat fn code := by
  unfold Fir.Wasm.compileDeclarationArgument at compiled
  cases argCompiled : Fir.Wasm.compileArg context arg with
  | error error =>
      rw [argCompiled] at compiled
      simp only [Bind.bind, Except.bind] at compiled
      cases compiled
  | ok pair =>
      obtain ⟨argument, actual⟩ := pair
      cases abi : Fir.Wasm.checkedAbiKind? param.type with
      | error error =>
          rw [argCompiled, abi] at compiled
          simp only [Bind.bind, Except.bind] at compiled
          cases compiled
      | ok resultKind =>
          cases resultKind with
          | none =>
              simp only [argCompiled, abi] at compiled
              obtain ⟨rfl, rfl⟩ := compiled
              exact flat_i32Const fn .erased 0
          | some expected =>
              simp only [argCompiled, abi] at compiled
              obtain ⟨rfl, rfl⟩ := compiled
              exact compileArg_flat fn context arg argCompiled

private theorem compilePartialArgument_flat (fn : Fir.Wasm.Function)
    (context : Fir.Wasm.Context) (param : LCNF.Param .impure) (expected : Fir.Wasm.AbiKind)
    (arg : LCNF.Arg .impure) {code : List Fir.Wasm.Instruction} {kind : Fir.Wasm.AbiKind}
    (compiled : Fir.Wasm.compilePartialArgument context param expected arg = .ok (code, kind)) :
    Flat fn code := by
  unfold Fir.Wasm.compilePartialArgument at compiled
  cases base : Fir.Wasm.compileDeclarationArgument context param arg with
  | error error =>
      rw [base] at compiled
      simp only [Bind.bind, Except.bind] at compiled
      cases compiled
  | ok pair =>
      obtain ⟨argument, actual⟩ := pair
      by_cases bad : (!actual.leanCompatible expected) = true
      · have actualFalse : actual.leanCompatible expected = false := by
          cases h : actual.leanCompatible expected <;> simp_all
        simp [base, actualFalse, Bind.bind, Except.bind] at compiled
      · have actualTrue : actual.leanCompatible expected = true := by
          cases h : actual.leanCompatible expected <;> simp_all
        simp [base, actualTrue, Bind.bind, Except.bind] at compiled
        obtain ⟨rfl, rfl⟩ := compiled
        exact compileDeclarationArgument_flat fn context param arg base

private theorem compileDeclarationArguments_flat (fn : Fir.Wasm.Function)
    (context : Fir.Wasm.Context) (target : LCNF.Decl .impure)
    (args : Array (LCNF.Arg .impure)) {code : List Fir.Wasm.Instruction}
    {kinds : Array Fir.Wasm.AbiKind}
    (compiled : Fir.Wasm.compileDeclarationArguments context target args = .ok (code, kinds)) :
    Flat fn code := by
  unfold Fir.Wasm.compileDeclarationArguments at compiled
  by_cases arity : args.size = target.params.size
  · have mismatch : (args.size != target.params.size) = false := by simp [arity]
    rw [mismatch] at compiled
    let step : (List Fir.Wasm.Instruction × Array Fir.Wasm.AbiKind) →
        (LCNF.Param .impure × LCNF.Arg .impure) →
        Except Fir.Wasm.CompileError (List Fir.Wasm.Instruction × Array Fir.Wasm.AbiKind) :=
      fun state pair => do
        let expected ← Fir.Wasm.checkedDeclarationParamKind context.program target pair.fst
        let (argument, actual) ← Fir.Wasm.compileDeclarationArgument context pair.fst pair.snd
        unless actual.leanCompatible expected do
          throw (.malformed "named-call argument is not Lean-compatible with its parameter ABI")
        return (state.1 ++ argument, state.2.push actual)
    change (target.params.zip args).foldlM step ([], #[]) = .ok (code, kinds) at compiled
    rw [← Array.foldlM_toList] at compiled
    have folded : (target.params.zip args).toList.foldlM step ([], #[]) = .ok (code, kinds) :=
      compiled
    have stepFlat : ∀ {state pair next}, Flat fn state.1 → step state pair = .ok next →
        Flat fn next.1 := by
      intro state pair next stateFlat stepOk
      cases expectedCompiled : Fir.Wasm.checkedDeclarationParamKind context.program target pair.fst with
      | error error =>
          dsimp only [step] at stepOk
          rw [expectedCompiled] at stepOk
          simp only [Bind.bind, Except.bind] at stepOk
          cases stepOk
      | ok expected =>
          cases argumentCompiled :
              Fir.Wasm.compileDeclarationArgument context pair.fst pair.snd with
          | error error =>
              dsimp only [step] at stepOk
              rw [expectedCompiled, argumentCompiled] at stepOk
              simp only [Bind.bind, Except.bind] at stepOk
              cases stepOk
          | ok argumentPair =>
              obtain ⟨argument, actual⟩ := argumentPair
              dsimp only [step] at stepOk
              rw [expectedCompiled, argumentCompiled] at stepOk
              simp only [Bind.bind, Except.bind] at stepOk
              split at stepOk
              · injection stepOk with nextEq
                subst next
                exact flat_append fn stateFlat
                  (compileDeclarationArgument_flat fn context pair.fst pair.snd argumentCompiled)
              · cases stepOk
    have initFlat : Flat fn ([] : List Fir.Wasm.Instruction) := by
      intro instruction member
      simp at member
    exact listFoldlM_flat fn step stepFlat initFlat folded
  · have mismatch : (args.size != target.params.size) = true := by
      simpa [bne_iff_ne] using arity
    simp [mismatch, Bind.bind, Except.bind] at compiled

private theorem compilePartialArguments_flat (fn : Fir.Wasm.Function)
    (context : Fir.Wasm.Context) (target : LCNF.Decl .impure)
    (args : Array (LCNF.Arg .impure)) {code : List Fir.Wasm.Instruction}
    {kinds : Array Fir.Wasm.AbiKind}
    (compiled : Fir.Wasm.compilePartialArguments context target args = .ok (code, kinds)) :
    Flat fn code := by
  unfold Fir.Wasm.compilePartialArguments at compiled
  by_cases tooMany : args.size > target.params.size
  · simp [tooMany, Bind.bind, Except.bind] at compiled
  · simp only [tooMany, ↓reduceIte, Bind.bind, Except.bind] at compiled
    cases expectedCompiled : Fir.Wasm.checkedDeclarationParameterKinds context.program target with
    | error error => simp [expectedCompiled] at compiled
    | ok expectedKinds =>
        rw [expectedCompiled] at compiled
        let params := target.params.extract 0 args.size
        let values := (params.zip args).zip (expectedKinds.extract 0 args.size)
        let step : (List Fir.Wasm.Instruction × Array Fir.Wasm.AbiKind) →
            ((LCNF.Param .impure × LCNF.Arg .impure) × Fir.Wasm.AbiKind) →
            Except Fir.Wasm.CompileError (List Fir.Wasm.Instruction × Array Fir.Wasm.AbiKind) :=
          fun state pair => do
            let param := pair.1.1
            let arg := pair.1.2
            let expected := pair.2
            let (argument, kind) ← Fir.Wasm.compilePartialArgument context param expected arg
            return (state.1 ++ argument, state.2.push kind)
        change values.foldlM step ([], #[]) = .ok (code, kinds) at compiled
        rw [← Array.foldlM_toList] at compiled
        have folded : values.toList.foldlM step ([], #[]) = .ok (code, kinds) := compiled
        have stepFlat : ∀ {state pair next}, Flat fn state.1 → step state pair = .ok next →
            Flat fn next.1 := by
          intro state pair next stateFlat stepOk
          cases argumentCompiled : Fir.Wasm.compilePartialArgument context pair.1.1 pair.2 pair.1.2 with
          | error error =>
              dsimp only [step] at stepOk
              rw [argumentCompiled] at stepOk
              simp only [Bind.bind, Except.bind] at stepOk
              cases stepOk
          | ok argumentPair =>
              obtain ⟨argument, kind⟩ := argumentPair
              dsimp only [step] at stepOk
              rw [argumentCompiled] at stepOk
              simp only [Bind.bind, Except.bind] at stepOk
              injection stepOk with resultEq
              cases resultEq
              exact flat_append fn stateFlat
                (compilePartialArgument_flat fn context pair.1.1 pair.2 pair.1.2 argumentCompiled)
        have initFlat : Flat fn ([] : List Fir.Wasm.Instruction) := by
          intro instruction member
          simp at member
        exact listFoldlM_flat fn step stepFlat initFlat folded

private theorem contains_cons_selfFree
    (fn : Fir.Wasm.Function) (instruction : Fir.Wasm.Instruction) (rest : List Fir.Wasm.Instruction)
    (notSelf : instruction ≠ .call (.declaration fn.name)) :
    containsDirectSelfTailCall fn (instruction :: rest) =
      (instructionContainsDirectSelfTailCall fn instruction || containsDirectSelfTailCall fn rest) := by
  cases instruction with
  | call target =>
    cases target with
    | runtime operation => simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
    | declaration name =>
      cases rest with
      | nil => simp_all [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
      | cons r rs =>
        cases rs with
        | nil =>
          cases r <;> simp_all [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
        | cons s ss =>
          cases ss with
          | nil => simp_all [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
          | cons t ts =>
            cases ts with
            | nil =>
              cases r with
              | localSet result =>
                cases s with
                | localGet returned =>
                  cases t <;> simp_all [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
                | _ => simp_all [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
              | _ => simp_all [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
            | cons u us =>
              simp_all [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
  | block label body => simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
  | loop label body => simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
  | ifElse thenBody elseBody =>
      simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
  | _ => simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]

private theorem safe_of_flat (fn : Fir.Wasm.Function) {code : List Fir.Wasm.Instruction}
    (flat : Flat fn code) : containsDirectSelfTailCall fn code = false := by
  induction code with
  | nil => rfl
  | cons instruction rest ih =>
      have instructionFlat := flat instruction (by simp)
      have restFlat : Flat fn rest := by
        intro item member
        exact flat item (List.mem_cons_of_mem _ member)
      rw [contains_cons_selfFree fn instruction rest instructionFlat.2]
      simp [instructionFlat.1, ih restFlat]

def Safe (fn : Fir.Wasm.Function) (code : List Fir.Wasm.Instruction) : Prop :=
  containsDirectSelfTailCall fn code = false ∧ noTopSelfCall fn code

private theorem safe_of_flat' (fn : Fir.Wasm.Function) {code : List Fir.Wasm.Instruction}
    (flat : Flat fn code) : Safe fn code :=
  ⟨safe_of_flat fn flat, noTopSelfCall_of_flat fn flat⟩

private theorem flat_cons (fn : Fir.Wasm.Function) {instruction : Fir.Wasm.Instruction}
    {rest : List Fir.Wasm.Instruction}
    (instructionNested : instructionContainsDirectSelfTailCall fn instruction = false)
    (instructionNotSelf : instruction ≠ .call (.declaration fn.name))
    (restFlat : Flat fn rest) : Flat fn (instruction :: rest) := by
  intro item member
  rcases List.mem_cons.mp member with same | member
  · subst item
    exact ⟨instructionNested, instructionNotSelf⟩
  · exact restFlat item member

private theorem flat_declCall_other (fn : Fir.Wasm.Function) (name : Lean.Name)
    (nameNe : name ≠ fn.name) : Flat fn [.call (.declaration name)] := by
  apply singletonFlat
  · rfl
  · intro equal
    injection equal with targetEq
    injection targetEq with nameEq
    exact nameNe nameEq

private theorem flat_nil (fn : Fir.Wasm.Function) : Flat fn ([] : List Fir.Wasm.Instruction) := by
  intro instruction member
  simp at member

private theorem flat_flatMap (fn : Fir.Wasm.Function) {α : Type}
    (items : List α) (compile : α → List Fir.Wasm.Instruction)
    (eachFlat : ∀ item ∈ items, Flat fn (compile item)) :
    Flat fn (items.flatMap compile) := by
  intro instruction member
  obtain ⟨item, itemMember, instructionMember⟩ := List.mem_flatMap.mp member
  exact eachFlat item itemMember instruction instructionMember

private theorem compileFixedClosureField_flat (fn : Fir.Wasm.Function)
    (closureId : FVarId) (target : LCNF.Decl .impure) (arity fixed : Nat)
    (kinds : Array Fir.Wasm.AbiKind) (index : Nat) :
    Flat fn (Fir.Wasm.compileFixedClosureField closureId target arity fixed kinds index) := by
  unfold Fir.Wasm.compileFixedClosureField
  cases kindAt : kinds[index]? with
  | none => simpa [kindAt] using flat_nil fn
  | some kind =>
      cases kind with
      | erased => simpa [kindAt] using flat_i32Const fn .erased 0
      | object | tobject | tagged | reuseToken | uint8 | uint16 | uint32 | uint64 | usize | float | float32 =>
          apply flat_append fn (flat_localGet fn closureId) (flat_runtimeCall fn _)

private theorem compileFixedClosureFields_flat (fn : Fir.Wasm.Function)
    (closureId : FVarId) (target : LCNF.Decl .impure) (arity fixed : Nat)
    (kinds : Array Fir.Wasm.AbiKind) :
    Flat fn (Fir.Wasm.compileFixedClosureFields closureId target arity fixed kinds) := by
  unfold Fir.Wasm.compileFixedClosureFields
  apply flat_flatMap fn (List.range fixed)
  intro index member
  exact compileFixedClosureField_flat fn closureId target arity fixed kinds index

private theorem sameName_eq_of_members
    {decls : List (LCNF.Decl .impure)}
    (unique : decls.Pairwise (fun left right => left.name ≠ right.name))
    {left right : LCNF.Decl .impure}
    (leftMem : left ∈ decls) (rightMem : right ∈ decls)
    (sameName : left.name = right.name) : left = right := by
  induction decls generalizing left right with
  | nil => simp at leftMem
  | cons head tail ih =>
      rcases List.pairwise_cons.mp unique with ⟨headNe, tailUnique⟩
      rcases List.mem_cons.mp leftMem with leftHead | leftTail
      · rcases List.mem_cons.mp rightMem with rightHead | rightTail
        · subst leftHead rightHead
          rfl
        · subst leftHead
          exact False.elim (headNe right rightTail sameName)
      · rcases List.mem_cons.mp rightMem with rightHead | rightTail
        · subst rightHead
          exact False.elim (headNe left leftTail sameName.symm)
        · exact ih tailUnique leftTail rightTail sameName

private theorem findDecl_eq_of_mem_name
    (program : Fir.LeanIR.ImpureProgram)
    (unique : program.NamesUnique) (decl : LCNF.Decl .impure)
    (member : decl ∈ program.decls) :
    program.findDecl? decl.name = some decl := by
  unfold Fir.LeanIR.Program.findDecl?
  by_cases notFound : program.decls.find? (fun candidate => candidate.name == decl.name) = none
  · have noCandidate := (Array.find?_eq_none).mp notFound
    have impossible := noCandidate decl member
    simp at impossible
  · cases lookup : program.decls.find? (fun candidate => candidate.name == decl.name) with
    | none => exact (notFound lookup).elim
    | some found =>
        have foundMember : found ∈ program.decls := Array.mem_of_find?_eq_some lookup
        have foundNameBeq : found.name == decl.name :=
          Array.find?_some
            (p := fun (candidate : LCNF.Decl .impure) => candidate.name == decl.name) lookup
        have foundName : found.name = decl.name := beq_iff_eq.mp foundNameBeq
        have uniqueList : program.decls.toList.Pairwise
            (fun left right => left.name ≠ right.name) := by
          simpa [Fir.LeanIR.Program.NamesUnique] using unique
        have foundListMember : found ∈ program.decls.toList := by simpa using foundMember
        have declListMember : decl ∈ program.decls.toList := by simpa using member
        have equal : found = decl :=
          sameName_eq_of_members uniqueList foundListMember declListMember foundName
        subst found
        rfl

private theorem target_params_empty_of_name
    (program : Fir.LeanIR.ImpureProgram) (unique : program.NamesUnique)
    (selfName : Lean.Name) (selfDecl : LCNF.Decl .impure)
    (selfFound : program.findDecl? selfName = some selfDecl)
    (selfParamsEmpty : selfDecl.params = #[])
    (target : LCNF.Decl .impure) (targetMember : target ∈ program.decls)
    (targetName : target.name = selfName) : target.params = #[] := by
  have selfMember : selfDecl ∈ program.decls := by
    unfold Fir.LeanIR.Program.findDecl? at selfFound
    exact Array.mem_of_find?_eq_some selfFound
  have selfNameBeq : selfDecl.name == selfName := by
    unfold Fir.LeanIR.Program.findDecl? at selfFound
    exact Array.find?_some
      (p := fun (candidate : LCNF.Decl .impure) => candidate.name == selfName) selfFound
  have selfNameEq : selfDecl.name = selfName := beq_iff_eq.mp selfNameBeq
  have uniqueList : program.decls.toList.Pairwise
      (fun left right => left.name ≠ right.name) := by
    simpa [Fir.LeanIR.Program.NamesUnique] using unique
  have targetListMember : target ∈ program.decls.toList := by simpa using targetMember
  have selfListMember : selfDecl ∈ program.decls.toList := by simpa using selfMember
  have targetEqSelf : target = selfDecl :=
    sameName_eq_of_members uniqueList targetListMember selfListMember
      (targetName.trans selfNameEq.symm)
  subst target
  exact selfParamsEmpty

private theorem closureMatcher_safe (fn : Fir.Wasm.Function) (closureId : FVarId)
    (target : LCNF.Decl .impure) (paramKinds : Array Fir.Wasm.AbiKind) (fixed : Nat) :
    Safe fn [.localGet closureId,
      .call (.runtime (.closureMatches target.name paramKinds.size fixed))] := by
  apply safe_of_flat'
  simpa using flat_append fn (flat_localGet fn closureId)
    (flat_runtimeCall fn (.closureMatches target.name paramKinds.size fixed))

private theorem closurePartialBody_safe (fn : Fir.Wasm.Function)
    (declId closureId : FVarId) (target : LCNF.Decl .impure)
    (paramKinds argumentKinds : Array Fir.Wasm.AbiKind) (fixed : Nat)
    (resultKind : Fir.Wasm.AbiKind) (argumentCode : List Fir.Wasm.Instruction)
    (argumentFlat : Flat fn argumentCode) :
    Safe fn (Fir.Wasm.compileFixedClosureFields closureId target paramKinds.size fixed paramKinds ++
      (argumentCode ++ [.call (.runtime (.partialApply target.name paramKinds.size
        (fixed + argumentKinds.size) (paramKinds.extract 0 (fixed + argumentKinds.size)) resultKind)),
        .localSet declId])) := by
  apply safe_of_flat'
  apply flat_append fn (compileFixedClosureFields_flat fn closureId target
    paramKinds.size fixed paramKinds)
  apply flat_append fn argumentFlat
  apply flat_append fn
    (flat_runtimeCall fn (.partialApply target.name paramKinds.size
      (fixed + argumentKinds.size) (paramKinds.extract 0 (fixed + argumentKinds.size)) resultKind))
    (flat_localSet fn declId)

private theorem closureDirectBody_safe (fn : Fir.Wasm.Function)
    (declId closureId : FVarId) (target : LCNF.Decl .impure)
    (paramKinds : Array Fir.Wasm.AbiKind) (fixed : Nat)
    (argumentCode : List Fir.Wasm.Instruction) (argumentFlat : Flat fn argumentCode)
    (targetNameNe : target.name ≠ fn.name) :
    Safe fn (Fir.Wasm.compileFixedClosureFields closureId target paramKinds.size fixed paramKinds ++
      (argumentCode ++ [.call (.declaration target.name), .localSet declId])) := by
  apply safe_of_flat'
  apply flat_append fn (compileFixedClosureFields_flat fn closureId target
    paramKinds.size fixed paramKinds)
  apply flat_append fn argumentFlat
  apply flat_append fn (flat_declCall_other fn target.name targetNameNe)
    (flat_localSet fn declId)

private theorem safe_ifElse (fn : Fir.Wasm.Function)
    {thenBody elseBody : List Fir.Wasm.Instruction}
    (thenSafe : containsDirectSelfTailCall fn thenBody = false)
    (elseSafe : containsDirectSelfTailCall fn elseBody = false) :
    Safe fn [.ifElse thenBody elseBody] := by
  constructor
  · simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
      thenSafe, elseSafe]
  · intro instruction member
    simp only [List.mem_singleton] at member
    subst instruction
    intro impossible
    cases impossible

private theorem safe_block (fn : Fir.Wasm.Function) (label : FVarId)
    {body : List Fir.Wasm.Instruction} (bodySafe : containsDirectSelfTailCall fn body = false) :
    Safe fn [.block label body] := by
  constructor
  · simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, bodySafe]
  · intro instruction member
    simp only [List.mem_singleton] at member
    subst instruction
    intro impossible
    cases impossible

private theorem noSelfTail_append
    (fn : Fir.Wasm.Function) {xs ys : List Fir.Wasm.Instruction}
    (safeX : containsDirectSelfTailCall fn xs = false)
    (topX : noTopSelfCall fn xs)
    (safeY : containsDirectSelfTailCall fn ys = false) :
    containsDirectSelfTailCall fn (xs ++ ys) = false := by
  induction xs with
  | nil => exact safeY
  | cons instruction rest ih =>
      have notSelf : instruction ≠ .call (.declaration fn.name) :=
        topX instruction (by simp)
      rw [contains_cons_selfFree fn instruction rest notSelf] at safeX
      have nestedFalse : instructionContainsDirectSelfTailCall fn instruction = false ∧
          containsDirectSelfTailCall fn rest = false := by
        cases hl : instructionContainsDirectSelfTailCall fn instruction <;>
          cases hr : containsDirectSelfTailCall fn rest <;>
          simp_all
      have topRest : noTopSelfCall fn rest := by
        intro i hi
        exact topX i (List.mem_cons_of_mem _ hi)
      have safeTail := ih nestedFalse.2 topRest
      rw [List.cons_append, contains_cons_selfFree fn instruction (rest ++ ys) notSelf]
      simpa [nestedFalse.1] using safeTail

private theorem safe_append (fn : Fir.Wasm.Function) {left right : List Fir.Wasm.Instruction}
    (leftSafe : Safe fn left) (rightSafe : Safe fn right) : Safe fn (left ++ right) := by
  exact ⟨noSelfTail_append fn leftSafe.1 leftSafe.2 rightSafe.1,
    noTopSelfCall_append fn leftSafe.2 rightSafe.2⟩

private theorem cachedFap_safe (fn : Fir.Wasm.Function) (name : Lean.Name)
    (targetResultKind : Fir.Wasm.AbiKind) (cacheIndex : Nat) :
    Safe fn [
      .globalGet (2 * cacheIndex) .uint32,
      .ifElse [] [
        .call (.declaration name),
        .call (.runtime (.cacheSet name targetResultKind)),
        .globalSet (2 * cacheIndex + 1) targetResultKind,
        .i32Const .uint32 1,
        .globalSet (2 * cacheIndex) .uint32],
      .globalGet (2 * cacheIndex + 1) targetResultKind] := by
  have branchSafe : containsDirectSelfTailCall fn [
      .call (.declaration name),
      .call (.runtime (.cacheSet name targetResultKind)),
      .globalSet (2 * cacheIndex + 1) targetResultKind,
      .i32Const .uint32 1,
      .globalSet (2 * cacheIndex) .uint32] = false := by
    simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
  have middleSafe : Safe fn [.ifElse [] [
      .call (.declaration name),
      .call (.runtime (.cacheSet name targetResultKind)),
      .globalSet (2 * cacheIndex + 1) targetResultKind,
      .i32Const .uint32 1,
      .globalSet (2 * cacheIndex) .uint32]] :=
    safe_ifElse fn rfl branchSafe
  have prefixSafe : Safe fn [.globalGet (2 * cacheIndex) .uint32] :=
    safe_of_flat' fn (flat_globalGet fn (2 * cacheIndex) .uint32)
  have suffixSafe : Safe fn [.globalGet (2 * cacheIndex + 1) targetResultKind] :=
    safe_of_flat' fn (flat_globalGet fn (2 * cacheIndex + 1) targetResultKind)
  simpa using safe_append fn (safe_append fn prefixSafe middleSafe) suffixSafe

private theorem closureCandidateChain_safe (fn : Fir.Wasm.Function)
    {final : List Fir.Wasm.Instruction} (finalSafe : Safe fn final) :
    ∀ candidates : List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction),
      (∀ candidate ∈ candidates, Safe fn candidate.1 ∧ Safe fn candidate.2) →
        Safe fn (Fir.Wasm.compileClosureCandidateChainFrom final candidates)
  | [], _ => finalSafe
  | candidate :: rest, eachSafe => by
      have currentSafe := eachSafe candidate (by simp)
      have restSafe : ∀ row ∈ rest, Safe fn row.1 ∧ Safe fn row.2 := by
        intro row member
        exact eachSafe row (List.mem_cons_of_mem _ member)
      have restChainSafe := closureCandidateChain_safe fn finalSafe rest restSafe
      change Safe fn (candidate.1 ++
        [.ifElse candidate.2 (Fir.Wasm.compileClosureCandidateChainFrom final rest)])
      exact safe_append fn currentSafe.1
        (safe_ifElse fn currentSafe.2.1 restChainSafe.1)

private theorem closureCandidateAt_safe
    (fn : Fir.Wasm.Function) (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Fir.Wasm.Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (paramKinds : Array AbiKind) (fixed : Nat)
    (targetNameNe : target.name ≠ fn.name) (argumentFlat : Flat fn argumentCode)
    {matcher body : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileClosureCandidateAt declId closureId resultKind
      argumentCode argumentKinds target paramKinds fixed = some (matcher, body)) :
    Safe fn matcher ∧ Safe fn body := by
  unfold Fir.Wasm.compileClosureCandidateAt at compiled
  repeat (split at compiled <;> try simp at compiled)
  all_goals
    first
    | rcases compiled with ⟨_, _, matcherEq, bodyEq⟩
      subst matcher body
      exact ⟨closureMatcher_safe fn closureId target paramKinds fixed,
        closurePartialBody_safe fn declId closureId target paramKinds argumentKinds fixed
          resultKind argumentCode argumentFlat⟩
    | cases targetResultEq : Fir.Wasm.effectiveDeclarationResultKind? target with
      | none => simp [targetResultEq] at compiled
      | some targetResult =>
          by_cases incompatible : targetResult.leanCompatible resultKind = false
          · simp [targetResultEq, incompatible] at compiled
          · have compatible : targetResult.leanCompatible resultKind = true := by
              cases h : targetResult.leanCompatible resultKind <;> simp_all
            simp [targetResultEq, compatible] at compiled
            rcases compiled with ⟨_, matcherEq, bodyEq⟩
            subst matcher body
            exact ⟨closureMatcher_safe fn closureId target paramKinds fixed,
              closureDirectBody_safe fn declId closureId target paramKinds fixed
                argumentCode argumentFlat targetNameNe⟩

private theorem closureCandidatesForTarget_safe
    (fn : Fir.Wasm.Function) (program : Fir.LeanIR.ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Fir.Wasm.Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (targetNameNe : target.name ≠ fn.name)
    (argumentFlat : Flat fn argumentCode) :
    ∀ candidate ∈ Fir.Wasm.compileClosureCandidatesForTarget program declId closureId
      resultKind argumentCode argumentKinds target,
      Safe fn candidate.1 ∧ Safe fn candidate.2 := by
  intro candidate member
  unfold Fir.Wasm.compileClosureCandidatesForTarget at member
  cases parameterKinds : Fir.Wasm.declarationParameterKinds? program target with
  | none => simp [parameterKinds] at member
  | some paramKinds =>
      by_cases unsupported : argumentKinds.isEmpty || argumentKinds.size > paramKinds.size
      · simp [parameterKinds, unsupported] at member
      · simp only [parameterKinds, unsupported] at member
        obtain ⟨fixed, _, outputEq⟩ := List.mem_filterMap.mp member
        cases candidateOutput : Fir.Wasm.compileClosureCandidateAt declId closureId resultKind
            argumentCode argumentKinds target paramKinds fixed with
        | none => simp [candidateOutput] at outputEq
        | some pair =>
            have pairEq : pair = candidate := by simpa [candidateOutput] using outputEq
            rcases pair with ⟨matcher, body⟩
            subst candidate
            exact closureCandidateAt_safe fn declId closureId resultKind argumentCode
              argumentKinds target paramKinds fixed targetNameNe argumentFlat candidateOutput

private theorem closureCandidatesForEmptyTarget
    (program : Fir.LeanIR.ImpureProgram) (declId closureId : FVarId)
    (resultKind : AbiKind) (argumentCode : List Fir.Wasm.Instruction)
    (argumentKinds : Array AbiKind) (target : LCNF.Decl .impure)
    (targetParamsEmpty : target.params = #[]) :
    Fir.Wasm.compileClosureCandidatesForTarget program declId closureId resultKind
      argumentCode argumentKinds target = [] := by
  unfold Fir.Wasm.compileClosureCandidatesForTarget
  have parameterKinds : Fir.Wasm.declarationParameterKinds? program target = some #[] := by
    simp [Fir.Wasm.declarationParameterKinds?, targetParamsEmpty]
  rw [parameterKinds]
  cases count : argumentKinds.size with
  | zero =>
      have empty : argumentKinds = #[] := Array.eq_empty_of_size_eq_zero count
      simp [empty]
  | succ _ => simp

private theorem closureFallback_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Fir.Wasm.Instruction) (argumentKinds : Array AbiKind)
    (argumentFlat : Flat fn argumentCode)
    (other : ∀ k, 0 < k → Fir.Wasm.applyName k ≠ fn.name) :
    Safe fn (Fir.Wasm.compileClosureFallback context declId closureId resultKind
      argumentCode argumentKinds) := by
  unfold Fir.Wasm.compileClosureFallback
  by_cases needed : Fir.Wasm.needsApply context declId closureId resultKind argumentCode
      argumentKinds = true
  · rw [if_pos needed]
    have positive : 0 < argumentKinds.size := by
      simp only [Fir.Wasm.needsApply, Bool.and_eq_true] at needed
      have := needed.1.1.1.1
      simp only [Array.isEmpty, Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    refine safe_of_flat' fn (flat_append fn (flat_append fn (flat_localGet fn closureId) ?_)
      (flat_append fn (flat_declCall_other fn _ (other _ positive)) (flat_localSet fn declId)))
    intro instruction member
    obtain ⟨⟨original, kind⟩, pair, rfl⟩ := List.mem_map.mp member
    dsimp only
    split
    · exact flat_i32Const fn .tobject 0 _ (by simp)
    · exact argumentFlat _ (List.of_mem_zip pair).1
  · rw [if_neg needed]
    exact safe_of_flat' fn (flat_unreachable fn)

private theorem closureDispatch_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Fir.Wasm.Instruction) (argumentKinds : Array AbiKind)
    (unique : context.program.NamesUnique)
    (selfDecl : LCNF.Decl .impure)
    (selfFound : context.program.findDecl? fn.name = some selfDecl)
    (selfParamsEmpty : selfDecl.params = #[])
    (argumentFlat : Flat fn argumentCode)
    (genericDispatch : context.closureCandidates? = none ∧
      ∀ k, 0 < k → Fir.Wasm.applyName k ≠ fn.name) :
    Safe fn (Fir.Wasm.compileClosureDispatch context declId closureId resultKind
      argumentCode argumentKinds) := by
  unfold Fir.Wasm.compileClosureDispatch Fir.Wasm.Context.closureTargets
  rw [genericDispatch.1]
  apply safe_append fn
  · apply closureCandidateChain_safe fn (closureFallback_safe fn context declId closureId
      resultKind argumentCode argumentKinds argumentFlat genericDispatch.2)
    intro candidate member
    obtain ⟨target, targetMember, candidateMember⟩ := List.mem_flatMap.mp member
    have targetArrayMember : target ∈ context.program.decls := by simpa using targetMember
    by_cases targetNameEq : target.name = fn.name
    · have targetParamsEmpty := target_params_empty_of_name context.program unique fn.name
        selfDecl selfFound selfParamsEmpty target targetArrayMember targetNameEq
      rw [closureCandidatesForEmptyTarget context.program declId closureId resultKind
        argumentCode argumentKinds target targetParamsEmpty] at candidateMember
      simp at candidateMember
    · exact closureCandidatesForTarget_safe fn context.program declId closureId resultKind
        argumentCode argumentKinds target targetNameEq argumentFlat candidate candidateMember
  · exact safe_of_flat' fn (flat_localGet fn declId)

private theorem fap_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (selfDecl : LCNF.Decl .impure)
    (selfFound : context.program.findDecl? fn.name = some selfDecl)
    (selfParamsEmpty : selfDecl.params = #[])
    (declId : FVarId) (type : Expr) (name : Lean.Name)
    (args : Array (LCNF.Arg .impure)) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName := declId.name
      type
      value := .fap name args } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases targetLookup : context.program.findDecl? name with
    | none => simp [targetLookup] at compiled
    | some target =>
      by_cases cached : args.isEmpty && target.params.isEmpty
      · cases targetResult : Fir.Wasm.effectiveDeclarationResultKind? target with
        | none => simp [targetLookup, cached, targetResult] at compiled
        | some targetResultKind =>
          cases cacheIndex : context.cachedDeclarations.findIdx? (· == name) with
          | none => simp [targetLookup, cached, targetResult, cacheIndex] at compiled
          | some index =>
            simp [targetLookup, cached, targetResult, cacheIndex] at compiled
            simp only [pure, Except.pure, Except.ok.injEq] at compiled
            subst code
            exact cachedFap_safe fn name targetResultKind index
      · simp only [targetLookup, cached, Bool.false_eq_true, ↓reduceIte] at compiled
        cases arguments : Fir.Wasm.compileDeclarationArguments context target args with
        | error error => simp [arguments] at compiled
        | ok pair =>
          obtain ⟨argumentCode, argumentKinds⟩ := pair
          simp only [arguments] at compiled
          simp only [pure, Except.pure, Except.ok.injEq] at compiled
          subst code
          have argumentsFlat : Flat fn argumentCode :=
            compileDeclarationArguments_flat fn context target args arguments
          by_cases nameEq : name = fn.name
          · subst name
            have targetEq : target = selfDecl := by
              exact Option.some.inj (targetLookup.symm.trans selfFound)
            subst target
            have targetParamsEmpty : selfDecl.params.isEmpty = true := by
              simp [selfParamsEmpty]
            have argsNotEmpty : args.isEmpty = false := by
              cases argsEmpty : args.isEmpty <;> simp_all
            have argsSizePos : 0 < args.size := by
              by_cases sizeZero : args.size = 0
              · have argsEmpty : args.isEmpty = true := by simp [Array.isEmpty, sizeZero]
                simp [argsEmpty] at argsNotEmpty
              · exact Nat.pos_of_ne_zero sizeZero
            have argsArity : args.size ≠ selfDecl.params.size := by
              rw [selfParamsEmpty]
              exact Nat.ne_of_gt argsSizePos
            have impossible : Fir.Wasm.compileDeclarationArguments context selfDecl args =
                .error (.arityMismatch selfDecl.params.size args.size) := by
              unfold Fir.Wasm.compileDeclarationArguments
              have mismatch : (args.size != selfDecl.params.size) = true := by
                simp [bne_iff_ne, argsArity]
              rw [mismatch]
              rfl
            rw [impossible] at arguments
            cases arguments
          · exact safe_of_flat' fn
              (flat_append fn argumentsFlat (flat_declCall_other fn name nameEq))

private theorem fvar_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (unique : context.program.NamesUnique)
    (selfDecl : LCNF.Decl .impure)
    (selfFound : context.program.findDecl? fn.name = some selfDecl)
    (selfParamsEmpty : selfDecl.params = #[])
    (genericDispatch : context.closureCandidates? = none ∧
      ∀ k, 0 < k → Fir.Wasm.applyName k ≠ fn.name)
    (declId closureId : FVarId) (type : Expr) (args : Array (LCNF.Arg .impure))
    {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName := declId.name
      type
      value := .fvar closureId args } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases closure : Fir.Wasm.getLocal context closureId with
    | error error => simp [closure] at compiled
    | ok closurePair =>
      obtain ⟨closureInstruction, closureKind⟩ := closurePair
      cases arguments : Fir.Wasm.compileArgs context args with
      | error error => simp [closure, arguments] at compiled
      | ok argumentPair =>
        obtain ⟨argumentCode, argumentKinds⟩ := argumentPair
        by_cases empty : args.isEmpty = true
        · have argumentsEmpty : Fir.Wasm.compileArgs context args = .ok ([], #[]) := by
            have argsEq : args = #[] := by simpa using empty
            rw [argsEq]
            rfl
          have closureShape : closureInstruction = .localGet closureId := by
            unfold Fir.Wasm.getLocal at closure
            cases localKind : Fir.Wasm.findLocalKind? context.localKinds closureId with
            | none => simp [localKind] at closure
            | some localKind =>
              simp only [localKind, Except.ok.injEq, Prod.mk.injEq] at closure
              exact closure.1.symm
          have codeEq : code = [.localGet closureId] := by
            have h := compiled
            simp only [closure, argumentsEmpty, empty, closureShape, ↓reduceIte] at h
            exact (Except.ok.inj h).symm
          rw [codeEq]
          exact safe_of_flat' fn (flat_localGet fn closureId)
        · have nonempty : args.isEmpty = false := by
            cases h : args.isEmpty <;> simp_all
          have codeEq : code = Fir.Wasm.compileClosureDispatch context declId closureId
              resultKind argumentCode argumentKinds := by
            have h := compiled
            simp only [closure, arguments, nonempty, Bool.false_eq_true, ↓reduceIte] at h
            exact (Except.ok.inj h).symm
          rw [codeEq]
          exact closureDispatch_safe fn context declId closureId resultKind argumentCode
            argumentKinds unique selfDecl selfFound selfParamsEmpty
            (compileArgs_flat fn context args arguments) genericDispatch

private theorem literal_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name)
    (type : Expr) (literal : LCNF.LitValue) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .lit literal } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases accepts : resultKind.acceptsLiteral literal with
    | false => simp [accepts] at compiled
    | true =>
      have codeEq : code = Fir.Wasm.compileLiteral resultKind literal := by
        have h := compiled
        simp only [accepts, ↓reduceIte] at h
        exact (Except.ok.inj h).symm
      rw [codeEq]
      exact safe_of_flat' fn (compileLiteral_flat fn resultKind literal)

private theorem erased_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name)
    (type : Expr) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .erased } = .ok code) : Safe fn code := by
  have codeEq : code = [.i32Const .erased 0] := by
    have h := compiled
    simp [Fir.Wasm.compileLetValue, Fir.Wasm.letValueKind] at h
    exact (Except.ok.inj h).symm
  rw [codeEq]
  exact safe_of_flat' fn (flat_i32Const fn .erased 0)

private theorem getLocal_instruction
    (context : Fir.Wasm.Context) (id : FVarId)
    {instruction : Fir.Wasm.Instruction} {kind : AbiKind}
    (compiled : Fir.Wasm.getLocal context id = .ok (instruction, kind)) :
    instruction = .localGet id := by
  unfold Fir.Wasm.getLocal at compiled
  cases localKind : Fir.Wasm.findLocalKind? context.localKinds id with
  | none => simp [localKind] at compiled
  | some localKind =>
    simp only [localKind, Except.ok.injEq, Prod.mk.injEq] at compiled
    exact compiled.1.symm

private theorem ctor_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (info : LCNF.CtorInfo) (args : Array (LCNF.Arg .impure))
    {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .ctor info args } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases fits : Fir.Wasm.constructorTagFitsI32 info with
    | false => simp [fits] at compiled
    | true =>
      cases arguments : Fir.Wasm.compileArgs context args with
      | error error => simp [fits, arguments] at compiled
      | ok pair =>
        obtain ⟨argumentCode, argumentKinds⟩ := pair
        have codeEq : code = argumentCode ++ [
            .call (.runtime (.allocCtor info argumentKinds resultKind))] := by
          have h := compiled
          simp only [fits, arguments, ↓reduceIte] at h
          exact (Except.ok.inj h).symm
        rw [codeEq]
        exact safe_of_flat' fn (flat_append fn
          (compileArgs_flat fn context args arguments)
          (flat_runtimeCall fn (.allocCtor info argumentKinds resultKind)))

private theorem pap_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (name : Lean.Name) (args : Array (LCNF.Arg .impure))
    {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .pap name args } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases targetLookup : context.program.findDecl? name with
    | none => simp [targetLookup] at compiled
    | some target =>
      by_cases tooMany : args.size >= target.params.size
      · simp [targetLookup, tooMany] at compiled
      · have fixedLt : args.size < target.params.size := Nat.lt_of_not_ge tooMany
        cases arguments : Fir.Wasm.compilePartialArguments context target args with
        | error error => simp [targetLookup, tooMany, arguments] at compiled
        | ok pair =>
          obtain ⟨argumentCode, argumentKinds⟩ := pair
          have codeEq : code = argumentCode ++ [
              .call (.runtime (.partialApply name target.params.size args.size
                argumentKinds resultKind))] := by
            have h := compiled
            simp [targetLookup, tooMany, arguments] at h
            exact (Except.ok.inj h).symm
          rw [codeEq]
          exact safe_of_flat' fn (flat_append fn
            (compilePartialArguments_flat fn context target args arguments)
            (flat_runtimeCall fn (.partialApply name target.params.size args.size
              argumentKinds resultKind)))

private theorem oproj_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (index : Nat) (objectId : FVarId) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .oproj index objectId } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases object : Fir.Wasm.getLocal context objectId with
    | error error => simp [object] at compiled
    | ok pair =>
      obtain ⟨objectInstruction, objectKind⟩ := pair
      have objectShape := getLocal_instruction context objectId object
      have codeEq : code = [.localGet objectId,
          .call (.runtime (.objectProj index resultKind))] := by
        have h := compiled
        simp only [object, objectShape] at h
        exact (Except.ok.inj h).symm
      rw [codeEq]
      exact safe_of_flat' fn (flat_append fn (flat_localGet fn objectId)
        (flat_runtimeCall fn (.objectProj index resultKind)))

private theorem uproj_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (index : Nat) (objectId : FVarId) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .uproj index objectId } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases usize : (resultKind == .usize) with
    | false =>
      cases object : Fir.Wasm.getLocal context objectId with
      | error error => simp [object] at compiled
      | ok pair => simp [object, usize] at compiled
    | true =>
      have resultKindEq : resultKind = .usize := beq_iff_eq.mp usize
      cases object : Fir.Wasm.getLocal context objectId with
      | error error => simp [object] at compiled
      | ok pair =>
        obtain ⟨objectInstruction, objectKind⟩ := pair
        have objectShape := getLocal_instruction context objectId object
        have codeEq : code = [.localGet objectId,
            .call (.runtime (.usizeProj index))] := by
          have h := compiled
          simp only [resultKindEq, object, objectShape] at h
          exact (Except.ok.inj h).symm
        rw [codeEq]
        exact safe_of_flat' fn (flat_append fn (flat_localGet fn objectId)
          (flat_runtimeCall fn (.usizeProj index)))

private theorem sproj_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (width offset : Nat) (objectId : FVarId) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .sproj width offset objectId } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases object : Fir.Wasm.getLocal context objectId with
    | error error => simp [object] at compiled
    | ok pair =>
      obtain ⟨objectInstruction, objectKind⟩ := pair
      have objectShape := getLocal_instruction context objectId object
      have codeEq : code = [.localGet objectId,
          .call (.runtime (.scalarProj width offset resultKind))] := by
        have h := compiled
        simp only [object, objectShape] at h
        exact (Except.ok.inj h).symm
      rw [codeEq]
      exact safe_of_flat' fn (flat_append fn (flat_localGet fn objectId)
        (flat_runtimeCall fn (.scalarProj width offset resultKind)))

private theorem reset_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (count : Nat) (objectId : FVarId) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .reset count objectId } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  simp only [Fir.Wasm.letValueKind, Bind.bind, Except.bind, pure, Except.pure] at compiled
  cases object : Fir.Wasm.getLocal context objectId with
  | error error =>
      simp [object] at compiled
  | ok pair =>
    obtain ⟨objectInstruction, objectKind⟩ := pair
    have objectShape := getLocal_instruction context objectId object
    have codeEq : code = [.localGet objectId, .call (.runtime (.reset count))] := by
      have h := compiled
      simp only [object, objectShape] at h
      exact (Except.ok.inj h).symm
    rw [codeEq]
    exact safe_of_flat' fn (flat_append fn (flat_localGet fn objectId)
      (flat_runtimeCall fn (.reset count)))

private theorem unbox_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (objectId : FVarId) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .unbox objectId } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases object : Fir.Wasm.getLocal context objectId with
    | error error => simp [object] at compiled
    | ok pair =>
      obtain ⟨objectInstruction, objectKind⟩ := pair
      have objectShape := getLocal_instruction context objectId object
      have codeEq : code = [.localGet objectId,
          .call (.runtime (.unbox resultKind))] := by
        have h := compiled
        simp only [object, objectShape] at h
        exact (Except.ok.inj h).symm
      rw [codeEq]
      exact safe_of_flat' fn (flat_append fn (flat_localGet fn objectId)
        (flat_runtimeCall fn (.unbox resultKind)))

private theorem isShared_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (objectId : FVarId) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .isShared objectId } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases uint8 : (resultKind == .uint8) with
    | false =>
      cases object : Fir.Wasm.getLocal context objectId with
      | error error => simp [object] at compiled
      | ok pair => simp [object, uint8] at compiled
    | true =>
      cases object : Fir.Wasm.getLocal context objectId with
      | error error => simp [object] at compiled
      | ok pair =>
        obtain ⟨objectInstruction, objectKind⟩ := pair
        have objectShape := getLocal_instruction context objectId object
        have codeEq : code = [.localGet objectId, .call (.runtime .isShared)] := by
          have h := compiled
          simp only [uint8, object, objectShape] at h
          exact (Except.ok.inj h).symm
        rw [codeEq]
        exact safe_of_flat' fn (flat_append fn (flat_localGet fn objectId)
          (flat_runtimeCall fn .isShared))

private theorem reuse_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (type : Expr)
    (tokenId : FVarId) (info : LCNF.CtorInfo) (updateHeader : Bool)
    (args : Array (LCNF.Arg .impure)) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type
      value := .reuse tokenId info updateHeader args } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases kind : Fir.Wasm.checkedAbiKind type with
  | error error =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok resultKind =>
    simp only [Fir.Wasm.letValueKind, kind, Bind.bind, Except.bind] at compiled
    cases token : Fir.Wasm.getLocal context tokenId with
    | error error => simp [token] at compiled
    | ok tokenPair =>
      obtain ⟨tokenInstruction, tokenKind⟩ := tokenPair
      have tokenShape := getLocal_instruction context tokenId token
      cases arguments : Fir.Wasm.compileArgs context args with
      | error error => simp [token, arguments] at compiled
      | ok pair =>
        obtain ⟨argumentCode, argumentKinds⟩ := pair
        have codeEq : code = .localGet tokenId :: argumentCode ++ [
            .call (.runtime (.reuse info updateHeader argumentKinds resultKind))] := by
          have h := compiled
          simp only [token, tokenShape, arguments, List.cons_append] at h
          exact (Except.ok.inj h).symm
        rw [codeEq]
        let callCode : List Fir.Wasm.Instruction :=
          [.call (.runtime (.reuse info updateHeader argumentKinds resultKind))]
        have prefixFlat : Flat fn ([.localGet tokenId] ++ argumentCode) :=
          flat_append fn (flat_localGet fn tokenId) (compileArgs_flat fn context args arguments)
        have flat : Flat fn (([.localGet tokenId] ++ argumentCode) ++ callCode) :=
          flat_append fn prefixFlat
            (flat_runtimeCall fn (.reuse info updateHeader argumentKinds resultKind))
        exact safe_of_flat' fn (by simpa [List.cons_append, List.append_assoc] using flat)

private theorem box_value_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (declId : FVarId) (binderName : Lean.Name) (declType boxType : Expr)
    (scalarId : FVarId) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context {
      fvarId := declId
      binderName
      type := declType
      value := .box boxType scalarId } = .ok code) : Safe fn code := by
  unfold Fir.Wasm.compileLetValue at compiled
  cases result : Fir.Wasm.checkedAbiKind declType with
  | error error =>
    simp only [Fir.Wasm.letValueKind, result, Bind.bind, Except.bind] at compiled
    cases compiled
  | ok declaredKind =>
    simp only [Fir.Wasm.letValueKind, result, Bind.bind, Except.bind] at compiled
    simp only [pure, Except.pure] at compiled
    cases scalar : Fir.Wasm.getLocal context scalarId with
    | error error => simp [scalar] at compiled
    | ok scalarPair =>
      obtain ⟨scalarInstruction, scalarKind⟩ := scalarPair
      have scalarShape := getLocal_instruction context scalarId scalar
      cases annotation : Fir.Wasm.checkedAbiKind boxType with
      | error error =>
        simp [scalar, annotation] at compiled
      | ok annotationKind =>
        by_cases annotationEq : annotationKind = scalarKind
        · have mismatch : (annotationKind != scalarKind) = false := by simp [annotationEq]
          have codeEq : code = [.localGet scalarId,
              .call (.runtime (.box scalarKind
                (Fir.Wasm.boxResultKind boxType declaredKind)))] := by
            have h := compiled
            simp [scalar, scalarShape, annotation, annotationEq] at h
            exact h.symm
          rw [codeEq]
          exact safe_of_flat' fn (flat_append fn (flat_localGet fn scalarId)
            (flat_runtimeCall fn (.box scalarKind
              (Fir.Wasm.boxResultKind boxType declaredKind))))
        · have mismatch : (annotationKind != scalarKind) = true := by
            simp [bne_iff_ne, annotationEq]
          simp [scalar, annotation, mismatch] at compiled

private theorem compileLetValue_safe
    (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (unique : context.program.NamesUnique)
    (selfDecl : LCNF.Decl .impure)
    (selfFound : context.program.findDecl? fn.name = some selfDecl)
    (selfParamsEmpty : selfDecl.params = #[])
    (genericDispatch : context.closureCandidates? = none ∧
      ∀ k, 0 < k → Fir.Wasm.applyName k ≠ fn.name)
    (decl : LCNF.LetDecl .impure) {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileLetValue context decl = .ok code) : Safe fn code := by
  rcases decl with ⟨declId, binderName, type, value⟩
  cases value with
  | lit literal => exact literal_value_safe fn context declId binderName type literal compiled
  | erased => exact erased_value_safe fn context declId binderName type compiled
  | proj _ _ _ impossible => nomatch impossible
  | const _ _ _ impossible => nomatch impossible
  | fvar closureId args =>
    exact fvar_value_safe fn context unique selfDecl selfFound selfParamsEmpty
      genericDispatch declId closureId type args compiled
  | ctor info args => exact ctor_value_safe fn context declId binderName type info args compiled
  | oproj index objectId =>
    exact oproj_value_safe fn context declId binderName type index objectId compiled
  | uproj index objectId =>
    exact uproj_value_safe fn context declId binderName type index objectId compiled
  | sproj width offset objectId =>
    exact sproj_value_safe fn context declId binderName type width offset objectId compiled
  | fap name args =>
    exact fap_value_safe fn context selfDecl selfFound selfParamsEmpty
      declId type name args compiled
  | pap name args => exact pap_value_safe fn context declId binderName type name args compiled
  | reset count objectId =>
    exact reset_value_safe fn context declId binderName type count objectId compiled
  | reuse tokenId info updateHeader args =>
    exact reuse_value_safe fn context declId binderName type tokenId info updateHeader args compiled
  | box boxType scalarId =>
    exact box_value_safe fn context declId binderName type boxType scalarId compiled
  | unbox objectId =>
    exact unbox_value_safe fn context declId binderName type objectId compiled
  | isShared objectId =>
    exact isShared_value_safe fn context declId binderName type objectId compiled

private def GoodContext (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context) : Prop :=
  context.program.NamesUnique ∧
    ∃ selfDecl, context.program.findDecl? fn.name = some selfDecl ∧
      selfDecl.params = #[] ∧ context.closureCandidates? = none ∧
        ∀ k, 0 < k → Fir.Wasm.applyName k ≠ fn.name

private def CodeSafeProp (fn : Fir.Wasm.Function) (code : LCNF.Code .impure) : Prop :=
  ∀ context output, GoodContext fn context →
    Fir.Wasm.compileCode context code = .ok output → Safe fn output

private def AltSafeProp (fn : Fir.Wasm.Function) (alt : LCNF.Alt .impure) : Prop :=
  match alt with
  | .alt _ _ body _ | .ctorAlt _ body _ | .default body => CodeSafeProp fn body

private def CasesSafeProp (fn : Fir.Wasm.Function) (cases : LCNF.Cases .impure) : Prop :=
  ∀ alt ∈ cases.alts.toList, AltSafeProp fn alt

private def ArrayAltsSafeProp (fn : Fir.Wasm.Function)
    (alts : Array (LCNF.Alt .impure)) : Prop :=
  ∀ alt ∈ alts.toList, AltSafeProp fn alt

private def ListAltsSafeProp (fn : Fir.Wasm.Function)
    (alts : List (LCNF.Alt .impure)) : Prop :=
  ∀ alt ∈ alts, AltSafeProp fn alt

private theorem compileCode_jp_inv
    {ctx : Fir.Wasm.Context} {d : LCNF.FunDecl .impure} {k : LCNF.Code .impure}
    {code : List Fir.Wasm.Instruction}
    (ok : Fir.Wasm.compileCode ctx (.jp d k) = .ok code) :
    let joinCtx := { ctx with joins := (d.fvarId, d) :: ctx.joins }
    ∃ entryCode bodyCode,
      Fir.Wasm.compileCode joinCtx k = .ok entryCode ∧
      Fir.Wasm.compileCode joinCtx d.value = .ok bodyCode ∧
      code = .block d.fvarId entryCode :: bodyCode := by
  dsimp only
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp ok
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  let joinCtx := { ctx with joins := (d.fvarId, d) :: ctx.joins }
  cases entry : Fir.Wasm.compileCodeCore joinCtx k with
  | none => rw [entry] at core; cases core
  | some entryResult =>
    cases entryResult with
    | error error => rw [entry] at core; cases core
    | ok entryCode =>
      rw [entry] at core
      cases body : Fir.Wasm.compileCodeCore joinCtx d.value with
      | none => rw [body] at core; cases core
      | some bodyResult =>
        cases bodyResult with
        | error error => rw [body] at core; cases core
        | ok bodyCode =>
          rw [body] at core
          injection core with wrapped
          injection wrapped with codeEq
          exact ⟨entryCode, bodyCode,
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr entry,
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr body, codeEq.symm⟩

private theorem compileCode_jmp_inv
    {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    (ok : Fir.Wasm.compileCode ctx (.jmp j args) = .ok code) :
    Fir.Wasm.compileJump ctx j args = .ok code := by
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp ok
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only [Fir.Wasm.liftCompileResult] at core
  exact Option.some.inj core

private theorem compileCode_cases_inv
    {ctx : Fir.Wasm.Context} {cases : LCNF.Cases .impure}
    {code : List Fir.Wasm.Instruction}
    (ok : Fir.Wasm.compileCode ctx (.cases cases) = .ok code) :
    ∃ fallback,
      Fir.Wasm.compileCaseFallback ctx cases.alts.toList = .ok fallback ∧
      Fir.Wasm.compileCaseChain ctx cases.discr cases.alts.toList fallback = .ok code := by
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp ok
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases fallbackCore : Fir.Wasm.compileCaseFallbackWithM
      (Fir.Wasm.compileCodeCore ctx) cases.alts.toList with
  | none => rw [fallbackCore] at core; cases core
  | some fallbackResult =>
    cases fallbackResult with
    | error error => rw [fallbackCore] at core; cases core
    | ok fallback =>
      rw [fallbackCore] at core
      exact ⟨fallback,
        FirTalos.Concrete.compileCaseFallback_eq_ok_of_core fallbackCore,
        FirTalos.Concrete.compileCaseChain_eq_ok_of_core core⟩

private theorem compileJump_safe
    (fn : Fir.Wasm.Function) {context : Fir.Wasm.Context} {joinId : FVarId}
    {args : Array (LCNF.Arg .impure)} {code : List Fir.Wasm.Instruction}
    (compiled : Fir.Wasm.compileJump context joinId args = .ok code) : Safe fn code := by
  apply safe_of_flat' fn
  intro instruction member
  have jump := compileJump_flat fn compiled instruction member fn.name
  exact ⟨jump.2, jump.1⟩

private theorem caseTagTest_flat (fn : Fir.Wasm.Function)
    (mode : Fir.Wasm.CaseDiscriminatorMode) (discr : FVarId) (info : LCNF.CtorInfo) :
    Flat fn (Fir.Wasm.caseTagTest mode discr info) := by
  cases mode with
  | objectTag =>
    unfold Fir.Wasm.caseTagTest
    exact flat_append fn (flat_localGet fn discr) <| flat_append fn
      (flat_runtimeCall fn .getTag)
      (flat_i64Const fn .uint64 (UInt64.ofNat info.cidx))
  | scalarUInt8 =>
    unfold Fir.Wasm.caseTagTest
    exact flat_append fn (flat_localGet fn discr)
      (flat_i32Const fn .uint8 (UInt32.ofNat info.cidx))

private theorem caseTagEq_flat (fn : Fir.Wasm.Function)
    (mode : Fir.Wasm.CaseDiscriminatorMode) : Flat fn [Fir.Wasm.caseTagEq mode] := by
  cases mode with
  | objectTag =>
    apply singletonFlat
    · rfl
    · intro h
      cases h
  | scalarUInt8 =>
    apply singletonFlat
    · rfl
    · intro h
      cases h

private theorem caseChain_safe (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (discr : FVarId) (good : GoodContext fn context) :
    ∀ alts fallback output,
      Safe fn fallback →
      (∀ alt ∈ alts, AltSafeProp fn alt) →
      Fir.Wasm.compileCaseChain context discr alts fallback = .ok output → Safe fn output
  | [], fallback, output, fallbackSafe, _, compiled => by
      simp [Fir.Wasm.compileCaseChain, Fir.Wasm.compileCaseChainWith,
        Fir.Wasm.compileCaseChainWithM] at compiled
      have outputEq : output = fallback := (Except.ok.inj compiled).symm
      rw [outputEq]
      exact fallbackSafe
  | alt :: rest, fallback, output, fallbackSafe, eachSafe, compiled => by
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | default branch =>
          have tailSafe : ∀ row ∈ rest, AltSafeProp fn row := by
            intro row member
            exact eachSafe row (List.mem_cons_of_mem _ member)
          simp only [Fir.Wasm.compileCaseChain, Fir.Wasm.compileCaseChainWith,
            Fir.Wasm.compileCaseChainWithM] at compiled
          exact caseChain_safe fn context discr good rest fallback output fallbackSafe
            tailSafe compiled
      | ctorAlt info branch =>
          let mode := Fir.Wasm.caseDiscriminatorMode context discr
          have branchSafe : CodeSafeProp fn branch := by
            exact eachSafe (.ctorAlt info branch) (by simp)
          have tailSafe : ∀ row ∈ rest, AltSafeProp fn row := by
            intro row member
            exact eachSafe row (List.mem_cons_of_mem _ member)
          unfold Fir.Wasm.compileCaseChain Fir.Wasm.compileCaseChainWith at compiled
          rw [Fir.Wasm.compileCaseChainWithM.eq_def] at compiled
          cases fits : Fir.Wasm.caseConstructorTagFits mode info with
          | false => simp [mode, fits, Bind.bind, Except.bind] at compiled
          | true =>
            cases branchCompiled : Fir.Wasm.compileCode context branch with
            | error error => simp [mode, fits, branchCompiled, Bind.bind, Except.bind] at compiled
            | ok thenBody =>
              cases tailCompiled : Fir.Wasm.compileCaseChain context discr rest fallback with
              | error error =>
                have tailCore :
                    Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
                      (Fir.Wasm.caseDiscriminatorMode context discr) discr rest fallback =
                      .error error := by
                  simpa [Fir.Wasm.compileCaseChain, Fir.Wasm.compileCaseChainWith, mode]
                    using tailCompiled
                simp [mode, fits, branchCompiled, tailCore, Bind.bind, Except.bind] at compiled
              | ok elseBody =>
                have tailCore :
                    Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
                      (Fir.Wasm.caseDiscriminatorMode context discr) discr rest fallback =
                      .ok elseBody := by
                  simpa [Fir.Wasm.compileCaseChain, Fir.Wasm.compileCaseChainWith, mode]
                    using tailCompiled
                simp [mode, fits, branchCompiled, tailCore, Bind.bind, Except.bind] at compiled
                have branchProof := branchSafe context thenBody good branchCompiled
                have tailProof := caseChain_safe fn context discr good rest fallback elseBody
                  fallbackSafe tailSafe tailCompiled
                have prefixFlat : Flat fn
                    (Fir.Wasm.caseTagTest mode discr info ++ [Fir.Wasm.caseTagEq mode]) :=
                  flat_append fn (caseTagTest_flat fn mode discr info)
                    (caseTagEq_flat fn mode)
                have wholeSafe := safe_append fn (safe_of_flat' fn prefixFlat)
                  (safe_ifElse fn branchProof.1 tailProof.1)
                have outputEq : output =
                    Fir.Wasm.caseTagTest mode discr info ++
                      [Fir.Wasm.caseTagEq mode, .ifElse thenBody elseBody] := by
                  exact (Except.ok.inj compiled).symm
                rw [outputEq]
                simpa [List.append_assoc] using wholeSafe

private theorem caseFallback_safe (fn : Fir.Wasm.Function) (context : Fir.Wasm.Context)
    (good : GoodContext fn context) :
    ∀ alts fallback,
      (∀ alt ∈ alts, AltSafeProp fn alt) →
      Fir.Wasm.compileCaseFallback context alts = .ok fallback → Safe fn fallback
  | alts, fallback, eachSafe, compiled => by
      unfold Fir.Wasm.compileCaseFallback at compiled
      unfold Fir.Wasm.compileCaseFallbackWithM at compiled
      generalize foundEq : alts.find? Fir.Wasm.isDefaultAlt = found at compiled ⊢
      cases found with
      | none =>
        have fallbackEq : fallback = [.unreachable] := (Except.ok.inj compiled).symm
        rw [fallbackEq]
        exact safe_of_flat' fn (flat_unreachable fn)
      | some alt =>
        cases alt with
        | alt _ _ _ impossible => nomatch impossible
        | ctorAlt info branch =>
          have defaultTrue : Fir.Wasm.isDefaultAlt (.ctorAlt info branch) = true := by
            exact List.find?_some foundEq
          simp [Fir.Wasm.isDefaultAlt] at defaultTrue
        | default branch =>
          have branchMember : LCNF.Alt.default branch ∈ alts :=
            List.mem_of_find?_eq_some foundEq
          have branchSafe : CodeSafeProp fn branch :=
            eachSafe (.default branch) branchMember
          simp only at compiled
          exact branchSafe context fallback good compiled

private theorem code_safe (fn : Fir.Wasm.Function) (code : LCNF.Code .impure) :
    CodeSafeProp fn code := by
  refine LCNF.Code.rec
    (motive_1 := fun alt => AltSafeProp fn alt)
    (motive_2 := fun decl => CodeSafeProp fn decl.value)
    (motive_3 := fun cases => CasesSafeProp fn cases)
    (motive_4 := fun code => CodeSafeProp fn code)
    (motive_5 := fun alts => ArrayAltsSafeProp fn alts)
    (motive_6 := fun alts => ListAltsSafeProp fn alts)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ code
  · intro ctorName params branch impossible branchSafe
    exact branchSafe
  · intro info branch impossible branchSafe
    exact branchSafe
  · intro branch branchSafe
    exact branchSafe
  · intro fvarId binderName params type body bodySafe
    exact bodySafe
  · intro typeName resultType discr alts altsSafe alt member
    have memberList : alt ∈ alts.toList := by simpa only [LCNF.Cases.alts] using member
    exact altsSafe alt memberList
  · intro decl continuation continuationSafe context output good compiled
    rcases good with ⟨unique, selfDecl, selfFound, selfParamsEmpty, genericDispatch⟩
    obtain ⟨valueCode, restCode, valueCompiled, restCompiled, codeEq⟩ :=
      Fir.Wasm.compileCode_let_inv compiled
    have valueSafe := compileLetValue_safe fn context unique selfDecl selfFound
      selfParamsEmpty genericDispatch decl valueCompiled
    have goodContext : GoodContext fn context :=
      ⟨unique, selfDecl, selfFound, selfParamsEmpty, genericDispatch⟩
    have restSafe := continuationSafe context restCode goodContext restCompiled
    rw [codeEq]
    exact safe_append fn (safe_append fn valueSafe (safe_of_flat' fn
      (flat_localSet fn decl.fvarId))) restSafe
  · intro decl continuation impossible declSafe continuationSafe context output good compiled
    cases impossible
  · intro decl continuation declSafe continuationSafe context output good compiled
    obtain ⟨entryCode, bodyCode, entryCompiled, bodyCompiled, codeEq⟩ :=
      compileCode_jp_inv compiled
    let joinContext : Fir.Wasm.Context :=
      { context with joins := (decl.fvarId, decl) :: context.joins }
    have goodJoin : GoodContext fn joinContext := by
      rcases good with ⟨unique, selfDecl, selfFound, selfParamsEmpty, genericDispatch⟩
      refine ⟨unique, selfDecl, selfFound, selfParamsEmpty, ?_⟩
      simpa [joinContext] using genericDispatch
    have entrySafe := continuationSafe joinContext entryCode goodJoin entryCompiled
    have bodySafe := declSafe joinContext bodyCode goodJoin bodyCompiled
    rw [codeEq]
    exact safe_append fn (safe_block fn decl.fvarId entrySafe.1) bodySafe
  · intro joinId args context output good compiled
    exact compileJump_safe fn (compileCode_jmp_inv compiled)
  · intro cases casesSafe context output good compiled
    obtain ⟨fallback, fallbackCompiled, chainCompiled⟩ := compileCode_cases_inv compiled
    have altsSafe : ∀ alt ∈ cases.alts.toList, AltSafeProp fn alt :=
      fun alt member => casesSafe alt (by simpa only [Array.mem_toList_iff] using member)
    have fallbackSafe := caseFallback_safe fn context good cases.alts.toList fallback
      altsSafe fallbackCompiled
    exact caseChain_safe fn context cases.discr good cases.alts.toList fallback output
      fallbackSafe altsSafe chainCompiled
  · intro fvarId context output good compiled
    have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at core
    simp only at core
    cases localValue : Fir.Wasm.getLocal context fvarId with
    | error error =>
      simp [localValue, Fir.Wasm.liftCompileResult] at core
      cases core
    | ok pair =>
      obtain ⟨instruction, kind⟩ := pair
      have instructionEq := getLocal_instruction context fvarId localValue
      simp only [localValue, Fir.Wasm.liftCompileResult] at core
      have codeEq : output = [instruction, .ret] := by
        have h := Option.some.inj core
        exact (Except.ok.inj h).symm
      rw [codeEq]
      have localFlat : Flat fn [instruction] := by
        rw [instructionEq]
        exact flat_localGet fn fvarId
      exact safe_of_flat' fn (flat_append fn localFlat
        (singletonFlat fn .ret rfl (by intro h; cases h)))
  · intro type context output good compiled
    rw [Fir.Wasm.compileCode_unreach] at compiled
    have codeEq : output = [.unreachable] := (Except.ok.inj compiled).symm
    rw [codeEq]
    exact safe_of_flat' fn (flat_unreachable fn)
  · intro objectId index arg continuation impossible continuationSafe context output good compiled
    have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at core
    simp only at core
    cases object : Fir.Wasm.getLocal context objectId with
    | error error =>
      simp only [object, Fir.Wasm.liftCompileResult] at core
      cases core
    | ok objectPair =>
      obtain ⟨objectInstruction, objectKind⟩ := objectPair
      cases field : Fir.Wasm.compileArg context arg with
      | error error =>
        simp only [object, field, Fir.Wasm.liftCompileResult] at core
        cases core
      | ok fieldPair =>
        obtain ⟨fieldCode, fieldKind⟩ := fieldPair
        cases restCore : Fir.Wasm.compileCodeCore context continuation with
        | none =>
          simp only [object, field, restCore, Fir.Wasm.liftCompileResult] at core
          cases core
        | some restResult =>
          cases restResult with
          | error error =>
            simp only [object, field, restCore, Fir.Wasm.liftCompileResult] at core
            cases core
          | ok restCode =>
            have restCompiled : Fir.Wasm.compileCode context continuation = .ok restCode :=
              Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restCore
            have compiledShape := Fir.Wasm.compileCode_oset (index := index) object field restCompiled
            have codeEq : output = objectInstruction :: fieldCode ++
                [.call (.runtime (.objectSet index fieldKind))] ++ restCode := by
              rw [compiledShape] at compiled
              exact (Except.ok.inj compiled).symm
            have restSafe := continuationSafe context restCode good restCompiled
            have objectFlat : Flat fn [objectInstruction] := by
              rw [getLocal_instruction context objectId object]
              exact flat_localGet fn objectId
            have fieldCallFlat : Flat fn (fieldCode ++
                [.call (.runtime (.objectSet index fieldKind))]) :=
              flat_append fn (compileArg_flat fn context arg field)
                (flat_runtimeCall fn (.objectSet index fieldKind))
            have prefixFlat : Flat fn
                (([objectInstruction] ++ fieldCode) ++
                  [.call (.runtime (.objectSet index fieldKind))]) := by
              simpa [List.append_assoc] using
                flat_append fn objectFlat fieldCallFlat
            rw [codeEq]
            have assembled := safe_append fn (safe_of_flat' fn prefixFlat) restSafe
            simpa [List.cons_append, List.append_assoc] using assembled
  · intro objectId index fieldId continuation impossible continuationSafe context output good compiled
    have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at core
    simp only at core
    cases object : Fir.Wasm.getLocal context objectId with
    | error error =>
      simp only [object, Fir.Wasm.liftCompileResult] at core
      cases core
    | ok objectPair =>
      obtain ⟨objectInstruction, objectKind⟩ := objectPair
      cases field : Fir.Wasm.getLocal context fieldId with
      | error error =>
        simp only [object, field, Fir.Wasm.liftCompileResult] at core
        cases core
      | ok fieldPair =>
        obtain ⟨fieldInstruction, fieldKind⟩ := fieldPair
        cases restCore : Fir.Wasm.compileCodeCore context continuation with
        | none =>
          simp only [object, field, restCore, Fir.Wasm.liftCompileResult] at core
          cases core
        | some restResult =>
          cases restResult with
          | error error =>
            simp only [object, field, restCore, Fir.Wasm.liftCompileResult] at core
            cases core
          | ok restCode =>
            have restCompiled : Fir.Wasm.compileCode context continuation = .ok restCode :=
              Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restCore
            have compiledShape := Fir.Wasm.compileCode_uset (index := index) object field restCompiled
            have codeEq : output = [objectInstruction, fieldInstruction,
                .call (.runtime (.usizeSet index))] ++ restCode := by
              rw [compiledShape] at compiled
              exact (Except.ok.inj compiled).symm
            have restSafe := continuationSafe context restCode good restCompiled
            have objectFlat : Flat fn [objectInstruction] := by
              rw [getLocal_instruction context objectId object]
              exact flat_localGet fn objectId
            have fieldFlat : Flat fn [fieldInstruction] := by
              rw [getLocal_instruction context fieldId field]
              exact flat_localGet fn fieldId
            have prefixFlat : Flat fn
                ([objectInstruction, fieldInstruction] ++
                  [.call (.runtime (.usizeSet index))]) := by
              exact flat_append fn (flat_append fn objectFlat fieldFlat)
                (flat_runtimeCall fn (.usizeSet index))
            rw [codeEq]
            exact safe_append fn (safe_of_flat' fn prefixFlat) restSafe
  · intro objectId width offset fieldId type continuation impossible continuationSafe context output good compiled
    have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at core
    simp only at core
    cases object : Fir.Wasm.getLocal context objectId with
    | error error =>
      simp only [object, Fir.Wasm.liftCompileResult] at core
      cases core
    | ok objectPair =>
      obtain ⟨objectInstruction, objectKind⟩ := objectPair
      cases field : Fir.Wasm.getLocal context fieldId with
      | error error =>
        simp only [object, field, Fir.Wasm.liftCompileResult] at core
        cases core
      | ok fieldPair =>
        obtain ⟨fieldInstruction, fieldKind⟩ := fieldPair
        cases restCore : Fir.Wasm.compileCodeCore context continuation with
        | none =>
          simp only [object, field, restCore, Fir.Wasm.liftCompileResult] at core
          cases core
        | some restResult =>
          cases restResult with
          | error error =>
            simp only [object, field, restCore, Fir.Wasm.liftCompileResult] at core
            cases core
          | ok restCode =>
            have restCompiled : Fir.Wasm.compileCode context continuation = .ok restCode :=
              Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restCore
            have compiledShape := Fir.Wasm.compileCode_sset (width := width) (offset := offset)
              (type := type) object field restCompiled
            have codeEq : output = [objectInstruction, fieldInstruction,
                .call (.runtime (.scalarSet width offset fieldKind))] ++ restCode := by
              rw [compiledShape] at compiled
              exact (Except.ok.inj compiled).symm
            have restSafe := continuationSafe context restCode good restCompiled
            have objectFlat : Flat fn [objectInstruction] := by
              rw [getLocal_instruction context objectId object]
              exact flat_localGet fn objectId
            have fieldFlat : Flat fn [fieldInstruction] := by
              rw [getLocal_instruction context fieldId field]
              exact flat_localGet fn fieldId
            have prefixFlat : Flat fn
                ([objectInstruction, fieldInstruction] ++
                  [.call (.runtime (.scalarSet width offset fieldKind))]) := by
              exact flat_append fn (flat_append fn objectFlat fieldFlat)
                (flat_runtimeCall fn (.scalarSet width offset fieldKind))
            rw [codeEq]
            exact safe_append fn (safe_of_flat' fn prefixFlat) restSafe
  · intro objectId tag continuation impossible continuationSafe context output good compiled
    have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at core
    simp only at core
    cases object : Fir.Wasm.getLocal context objectId with
    | error error =>
      simp only [object, Fir.Wasm.liftCompileResult] at core
      cases core
    | ok objectPair =>
      obtain ⟨objectInstruction, objectKind⟩ := objectPair
      cases restCore : Fir.Wasm.compileCodeCore context continuation with
      | none =>
        simp only [object, restCore, Fir.Wasm.liftCompileResult] at core
        cases core
      | some restResult =>
        cases restResult with
        | error error =>
          simp only [object, restCore, Fir.Wasm.liftCompileResult] at core
          cases core
        | ok restCode =>
          have restCompiled : Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restCore
          have compiledShape := Fir.Wasm.compileCode_setTag (tag := tag) object restCompiled
          have codeEq : output = [objectInstruction,
              .call (.runtime (.setTag tag))] ++ restCode := by
            rw [compiledShape] at compiled
            exact (Except.ok.inj compiled).symm
          have restSafe := continuationSafe context restCode good restCompiled
          have objectFlat : Flat fn [objectInstruction] := by
            rw [getLocal_instruction context objectId object]
            exact flat_localGet fn objectId
          have prefixFlat : Flat fn
              ([objectInstruction] ++ [.call (.runtime (.setTag tag))]) :=
            flat_append fn objectFlat (flat_runtimeCall fn (.setTag tag))
          rw [codeEq]
          exact safe_append fn (safe_of_flat' fn prefixFlat) restSafe
  · intro objectId amount check persistent continuation impossible continuationSafe context output good compiled
    cases persistent with
    | false =>
      have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
      rw [Fir.Wasm.compileCodeCore.eq_def] at core
      simp only at core
      cases restCore : Fir.Wasm.compileCodeCore context continuation with
      | none =>
        simp only [restCore, Fir.Wasm.liftCompileResult] at core
        cases core
      | some restResult =>
        cases restResult with
        | error error =>
          simp only [restCore, Fir.Wasm.liftCompileResult] at core
          cases core
        | ok restCode =>
          cases object : Fir.Wasm.getLocal context objectId with
          | error error =>
            simp only [object, restCore, Fir.Wasm.liftCompileResult] at core
            cases core
          | ok objectPair =>
            obtain ⟨objectInstruction, objectKind⟩ := objectPair
            have restCompiled : Fir.Wasm.compileCode context continuation = .ok restCode :=
              Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restCore
            have compiledShape := Fir.Wasm.compileCode_inc
              (amount := amount) (check := check) object restCompiled
            have codeEq : output = [objectInstruction,
                .call (.runtime (.inc amount check))] ++ restCode := by
              rw [compiledShape] at compiled
              exact (Except.ok.inj compiled).symm
            have restSafe := continuationSafe context restCode good restCompiled
            have objectFlat : Flat fn [objectInstruction] := by
              rw [getLocal_instruction context objectId object]
              exact flat_localGet fn objectId
            have prefixFlat : Flat fn
                ([objectInstruction] ++ [.call (.runtime (.inc amount check))]) :=
              flat_append fn objectFlat (flat_runtimeCall fn (.inc amount check))
            rw [codeEq]
            exact safe_append fn (safe_of_flat' fn prefixFlat) restSafe
    | true =>
      rw [Fir.Wasm.compileCode_inc_persistent_eq] at compiled
      exact continuationSafe context output good compiled
  · intro objectId amount check persistent objectFields? continuation impossible continuationSafe context output good compiled
    cases persistent with
    | false =>
      have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
      rw [Fir.Wasm.compileCodeCore.eq_def] at core
      simp only at core
      cases restCore : Fir.Wasm.compileCodeCore context continuation with
      | none =>
        simp only [restCore, Fir.Wasm.liftCompileResult] at core
        cases core
      | some restResult =>
        cases restResult with
        | error error =>
          simp only [restCore, Fir.Wasm.liftCompileResult] at core
          cases core
        | ok restCode =>
          cases object : Fir.Wasm.getLocal context objectId with
          | error error =>
            simp only [object, restCore, Fir.Wasm.liftCompileResult] at core
            cases core
          | ok objectPair =>
            obtain ⟨objectInstruction, objectKind⟩ := objectPair
            have restCompiled : Fir.Wasm.compileCode context continuation = .ok restCode :=
              Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restCore
            have compiledShape := Fir.Wasm.compileCode_dec
              (amount := amount) (check := check) (objectFields? := objectFields?) object restCompiled
            have codeEq : output = [objectInstruction,
                .call (.runtime (.dec amount check objectFields?))] ++ restCode := by
              rw [compiledShape] at compiled
              exact (Except.ok.inj compiled).symm
            have restSafe := continuationSafe context restCode good restCompiled
            have objectFlat : Flat fn [objectInstruction] := by
              rw [getLocal_instruction context objectId object]
              exact flat_localGet fn objectId
            have prefixFlat : Flat fn
                ([objectInstruction] ++
                  [.call (.runtime (.dec amount check objectFields?))]) :=
              flat_append fn objectFlat
                (flat_runtimeCall fn (.dec amount check objectFields?))
            rw [codeEq]
            exact safe_append fn (safe_of_flat' fn prefixFlat) restSafe
    | true =>
      rw [Fir.Wasm.compileCode_dec_persistent_eq] at compiled
      exact continuationSafe context output good compiled
  · intro objectId continuation impossible continuationSafe context output good compiled
    have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at core
    simp only at core
    cases object : Fir.Wasm.getLocal context objectId with
    | error error =>
      simp only [object, Fir.Wasm.liftCompileResult] at core
      cases core
    | ok objectPair =>
      obtain ⟨objectInstruction, objectKind⟩ := objectPair
      cases restCore : Fir.Wasm.compileCodeCore context continuation with
      | none =>
        simp only [object, restCore, Fir.Wasm.liftCompileResult] at core
        cases core
      | some restResult =>
        cases restResult with
        | error error =>
          simp only [object, restCore, Fir.Wasm.liftCompileResult] at core
          cases core
        | ok restCode =>
          have restCompiled : Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restCore
          have compiledShape := Fir.Wasm.compileCode_delete object restCompiled
          have codeEq : output = [objectInstruction,
              .call (.runtime .delete)] ++ restCode := by
            rw [compiledShape] at compiled
            exact (Except.ok.inj compiled).symm
          have restSafe := continuationSafe context restCode good restCompiled
          have objectFlat : Flat fn [objectInstruction] := by
            rw [getLocal_instruction context objectId object]
            exact flat_localGet fn objectId
          have prefixFlat : Flat fn
              ([objectInstruction] ++ [.call (.runtime .delete)]) :=
            flat_append fn objectFlat (flat_runtimeCall fn .delete)
          rw [codeEq]
          exact safe_append fn (safe_of_flat' fn prefixFlat) restSafe
  · intro alts listSafe alt member
    exact listSafe alt member
  · intro alt member
    simp at member
  · intro head tail headSafe tailSafe alt member
    rcases List.mem_cons.mp member with same | member
    · subst alt
      exact headSafe
    · exact tailSafe alt member

private theorem programFindDecl_of_member_unique
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    (unique : program.NamesUnique) (member : decl ∈ program.decls) :
    program.findDecl? decl.name = some decl := by
  have namesNodup : (program.decls.toList.map (·.name)).Nodup := by
    simpa [Fir.LeanIR.Program.NamesUnique, List.nodup_iff_pairwise_ne,
      List.pairwise_map] using unique
  obtain ⟨before, after, decomposition, _⟩ :=
    List.eq_append_cons_of_mem (Array.mem_toList_iff.mpr member)
  have namesUnique := namesNodup
  simp only [decomposition, List.map_append, List.map_cons] at namesUnique
  have parts := List.nodup_append.mp namesUnique
  apply Array.find?_eq_some_iff_append.mpr
  refine ⟨by simp, before.toArray, after.toArray, ?_, ?_⟩
  · apply Array.toList_inj.mp
    simp [decomposition, List.append_assoc]
  · intro other otherMember
    have inPrefix : other ∈ before := by simpa using otherMember
    have nameNe : other.name ≠ decl.name := by
      intro same
      have inPrefixName : other.name ∈ before.map (·.name) :=
        List.mem_map.mpr ⟨other, inPrefix, rfl⟩
      exact parts.2.2 other.name inPrefixName decl.name (by simp) same
    simp [nameNe]

/-- Validated lowerings preserve unique source declaration names. -/
private theorem source_names_unique_of_lower_valid
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    (lowered : Fir.Wasm.lower program = .ok module)
    (valid : Fir.Wasm.validateModule module = .ok ()) : program.NamesUnique :=
  FirTalos.Concrete.namesUnique_of_lower_namesNodup lowered
    (FirTalos.Concrete.declarationNames_nodup_of_validateModule valid)

mutual
private theorem selfCall_of_containsOne (fn : Fir.Wasm.Function) (i : Fir.Wasm.Instruction)
    (h : instructionContainsDirectSelfTailCall fn i = true) : fn.name ∈ i.declarationCalls := by
  cases i <;> first
    | (simp [instructionContainsDirectSelfTailCall] at h; done)
    | skip
  case block body | loop body =>
    simp only [instructionContainsDirectSelfTailCall] at h
    exact selfCall_of_contains fn body h
  case ifElse a b =>
    simp only [instructionContainsDirectSelfTailCall, Bool.or_eq_true] at h
    exact List.mem_append.mpr (h.imp (selfCall_of_contains fn a) (selfCall_of_contains fn b))
termination_by sizeOf i

/-- A function that has a tail call of itself calls itself. -/
private theorem selfCall_of_contains (fn : Fir.Wasm.Function) (code : List Fir.Wasm.Instruction)
    (h : containsDirectSelfTailCall fn code = true) :
    fn.name ∈ Fir.Wasm.Instruction.declarationCallsCode code := by
  match code with
  | [] => simp [containsDirectSelfTailCall] at h
  | i :: rest =>
    by_cases self : i = .call (.declaration fn.name)
    · subst self
      simp [Fir.Wasm.Instruction.declarationCallsCode, Fir.Wasm.Instruction.declarationCalls]
    · rw [contains_cons_selfFree fn i rest self, Bool.or_eq_true] at h
      exact List.mem_append.mpr (h.imp (selfCall_of_containsOne fn i) (selfCall_of_contains fn rest))
termination_by sizeOf code
end

/-- An initializer function emitted from a valid lowering cannot be rewritten
by the tail-call pass. -/
theorem initializer_rewriteFunction_identity_of_lower_validate
    {program : ImpureProgram} {module : Fir.Wasm.Module} {function : Fir.Wasm.Function}
    (lowered : Fir.Wasm.lower program = .ok module)
    (valid : Fir.Wasm.validateModule module = .ok ())
    (member : function ∈ module.functions)
    (initializer : function.name ∈ module.initializers) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction function).1 = function := by
  have functionParamsEmpty := initializerFunctionParamsEmpty valid member initializer
  obtain ⟨declared, _, rows, _, fresh, _, made⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp lowered
  replace fresh := Fir.Wasm.applyFunctions_fresh (targets := program.decls) (functions := declared) fresh
  have functions : module.functions = declared ++
      Fir.Wasm.applyFunctions program program.decls declared := by rw [made]; rfl
  have memberDeclared : function ∈ declared := by
    rw [functions] at member
    rcases Array.mem_append.mp member with member | member
    · exact member
    · obtain ⟨n, rfl⟩ := Fir.Wasm.mem_applyFunctions member
      simp [Fir.Wasm.applyFunction] at functionParamsEmpty
  obtain ⟨sourceDecl, sourceMember, row⟩ :=
    Fir.Compiler.Coverage.filterMapM_source_of_mem rows memberDeclared
  by_cases reserved : ∃ k, 0 < k ∧ Fir.Wasm.applyName k = function.name
  · obtain ⟨k, positive, name⟩ := reserved
    unfold Fir.Wasm.Emit.TailCall.rewriteFunction
    cases self : containsDirectSelfTailCall function function.body with
    | false => simp
    | true =>
      have called := selfCall_of_contains function function.body self
      rw [← name] at called
      have generated := Fir.Wasm.applyFunction_of_called (program := program)
        (targets := program.decls) memberDeclared positive called
      have absent := Array.find?_eq_none.mp (fresh _ generated) sourceDecl sourceMember
      exact absurd (beq_iff_eq.mpr
        ((Fir.Compiler.Coverage.lowerDecl_success_name row).1.symm.trans name.symm)) absent
  cases sourceCode : sourceDecl.value with
  | extern metadata =>
      unfold Fir.Wasm.lowerDeclWithClosureCandidates at row
      rw [sourceCode] at row
      simp only [pure, Except.pure] at row
      have impossible : (none : Option Fir.Wasm.Function) = some function := by
        injection row
      cases impossible
  | code code =>
      obtain ⟨params, collected, refined, body, results, paramsAdded, collectedOk,
        refinedOk, bodyCompiled, resultEq, nameEq, paramsEq, resultsEq, localsEq, bodyEq⟩ :=
        Fir.Compiler.Coverage.lowerDecl_code_success_fields sourceCode row
      have functionParams : function.params = #[] :=
        Array.empty_of_isEmpty functionParamsEmpty
      have addedParamsEmpty : params.reverse.toArray = #[] := by
        rw [← paramsEq]
        exact functionParams
      have paramsEmpty : params = [] := by
        have reverseEmpty : params.reverse = [] := by
          have := congrArg Array.toList addedParamsEmpty
          simpa using this
        simpa using reverseEmpty
      have sourceParamsEmpty := addDeclarationParams_empty_of_params_empty paramsAdded paramsEmpty
      have unique := source_names_unique_of_lower_valid lowered valid
      have selfFound : program.findDecl? function.name = some sourceDecl := by
        rw [nameEq]
        exact programFindDecl_of_member_unique unique sourceMember
      let context : Fir.Wasm.Context := {
        program
        localKinds := params.reverse ++ refined.reverse
        joins := []
        cachedDeclarations := Fir.Wasm.cachedDeclarationNames program
        closureCandidates? := none }
      have good : GoodContext function context := by
        refine ⟨unique, sourceDecl, ?_, sourceParamsEmpty, rfl,
          fun k positive same => reserved ⟨k, positive, same⟩⟩
        simpa [context] using selfFound
      have bodySafe : Safe function body := by
        exact (code_safe function code) context body good bodyCompiled
      have bodyEq' : function.body = body := by
        exact bodyEq
      have safeFunction : Safe function function.body := by simpa [bodyEq'] using bodySafe
      unfold Fir.Wasm.Emit.TailCall.rewriteFunction
      simp [safeFunction.1]

end FirTalos.ExportRoutingRefinement.Initializer
