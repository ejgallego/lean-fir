import FirTalos.ConcreteFinalLcnfTyping
import Batteries.Tactic.OpenPrivate

/-! The ABI fold and the validator's declaration row coincide on externals, including void parameters. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

def slot (row : Array AbiKind) (type : Expr) : Except AbiError (Array AbiKind) := do
  match ← abiKind? type with
  | some kind => return row.push kind
  | none => return row.push .erased

theorem fold {ps : List (LCNF.Param .impure)} {ks : List AbiKind}
    (ext : ∃ metadata, callee.value = .extern metadata)
    (known : ps.mapM (declarationParamKind? program callee) = some ks)
    (acc : Array AbiKind) :
    (ps.map (·.type)).foldlM slot acc = .ok (acc ++ ks.toArray) := by
  obtain ⟨metadata,ext⟩ := ext
  induction ps generalizing ks acc with
  | nil =>
    simp at known
    subst ks
    simp [pure,Except.pure]
  | cons p ps ih =>
    cases x : declarationParamKind? program callee p with
    | none => simp [x] at known
    | some k =>
      cases y : ps.mapM (declarationParamKind? program callee) with
      | none => simp [x,y] at known
      | some rest =>
        simp [x,y] at known
        subst ks
        have first : slot acc p.type = .ok (acc.push k) := by
          unfold declarationParamKind? at x
          cases h : abiKind? p.type with
          | error => simp [h] at x
          | ok k' =>
            cases k' <;> simp [h,erasedOnlyParameter,ext] at x <;>
              subst k <;> simp [slot,h,Bind.bind,Except.bind,pure,Except.pure]
        simp only [List.map_cons, List.foldlM_cons, first, Bind.bind, Except.bind]
        rw [ih y]
        simp

theorem signature {ks : Array AbiKind} {k : AbiKind}
    (ext : ∃ metadata, callee.value = .extern metadata)
    (known : declarationParameterKinds? program callee = some ks)
    (result : effectiveDeclarationResultKind? callee = some k) :
    ExternalTypes.signature { params := callee.params.map (·.type), result := callee.type } =
      .ok {params := ks, results := #[k]} := by
  have abi : abiKind? callee.type = .ok (some k) := by
    obtain ⟨_,h⟩ := ext
    cases t : abiKind? callee.type with
    | error => simp [effectiveDeclarationResultKind?, t] at result
    | ok c =>
      cases c with
      | none => simp [effectiveDeclarationResultKind?, t] at result
      | some q =>
        simp [effectiveDeclarationResultKind?, t, h] at result
        rw [result]
  unfold declarationParameterKinds? at known
  rw [Array.mapM_eq_mapM_toList] at known
  cases h : callee.params.toList.mapM (declarationParamKind? program callee) with
  | none => simp [h] at known
  | some row =>
    have eq : row.toArray = ks := by simpa [h] using known
    have mapped : (callee.params.map (·.type)).foldlM slot #[] = .ok ks := by
      rw [← Array.foldlM_toList,Array.toList_map,fold ext h]
      simp [eq]
    unfold ExternalTypes.signature
    change ((do
      let params ← (callee.params.map (·.type)).foldlM slot #[]
      return { params, results := ← resultKinds callee.type }) : Except AbiError Signature) = _
    rw [mapped]
    simp [resultKinds,abi,Bind.bind,Except.bind,pure,Except.pure]

end FirBlueprint.Targets.ExternalSite

/-! Recover both producer rows, the external signature and destination from residual validation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private supportedDeclarationArgumentKinds?_parameterKinds from FirTalos.ConcreteFinalLcnfTyping

structure Rows (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
    (name : Name) (xs : Array (LCNF.Arg .impure)) (callee : LCNF.Decl .impure) where
  locals : LocalKinds
  rawCode : List Fir.Wasm.Instruction
  emittedCode : List Fir.Wasm.Instruction
  raw : Array AbiKind
  emitted : Array AbiKind
  params : Array AbiKind
  declared : AbiKind
  result : AbiKind
  fap : decl.value = .fap name xs
  found : ctx.program.findDecl? name = some callee
  ext : ∃ metadata, callee.value = .extern metadata
  arity : xs.size = callee.params.size
  rawCompiled : compileArgs ctx xs = .ok (rawCode,raw)
  emittedCompiled : compileDeclarationArguments ctx callee xs = .ok (emittedCode,emitted)
  sig : ExternalTypes.signature {params := callee.params.map (·.type), result := callee.type} =
    .ok {params, results := #[result]}
  lanes : DeclarationArgumentsSupported ctx.program locals callee callee.params.toList
    xs.toList params.toList raw.toList emitted.toList
  annotation : letValueKind decl = .ok declared
  written : getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId,result)
  refines : result.refines declared = true

theorem reconstruct
    (valid : ConcreteStructuredAlignedValidationState ctx.program ctx root (.let decl tail))
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (ordinary : (xs.isEmpty && callee.params.isEmpty) = false) :
    Nonempty (Rows ctx decl name xs callee) := by
  obtain ⟨_,locals,_,_,focus,agrees,alignment⟩ := valid
  obtain ⟨selected,ok,_⟩ := focus.let_eq
  have written := alignment.letHead (supportedLetDeclKind?_effectiveLetValueKind ok)
  cases type : abiValueKind? decl.type with
  | none => simp [supportedLetDeclKind?, type] at ok
  | some declared =>
    have annotation : letValueKind decl = .ok declared := by
      simpa only [letValueKind, fap] using checkedAbiKind_of_abiValueKind? type
    have named : supportedNamedCall ctx.program locals declared name xs = true := by
      by_contra reject
      simp [supportedLetDeclKind?, type, fap, Bool.eq_false_of_not_eq_true reject] at ok
    have result : effectiveDeclarationResultKind? callee = some selected := by
      simpa [supportedLetDeclKind?, type, fap, named, found] using ok
    obtain ⟨metadata,external⟩ := ext
    cases norm : supportedDeclarationArgumentKinds? ctx.program locals callee xs with
    | none => simp [supportedNamedCall, found, external, result, norm] at named
    | some emitted =>
      have refined : selected.refines declared = true := by
        simpa [supportedNamedCall, found, external, result, norm, ordinary] using named
      obtain ⟨params,known⟩ := supportedDeclarationArgumentKinds?_parameterKinds norm
      obtain ⟨raw,classified,lanes⟩ := DeclarationArgumentsSupported.ofValidation known norm
      obtain ⟨_,read⟩ := agrees.compileArgs_of_supported classified
      obtain ⟨_,compiled⟩ := lanes.compileDeclarationArguments agrees
      exact ⟨⟨locals, _,_,raw,emitted,params,declared,selected,fap,found,⟨_,external⟩,
        by simpa using lanes.parameterArgumentLength.symm,read,compiled,
        signature ⟨_,external⟩ known result,lanes,annotation,written,refined⟩⟩

theorem Rows.nonempty (r : Rows ctx decl name xs callee)
    (ordinary : (xs.isEmpty && callee.params.isEmpty) = false) : xs.isEmpty = false := by
  simpa [Array.isEmpty,r.arity] using ordinary

end FirBlueprint.Targets.ExternalSite
