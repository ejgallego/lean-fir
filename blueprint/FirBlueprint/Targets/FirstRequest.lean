import FirBlueprint.Targets.ScalarRouting.Forward
import FirBlueprint.Targets.RootedExternalBinding

/-!
# The first observable import

Reach the request without choosing a reply. The source pushes its bind
frame. The target evaluates the arguments, leaving the import followed by
the result write and the compiled continuation. Neither prefix invokes a
provider. In particular there is no premise about termination of the tail.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment FirBlueprint.Targets
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.FirstRequest

variable {p : ImpureProgram} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
  {body tail : LCNF.Code .impure} {decl : LCNF.LetDecl .impure}
  {callee : LCNF.Decl .impure} {name : Name} {xs : Array (LCNF.Arg .impure)}
  {s : MachineState} {t : StructuredWasmState Host} {x : UInt64}

def words (x : UInt64) : Array Value := #[.scalar (.uint64 x)]

def WordExternal (callee : LCNF.Decl .impure) : Prop :=
  (∃ metadata, callee.value = .extern metadata) ∧
  ExternalTypes.signature {params := callee.params.map (·.type), result := callee.type} =
    .ok {params := #[.uint64], results := #[.uint64]}

/-- Staging keeps even a nonempty stack of older callers intact. -/
theorem stage (control : s.control = .code (.let decl tail))
    (fap : decl.value = .fap name xs)
    (found : s.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (arity : (words x).size = callee.params.size)
    (read : evalArgs s.env xs = .ok (words x)) :
    ∃ staged waiting,
      coreStep s = .next staged ∧
      coreStep staged = .external (declarationExternalRequest callee (words x)) waiting ∧
      waiting.runtime = s.runtime ∧
      waiting.frames = .bind decl.fvarId tail s.env s.joins :: s.frames := by
  have named : callee.name = name := by
    simpa [Fir.LeanIR.Program.findDecl?] using (Array.find?_eq_some_iff_getElem.mp found).1
  obtain ⟨env, bind⟩ := bindParams_exists_of_size_eq _ _ arity.symm
  obtain ⟨_, external⟩ := ext
  refine ⟨ExternalSite.staged s decl tail name (words x), ?_⟩
  have next : coreStep s = .next (ExternalSite.staged s decl tail name (words x)) := by
    simp [coreStep, control, evalLetValue, fap, read, ExternalSite.staged, pushBindFrame]
  have nonempty : (words x).isEmpty = false := rfl
  simp only [next, true_and]
  simp [coreStep, ExternalSite.staged, pushBindFrame, invokeDecl, found, ← arity, bind,
    external, nonempty, declarationExternalRequest, named]


/-- The concrete request uses the declaration's metadata, including the original
Lean types. The bits are those consumed by the production host decoder. -/
def payload (callee : LCNF.Decl .impure) (x : UInt64) : ConcreteExternalRequest where
  name := callee.name
  paramTypes := callee.params.map (·.type)
  resultType := callee.type
  paramKinds := #[.uint64]
  resultKind := .uint64
  args := #[.word64 x]

/-- The installed function and its operational contract. -/
structure Resolved (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (name : Name) (callee : LCNF.Decl .impure) (idx : Nat)
    (op : FirTalos.ExternalOperation) (imp : Wasm.ImportDecl) (host : Wasm.HostFn Host) : Prop where
  /-- The operation uses the name at the call site. -/
  named : op.name = name
  /-- The parameter and result types come from the source declaration. -/
  metadata : ExternalOperationMatchesDeclaration op callee
  /-- Both the argument and the result use a single unsigned word. -/
  signature : op.signature = {params := #[.uint64], results := #[.uint64]}
  /-- The numeric call index resolves in the adapted module. -/
  imported : target.wasmModule.imports[idx]? = some imp
  /-- The runner consumes exactly one operand from the stack. -/
  arity : imp.params.length = 1
  /-- The runner keeps exactly one returned value. -/
  results : imp.results.length = 1
  /-- The same index selects the actual host function. -/
  installed : hosts.env.funcs[idx]? = some host
  /-- The function executes the production external step on every store and argument list. -/
  invoke : ∀ store args, host.invoke store args = externalStep op .uint64 store args

/-- At a successful decode the host has exactly the source request, regardless
of whether the provider accepts it. -/
theorem Resolved.decode {idx op imp host}
    (r : Resolved target hosts name callee idx op imp host) (x : UInt64) :
    decodePhysicalLanes 0 op.signature.params.toList [.i64 x] = .ok [.word64 x] ∧
    concreteExternalRequest op .uint64 #[.word64 x] = payload callee x := by
  rw [r.signature]
  constructor
  · rfl
  · simp [concreteExternalRequest, payload, r.metadata.name, r.metadata.paramTypes,
      r.metadata.resultType, r.signature]

/-- Exact point of suspension. The source retains its caller's environment and
joins. The target retains the original store, caller frames, stack suffix,
result slot and adapted tail. The prefix is just argument evaluation. -/
def Reaches (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (labels : FirTalos.LabelContext)
    (s : MachineState) (t : StructuredWasmState Host) (decl : LCNF.LetDecl .impure)
    (tail : LCNF.Code .impure) (name : Name) (callee : LCNF.Decl .impure) (x : UInt64) : Prop :=
  (∃ staged waiting,
    coreStep s = .next staged ∧
    coreStep staged = .external (declarationExternalRequest callee (words x)) waiting ∧
    waiting.runtime = s.runtime ∧
    waiting.frames = .bind decl.fvarId tail s.env s.joins :: s.frames) ∧
  ConcretePrefixObservationRel (sourcePrefixObservation s) (concretePrefixObservation t.store) ∧
  ∃ idx slot op imp host locals arg rest witness,
    Resolved target hosts name callee idx op imp host ∧
    FirTalos.callIndex? sym (.declaration name) = some idx ∧
    FirTalos.findFVar? (functionBindings fn) decl.fvarId = some slot ∧
    (functionBindings fn)[slot]?.map Prod.snd = some .uint64 ∧
    StateRelated fn s.runtime s.env t.store locals witness ∧
    ConcreteLocalFrameAligned fn s.runtime s.env t.store locals witness ∧
    CodeAdaptedWithSuffix ctx sym fn labels tail rest ∧
    t.control = .running locals (.localGet arg :: .call idx :: .localSet slot :: rest) ∧
    locals.get arg = some (.i64 x) ∧
    FinitePath (StructuredWasmStep target.wasmModule hosts.env) 1 t
      ⟨t.store, .running {locals with values := .i64 x :: locals.values}
        (.call idx :: .localSet slot :: rest), t.frames⟩

private theorem singleton {w : RefinementWitness} {vs : List Wasm.Value}
    (h : ConstructorArgumentsRelated w [.uint64] vs [.scalar (.uint64 x)]) :
    vs = [.i64 x] := by
  cases h with
  | cons head tail =>
    cases tail
    cases head <;> rename_i lane <;> cases lane
    rfl

private theorem oneArgument {locals args} (ready : ConstructorArgsReady locals args [.i64 x]) :
    ∃ arg, args = [.localGet arg] ∧ locals.get arg = some (.i64 x) := by
  cases ready with
  | localGet found rest => cases rest; exact ⟨_, rfl, found⟩

/-- Factor the provider-independent part of external lowering. No caller
stack, initial heap, remaining budget or implementation is fixed here. -/
theorem ofRows {labels : FirTalos.LabelContext} {rt env st locals tape w}
    (spec : ConcreteSupportedFunction p ctx body sym fn target hosts)
    (focus : ConcreteStructuredCodeFocus ctx sym fn labels rt env (.let decl tail)
      st locals tape w s t)
    (r : ExternalSite.Rows ctx decl name xs callee)
    (ext : WordExternal callee) (read : evalArgs s.env xs = .ok (words x)) :
    Reaches ctx sym fn target hosts labels s t decl tail name callee x := by
  have size := evalArgs_size_of_ok read
  have nonempty : xs.isEmpty = false := by
    simp [Array.isEmpty, ← size, words]
  have sourceFound : s.program.findDecl? name = some callee := by
    rw [focus.sourceProgramEq, r.found]
  refine ⟨stage focus.sourceControlEq r.fap sourceFound ext.1 (size.trans r.arity) read,
    focus.observes, ?_⟩
  obtain ⟨params, result, _, dir⟩ :=
    Rooted.rows_directional_of_signature r ext.2 rfl ⟨by simp, by simp⟩
  simp only [ExternalSite.Profile.directional, ExternalSite.Rows.profile, Bool.and_eq_true,
    beq_iff_eq] at dir
  obtain ⟨⟨same, refineKinds⟩, _⟩ := dir
  obtain ⟨valueCode, targetValue, rest, slot, compiled, adapted, slotFound,
    continuation, codeEq⟩ := CodeAdaptedWithSuffix.let_eq focus.adapted
  have compiledEq : compileLetValue ctx decl =
      .ok (r.emittedCode ++ [.call (.declaration name)]) := by
    simp [compileLetValue, r.fap, r.annotation, r.emittedCompiled, r.found, nonempty,
      Bind.bind, Except.bind, pure, Except.pure]
  have valueEq := Except.ok.inj (compiled.symm.trans compiledEq)
  subst valueCode
  obtain ⟨args, idx, argCode, idxFound, targetEq⟩ :=
    instructions_append_declaration_call_eq adapted
  subst targetValue
  have found : p.findDecl? name = some callee := by rw [← spec.contextProgram, r.found]
  obtain ⟨op, kind, imp, named, metadata, results, imported, bound, contract, arity, count⟩ :=
    spec.externalCall found ext.1 idxFound
  have signature := Except.ok.inj (metadata.signature.symm.trans ext.2)
  have kindEq : kind = .uint64 := by simpa [signature] using results.symm
  subst kind
  obtain ⟨host, installed, invoke⟩ := spec.hostsSatisfy.lookup_contract bound contract
  have resolved : Resolved target hosts name callee idx op imp host :=
    ⟨named, metadata, signature, imported, by simpa [signature] using arity,
      count, installed, invoke⟩
  have emitted := r.emittedCompiled
  rw [← same] at emitted
  obtain ⟨vs, ready, _, related⟩ :=
    constructorArgsReady_of_compileDeclarationArguments spec.localsAligned r.rawCompiled
      emitted argCode (by rw [← focus.sourceEnvEq]; exact read) focus.stateRelated
  have exactArgs := related.ofKindsRefine refineKinds
  rw [params] at exactArgs
  have vsEq := singleton (x := x) exactArgs
  subst vs
  obtain ⟨index, foundIndex, atIndex⟩ := spec.localsAligned r.written
  rw [slotFound] at foundIndex
  have indexEq := Option.some.inj foundIndex
  subst index
  rw [result] at atIndex
  obtain ⟨arg, rfl, get⟩ := oneArgument ready
  have code := focus.targetControlEq
  rw [codeEq, List.append_assoc] at code
  refine ⟨idx, slot, op, imp, host, locals, arg, rest, w, resolved, idxFound, slotFound,
    atIndex, ?_, ?_, continuation, code, get, ?_⟩
  · rw [focus.sourceRuntimeEq, focus.sourceEnvEq, focus.targetStoreEq]
    exact focus.stateRelated
  · rw [focus.sourceRuntimeEq, focus.sourceEnvEq, focus.targetStoreEq]
    exact focus.frameAligned
  · obtain ⟨store, control, frames⟩ := t
    change control = _ at code
    subst control
    simpa using ready.finitePath (module := target.wasmModule) (hostEnv := hosts.env)
      (store := store) (rest := .call idx :: .localSet slot :: rest)
      (frames := frames) locals.values


open private reject_integerRefines reject_naturalRefines reject_scalarRefines
  from FirBlueprint.Targets.ScalarRouting.Forward

variable {entry : Name} {d : LCNF.Decl .impure} {c : UnifiedCompilation}
  {param : LCNF.Param .impure}

/-- The first request at a checked entry point. This is deliberately a prefix:
the tail may issue a second request, return, fault or diverge. -/
def Exported (p : ImpureProgram) (c : UnifiedCompilation) (entry : Name)
    (decl : LCNF.LetDecl .impure) (tail : LCNF.Code .impure)
    (name : Name) (callee : LCNF.Decl .impure) : Prop :=
  ∃ ctx fn index function,
    Scalar.Export c entry index function ∧ function.numParams = 1 ∧
    function.results.length = 1 ∧ LocalLayoutAligned ctx fn ∧
    ∀ (provider : ConcreteExternalImpl) (x : UInt64), ∃ s,
      coreStep (initialState p entry (words x)) = .next s ∧
      s.runtime = {} ∧ s.frames = [] ∧
      Reaches ctx c.symbolic fn c.target c.hosts [] s
        (StructuredWasmState.functionEntry function
          (initialStore c.symbolic c.target.wasmModule provider) [.i64 x])
        decl tail name callee x

/-- A checked unary entry forwarding its argument to an external. Only source
facts and the compilation equation are inputs. The rejecting implementation
is used solely to construct the unused initial success obligations of the
existing entry frame. Both prefixes stop before any implementation runs. -/
theorem checked (flow : closureFlowSafeProgram p = true)
    (compiled : checkUnifiedCompilation p = .ok c)
    (found : p.findDecl? entry = some d)
    (params : d.params = #[param])
    (kind : declarationParameterKinds? p d = some #[.uint64])
    (result : effectiveDeclarationResultKind? d ≠ none)
    (code : d.value = .code (.let decl tail))
    (call : decl.value = .fap name #[.fvar param.fvarId])
    (lookupExt : p.findDecl? name = some callee)
    (ext : WordExternal callee) :
    Exported p c entry decl tail name callee := by
  obtain ⟨ctx, fn, spec, _, _, _, caches, enter⟩ :=
    checked_fresh_iff flow compiled found code (by simp [params]) result
  have start (provider : ConcreteExternalImpl) (x : UInt64) :=
    (enter (words x) [.i64 x] provider rejectExternals 0).mpr
      ⟨by rw [freshInputs?, kind]; rfl, by decide, reject_integerRefines _,
        reject_naturalRefines _, reject_scalarRefines _⟩
  refine ⟨ctx, fn, spec.targetFunctionIndex, spec.targetFunction,
    ⟨spec.exported, spec.notImport, spec.targetFunctionFound⟩, ?_, spec.singleResult, spec.localsAligned, ?_⟩
  · obtain ⟨_, _, _, entry⟩ := start rejectExternalImpl 0
    exact entry.1.symm
  intro provider x
  obtain ⟨env, bound, first, frame⟩ := start provider x
  have current := spec.validatedCodeRoot caches frame.2
  have importFound : ctx.program.findDecl? name = some callee := by
    rw [spec.contextProgram, lookupExt]
  obtain ⟨rows⟩ := ExternalSite.currentRows current call importFound ext.1 rfl
  have read : evalArgs env #[.fvar param.fvarId] = .ok (words x) := by
    simp [bindParams, params, words] at bound
    subst env
    simp [evalArgs, evalArg, words]
  refine ⟨_, first, rfl, rfl, ?_⟩
  have cut := ofRows spec.toConcreteSupportedFunction current.core.core.focus rows ext
    (x := x) read
  simpa only [StructuredWasmState.functionEntry, concreteStructuredFunctionEntry,
    ← frame.1, List.take_length] using cut

end Fir.FirstRequest
