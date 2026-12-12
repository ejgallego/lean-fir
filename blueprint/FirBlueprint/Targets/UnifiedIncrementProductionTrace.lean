import FirBlueprint.Targets.UnifiedIncrementOverflowTrace
import FirTalos.ConcreteRuntimeAlignment

/-! Production layout and first-overflow execution for the source sequence
fixture. The sequence code is recovered from the compiler/adaptation proof;
its runtime import numbers remain arbitrary. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.Increment
open FirBlueprint.Targets.UnifiedFragment.IncrementSequence
open FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace

/-- Compiled code for a sequence whose runtime import ids need not be
consecutive: each operation reads the same boxed local and calls its selected
import; the final operation returns that local. -/
def incrementBody (objectIndex : Nat) : List Nat → Wasm.Program
  | [] => [.localGet objectIndex, .ret]
  | callIndex :: rest =>
      .localGet objectIndex :: .call callIndex :: incrementBody objectIndex rest

/-- Call instructions for a source prefix, without the final return. -/
def incrementCallsFrom (objectIndex : Nat) : List Nat → Wasm.Program
  | [] => []
  | callIndex :: rest =>
      .localGet objectIndex :: .call callIndex ::
        incrementCallsFrom objectIndex rest

def IncrementCallRow (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (amount index : Nat) : Prop :=
  ∃ imp, module.imports[index]? = some imp ∧
    imp.params = [.i32] ∧ imp.results = [] ∧
    env.funcs[index]? = some (incrementFn amount true)

def IncrementCallRows (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (amounts indices : List Nat) : Prop :=
  List.Forall₂ (fun amount index => IncrementCallRow module env amount index)
    amounts indices

private theorem incrementCallsFrom_append (objectIndex : Nat)
    (left right : List Nat) :
    incrementCallsFrom objectIndex (left ++ right) =
      incrementCallsFrom objectIndex left ++ incrementCallsFrom objectIndex right := by
  induction left with
  | nil => simp [incrementCallsFrom]
  | cons index rest ih =>
      simp [incrementCallsFrom, ih, List.append_assoc]

private theorem incrementBody_eq_calls (objectIndex : Nat)
    (indices : List Nat) :
    incrementBody objectIndex indices =
      incrementCallsFrom objectIndex indices ++ [.localGet objectIndex, .ret] := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      simp [incrementBody, incrementCallsFrom, ih, List.append_assoc]

private theorem forall₂_prefix
    {α β : Type} {relation : α → β → Prop}
    {leftA restA : List α} {leftB restB : List β}
    (rows : List.Forall₂ relation (leftA ++ restA) (leftB ++ restB))
    (lengths : leftA.length = leftB.length) :
    List.Forall₂ relation leftA leftB := by
  induction leftA generalizing leftB restA restB with
  | nil =>
      cases leftB with
      | nil => exact .nil
      | cons value rest => simp at lengths
  | cons value left ih =>
      cases leftB with
      | nil => simp at lengths
      | cons other leftOther =>
          have rows' : List.Forall₂ relation
              (value :: (left ++ restA)) (other :: (leftOther ++ restB)) := by
            simpa only [List.cons_append] using rows
          have lengths' : left.length = leftOther.length := by
            simp only [List.length_cons] at lengths
            omega
          cases rows' with
          | cons head tail => exact .cons head (ih tail lengths')

private theorem forall₂_singleton
    {α β : Type} {relation : α → β → Prop} {value : α} {indices : List β}
    (rows : List.Forall₂ relation [value] indices) :
    ∃ index, indices = [index] ∧ relation value index := by
  cases indices with
  | nil => cases rows
  | cons index rest =>
      cases rows with
      | cons head tail =>
          cases tail
          exact ⟨index, rfl, head⟩

/-- Compiler/adaptor inversion for the production LCNF increment chain. It
recovers each actual runtime import index and the numeric object-local slot. -/
theorem CodeAdapted.incrementChain_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {amounts : List Nat} {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled : Fir.Wasm.getLocal context ⟨`boxed⟩ =
      .ok (.localGet ⟨`boxed⟩, .tobject))
    (adapted : CodeAdapted context sourceModule sourceFunction []
      (IncrementSequence.incrementChain amounts (.return ⟨`boxed⟩)) target) :
    ∃ objectIndex callIndices,
      List.Forall₂ (fun amount callIndex =>
        callIndex? sourceModule (.runtime (.inc amount true)) = some callIndex)
        amounts callIndices ∧
      findFVar? (functionBindings sourceFunction) ⟨`boxed⟩ = some objectIndex ∧
      (functionBindings sourceFunction)[objectIndex]?.map Prod.snd = some .tobject ∧
      target = incrementBody objectIndex callIndices := by
  induction amounts generalizing target with
  | nil =>
      obtain ⟨kind, objectIndex, objectRead, objectFound, kindAt, targetEq⟩ :=
        CodeAdapted.return_eq localsAligned adapted
      have kindEq : kind = .tobject := by
        rw [objectCompiled] at objectRead
        exact (Prod.mk.inj (Except.ok.inj objectRead)).2.symm
      subst kind
      exact ⟨objectIndex, [], .nil, objectFound, kindAt, by
        simpa [IncrementSequence.incrementChain, incrementBody] using targetEq⟩
  | cons amount rest ih =>
      obtain ⟨objectIndex, callIndex, targetRest, objectFound, kindAt,
        callFound, restAdapted, targetEq⟩ :=
        CodeAdapted.inc_eq localsAligned objectCompiled adapted
      obtain ⟨restObjectIndex, restCallIndices, restCalls, restObjectFound,
        restKindAt, restTargetEq⟩ := ih restAdapted
      have sameObject : objectIndex = restObjectIndex := by
        rw [objectFound] at restObjectFound
        exact Option.some.inj restObjectFound
      subst restObjectIndex
      refine ⟨objectIndex, callIndex :: restCallIndices,
        .cons callFound restCalls, objectFound, kindAt, ?_⟩
      rw [restTargetEq] at targetEq
      simpa [IncrementSequence.incrementChain, incrementBody] using targetEq

/-- The exact production body layout for a freshly boxed UInt64 followed by
an arbitrary list of ordinary increments. The runtime ids and numeric local
slots are recovered from successful production adaptation. -/
structure CompiledSequenceLayout
    (sourceModule : Fir.Wasm.Module) (sourceFunction : Fir.Wasm.Function)
    (targetBody : Wasm.Program) (amounts : List Nat) where
  inputIndex : Nat
  objectIndex : Nat
  boxCallIndex : Nat
  incrementCallIndices : List Nat
  inputFound : findFVar? (functionBindings sourceFunction) ⟨`input⟩ = some inputIndex
  inputKind : (functionBindings sourceFunction)[inputIndex]?.map Prod.snd = some .uint64
  objectFound : findFVar? (functionBindings sourceFunction) ⟨`boxed⟩ = some objectIndex
  objectKind : (functionBindings sourceFunction)[objectIndex]?.map Prod.snd = some .tobject
  boxCall : callIndex? sourceModule (.runtime (.box .uint64 .tobject)) =
    some boxCallIndex
  incrementCalls : List.Forall₂ (fun amount callIndex =>
    callIndex? sourceModule (.runtime (.inc amount true)) = some callIndex)
    amounts incrementCallIndices
  bodyEq : targetBody =
    [.localGet inputIndex, .call boxCallIndex, .localSet objectIndex] ++
      incrementBody objectIndex incrementCallIndices

/-- Recover the generated box call and every increment call from the actual
`CodeAdapted` compiler evidence for the fixture body. -/
theorem compiledSequenceLayout_of_adapted
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetBody : Wasm.Program} (amounts : List Nat)
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (inputCompiled : Fir.Wasm.getLocal context ⟨`input⟩ =
      .ok (.localGet ⟨`input⟩, .uint64))
    (objectCompiled : Fir.Wasm.getLocal context ⟨`boxed⟩ =
      .ok (.localGet ⟨`boxed⟩, .tobject))
    (adapted : CodeAdapted context sourceModule sourceFunction []
      (IncrementSequence.body amounts) targetBody) :
    ∃ _layout : CompiledSequenceLayout sourceModule sourceFunction targetBody amounts,
      True := by
  obtain ⟨valueCode, restCode, targetValue, targetRest, resultIndex,
      valueCompiled, restCompiled, valueAdapted, restAdapted,
      resultFound, bodyEq⟩ := CodeAdapted.let_eq adapted
  have valueKind : letValueKind boxDecl = .ok .tobject := rfl
  have annotationKind : Fir.Wasm.checkedAbiKind LCNF.ImpureType.uint64 =
      .ok .uint64 := by rfl
  have expectedValue : Fir.Wasm.compileLetValue context boxDecl =
      .ok [.localGet ⟨`input⟩, .call (.runtime (.box .uint64 .tobject))] :=
    compileLetValue_box rfl valueKind inputCompiled annotationKind
  have valueCodeEq : valueCode =
      [.localGet ⟨`input⟩, .call (.runtime (.box .uint64 .tobject))] := by
    rw [expectedValue] at valueCompiled
    exact Except.ok.inj valueCompiled.symm
  rw [valueCodeEq] at valueAdapted
  obtain ⟨inputIndices, boxCallIndex, inputAt, boxCall, valueEq⟩ :=
    instructions_localGets_call_eq (fvarIds := [⟨`input⟩])
      (operation := .box .uint64 .tobject) valueAdapted
  obtain ⟨inputIndex, inputIndexEq, scalarFound⟩ := forall₂_singleton inputAt
  have inputKind : (functionBindings sourceFunction)[inputIndex]?.map Prod.snd =
      some .uint64 := by
    obtain ⟨alignedIndex, found, kindAt⟩ := localsAligned inputCompiled
    rw [scalarFound] at found
    have same : inputIndex = alignedIndex := by
      simp only [Option.some.injEq] at found
      omega
    simpa [same] using kindAt
  have valueEq' : targetValue = [.localGet inputIndex, .call boxCallIndex] := by
    simpa [inputIndexEq, List.map_cons] using valueEq
  have restCodeAdapted : CodeAdapted context sourceModule sourceFunction []
      (IncrementSequence.incrementChain amounts (.return ⟨`boxed⟩)) targetRest :=
    ⟨restCode, restCompiled, restAdapted⟩
  obtain ⟨objectIndex, incrementCallIndices, increments, objectFound,
      objectKind, restEq⟩ :=
    CodeAdapted.incrementChain_eq localsAligned objectCompiled restCodeAdapted
  have resultFound' : findFVar? (functionBindings sourceFunction) ⟨`boxed⟩ =
      some resultIndex := by
    simpa [boxDecl] using resultFound
  have sameObject : resultIndex = objectIndex := by
    rw [resultFound'] at objectFound
    exact Option.some.inj objectFound
  subst resultIndex
  refine ⟨{
    inputIndex := inputIndex
    objectIndex := objectIndex
    boxCallIndex := boxCallIndex
    incrementCallIndices := incrementCallIndices
    inputFound := scalarFound
    inputKind := inputKind
    objectFound := objectFound
    objectKind := objectKind
    boxCall := boxCall
    incrementCalls := increments
    bodyEq := ?_ }, trivial⟩
  rw [bodyEq, valueEq', restEq]
  simp

/-- Production lowering, adaptation, and concrete resolution identify the
actual target import and executable W6 host at an arbitrary runtime-call
index. Its import presentation name is left unconstrained. -/
theorem concreteIncrementRow
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context code sourceModule
      sourceFunction target hosts)
    {amount id : Nat}
    (callFound : callIndex? sourceModule (.runtime (.inc amount true)) = some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
      imp.params = [.i32] ∧ imp.results = [] ∧
      hosts.env.funcs[id]? = some (incrementFn amount true) := by
  obtain ⟨imp, imported, inBounds, _contract, _params, _results⟩ :=
    spec.incrementCall callFound
  obtain ⟨sourceImport, sourceFound, operation⟩ :=
    FirTalos.Concrete.runtimeImport_at_of_callIndex callFound
  obtain ⟨_resolvedHost, _hostFound, _hostSelected, signature⟩ :=
    FirTalos.Concrete.resolveHosts_runtime_at spec.hostsResolved sourceFound operation
  have adaptedImport := FirTalos.Concrete.adaptedImport_at spec.adapted sourceFound
  have impEq : imp = FirTalos.importDecl sourceImport := by
    rw [imported] at adaptedImport
    exact Option.some.inj adaptedImport
  have params : imp.params = [.i32] := by
    rw [impEq]
    simp [FirTalos.importDecl, signature, RuntimeOp.signature,
      FirTalos.abiKind, FirTalos.valueType, Fir.Wasm.AbiKind.valueType]
  have results : imp.results = [] := by
    rw [impEq]
    simp [FirTalos.importDecl, signature, RuntimeOp.signature,
      FirTalos.abiKind, FirTalos.valueType, Fir.Wasm.AbiKind.valueType]
  have envRow : hosts.env.funcs[id]? = some (incrementFn amount true) := by
    obtain ⟨resolvedHost, hostFound, hostSelected, _⟩ :=
      FirTalos.Concrete.resolveHosts_runtime_at spec.hostsResolved sourceFound operation
    have provider : resolvedHost.function = incrementFn amount true := by
      have selected := hostSelected
      simp only [hostFn?] at selected
      exact Option.some.inj selected.symm
    simp [FirTalos.Concrete.ResolvedHosts.env, hostFound, provider]
  exact ⟨imp, imported, params, results, envRow⟩

/-- Every call index recovered from production compiler evidence also selects
the corresponding imported declaration and executable W6 host at that exact
numeric slot. -/
theorem concreteIncrementRows
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceAmounts amounts indices : List Nat} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context
      (IncrementSequence.body sourceAmounts) sourceModule sourceFunction target hosts)
    (calls : List.Forall₂ (fun amount index =>
      callIndex? sourceModule (.runtime (.inc amount true)) = some index)
      amounts indices) :
    IncrementCallRows target.wasmModule hosts.env amounts indices := by
  change List.Forall₂ (fun amount index =>
    IncrementCallRow target.wasmModule hosts.env amount index) amounts indices
  apply List.Forall₂.imp
    (R := fun amount index =>
      callIndex? sourceModule (.runtime (.inc amount true)) = some index)
    (S := fun amount index => IncrementCallRow target.wasmModule
      hosts.env amount index)
    (l₁ := amounts) (l₂ := indices)
  intro amount index callFound
  obtain ⟨imp, imported, params, results, installed⟩ :=
    concreteIncrementRow spec callFound
  exact ⟨imp, imported, params, results, installed⟩
  exact calls

/-- Run any successfully applied prefix of the production increment calls
through the concrete Wasm interpreter. Import numbers may be sparse or
repeated; each row is justified by compiler and resolver evidence. -/
theorem wasmPrefixResolved
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (bits : UInt32) (objectIndex : Nat)
    (amounts indices : List Nat) (tail : Wasm.Program)
    (store : Wasm.Store Host) (heap finalHeap : MemoryState)
    (locals : Wasm.Locals)
    (rows : IncrementCallRows module env amounts indices)
    (objectRead : locals.get objectIndex = some (.i32 bits))
    (emptyStack : locals.values = [])
    (heapRead : store.host.runtime.heap = heap)
    (operation : applyPrefix (Word32.ofUInt32 bits) heap amounts = .ok finalHeap) :
    ∃ finalStore,
      Wasm.exec 1 module store locals
        (incrementCallsFrom objectIndex indices ++ tail) env =
        Wasm.exec 1 module finalStore { locals with values := [] } tail env ∧
      finalStore.host.runtime.heap = finalHeap := by
  induction amounts generalizing indices tail store heap finalHeap locals with
  | nil =>
      cases indices with
      | nil =>
          have sameHeap : heap = finalHeap := by
            simpa [applyPrefix] using operation
          subst finalHeap
          have localsEq : { locals with values := [] } = locals := by
            cases locals with
            | mk params localSlots values =>
                change values = [] at emptyStack
                have valuesEq : values = [] := emptyStack
                subst values
                rfl
          exact ⟨store, by rw [localsEq]; simp [incrementCallsFrom], heapRead⟩
      | cons index rest => cases rows
  | cons amount rest ih =>
      cases indices with
      | nil => cases rows
      | cons index restIndices =>
          cases rows with
          | cons row restRows =>
              obtain ⟨imp, imported, params, results, installed⟩ := row
              cases step : incrementReference heap (Word32.ofUInt32 bits)
                  amount true with
              | error error =>
                  simp [applyPrefix, step, Bind.bind, Except.bind] at operation
              | ok nextHeap =>
                  have restOperation :
                      applyPrefix (Word32.ofUInt32 bits) nextHeap rest =
                        .ok finalHeap := by
                    simpa [applyPrefix, step, Bind.bind, Except.bind] using
                      operation
                  have operationAtStore :
                      incrementReference store.host.runtime.heap
                          (Word32.ofUInt32 bits) amount true = .ok nextHeap := by
                    rw [heapRead, step]
                  have hostStep := incrementStep_ok store bits amount
                    nextHeap operationAtStore
                  obtain ⟨finalStore, execution, finalHeapRead⟩ :=
                    ih restIndices tail (replaceHeap store nextHeap)
                      nextHeap finalHeap { locals with values := [] } restRows
                      (by simpa [Wasm.Locals.get] using objectRead)
                      (by rfl) (by simp [replaceHeap]) restOperation
                  refine ⟨finalStore, ?_, finalHeapRead⟩
                  change Wasm.exec 1 module store locals
                      (.localGet objectIndex :: .call index ::
                        (incrementCallsFrom objectIndex restIndices ++ tail)) env = _
                  have localStep : Wasm.exec 1 module store locals
                      (.localGet objectIndex :: .call index ::
                        (incrementCallsFrom objectIndex restIndices ++ tail)) env =
                    Wasm.exec 1 module store { locals with values := [.i32 bits] }
                      (.call index ::
                        (incrementCallsFrom objectIndex restIndices ++ tail)) env := by
                    have getEq : (if objectIndex < locals.params.length then
                        locals.params[objectIndex]? else
                        if objectIndex < locals.params.length + locals.locals.length then
                          locals.locals[objectIndex - locals.params.length]? else none) =
                        some (.i32 bits) := by
                      simpa [Wasm.Locals.get] using objectRead
                    simp [Wasm.exec, Wasm.execOne.eq_def, getEq, emptyStack]
                  rw [localStep, Wasm.exec_call_host_cons imported installed]
                  have argsEq : (([Wasm.Value.i32 bits] : List Wasm.Value).take
                      imp.params.length).reverse = [.i32 bits] := by simp [params]
                  have invoked : (incrementFn amount true).invoke store [.i32 bits] =
                      .Return [] (replaceHeap store nextHeap) := by
                    change incrementStep amount true store [.i32 bits] = _
                    exact hostStep
                  rw [argsEq, params, results, invoked]
                  simpa [incrementCallsFrom] using execution

/-- Exact fuel-one trap for a production-resolved increment import, independent
of its generated import name and table index. -/
theorem execResolvedIncrement_overflow
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (store : Wasm.Store Host) (locals : Wasm.Locals)
    (bits : UInt32) (index amount count : Nat)
    (header : Header) (imp : Wasm.ImportDecl) (tail : Wasm.Program)
    (stack : locals.values = [.i32 bits])
    (imported : module.imports[index]? = some imp)
    (params : imp.params = [.i32]) (results : imp.results = [])
    (installed : env.funcs[index]? = some (incrementFn amount true))
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (read : store.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (overflow : ¬ count + amount < UInt32.size) :
    Wasm.exec 1 module store locals
        (.call index :: tail) env =
      .Trap (failureStore store (count + amount))
        (failureMessage (count + amount)) := by
  have operation := incrementStep_overflow store bits header count amount
    heapAddress read ordinary nonpersistent headerCount overflow
  rw [Wasm.exec_call_host_cons imported installed]
  have argsEq : (([Wasm.Value.i32 bits] : List Wasm.Value).take
      imp.params.length).reverse = [Wasm.Value.i32 bits] := by simp [params]
  rw [stack, argsEq, params, results]
  have fault : (incrementFn amount true).invoke store [.i32 bits] =
      trap (clearFailure store)
        (.runtime (.target (.memory (overflowError (count + amount))))) := by
    change incrementStep amount true store [.i32 bits] = _
    exact operation
  rw [fault]
  simp [failureStore, failureMessage, overflowTrap, overflowError,
    clearFailure, trap]

/-- Local-read prefix emitted by the production adapter followed by the
resolved W6 import. This is the exact depth-one continuation at the first
overflowing LCNF increment. -/
theorem execResolvedIncrementLocalGet_overflow
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (store : Wasm.Store Host) (locals : Wasm.Locals) (objectIndex : Nat)
    (bits : UInt32) (index amount count : Nat) (header : Header)
    (imp : Wasm.ImportDecl) (tail : Wasm.Program)
    (objectRead : locals.get objectIndex = some (.i32 bits))
    (emptyStack : locals.values = [])
    (imported : module.imports[index]? = some imp)
    (params : imp.params = [.i32]) (results : imp.results = [])
    (installed : env.funcs[index]? = some (incrementFn amount true))
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (read : store.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (overflow : ¬ count + amount < UInt32.size) :
    Wasm.exec 1 module store locals
        (.localGet objectIndex :: .call index :: tail) env =
      .Trap (failureStore store (count + amount))
        (failureMessage (count + amount)) := by
  have localStep : Wasm.exec 1 module store locals
      (.localGet objectIndex :: .call index :: tail) env =
    Wasm.exec 1 module store { locals with values := [.i32 bits] }
        (.call index :: tail) env := by
    have getEq : (if objectIndex < locals.params.length then
        locals.params[objectIndex]? else
        if objectIndex < locals.params.length + locals.locals.length then
          locals.locals[objectIndex - locals.params.length]? else none) =
        some (.i32 bits) := by
      simpa [Wasm.Locals.get] using objectRead
    simp [Wasm.exec, Wasm.execOne.eq_def, getEq, emptyStack]
  rw [localStep]
  exact execResolvedIncrement_overflow module env store
    { locals with values := [.i32 bits] } bits index amount count
    header imp tail (by simp) imported params results installed heapAddress read ordinary
    nonpersistent headerCount overflow

private theorem forall₂_at
    {α β : Type} {relation : α → β → Prop}
    {as : List α} {bs : List β} {position : Nat} {a : α} {b : β}
    (rows : List.Forall₂ relation as bs)
    (aAt : as[position]? = some a) (bAt : bs[position]? = some b) :
    relation a b := by
  induction position generalizing as bs with
  | zero =>
      cases as with
      | nil => simp at aAt
      | cons x xs =>
          cases bs with
          | nil => simp at bAt
          | cons y ys =>
              simp only [List.getElem?_cons_zero] at aAt bAt
              cases aAt
              cases bAt
              cases rows with
              | cons head _ => exact head
  | succ position ih =>
      cases as with
      | nil => simp at aAt
      | cons x xs =>
          cases bs with
          | nil => simp at bAt
          | cons y ys =>
              simp only [List.getElem?_cons_succ] at aAt bAt
              cases rows with
              | cons _ tail => exact ih tail aAt bAt

/-- At any indexed increment in the adapted production body, the actual
compiler runtime-call association resolves to its exact imported W6 provider.
The depth-one trap keeps the pre-call heap and header unchanged. -/
theorem compiledIncrementCall_overflow
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {amounts : List Nat} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context
      (IncrementSequence.body amounts) sourceModule sourceFunction target hosts)
    (layout : CompiledSequenceLayout sourceModule sourceFunction
      spec.targetBody amounts)
    {position amount index : Nat}
    (amountAt : amounts[position]? = some amount)
    (indexAt : layout.incrementCallIndices[position]? = some index)
    (store : Wasm.Store Host) (locals : Wasm.Locals)
    (bits : UInt32) (count : Nat)
    (header : Header) (tail : Wasm.Program)
    (objectRead : locals.get layout.objectIndex = some (.i32 bits))
    (emptyStack : locals.values = [])
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (read : store.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (overflow : ¬ count + amount < UInt32.size) :
    Wasm.exec 1 target.wasmModule store locals
        (.localGet layout.objectIndex :: .call index :: tail) hosts.env =
      .Trap (failureStore store (count + amount))
        (failureMessage (count + amount)) ∧
      (failureStore store (count + amount)).host.runtime.heap =
        store.host.runtime.heap ∧
      (failureStore store (count + amount)).host.runtime.heap.readLiveHeader
          (Word32.ofUInt32 bits) = .ok header := by
  have callFound : callIndex? sourceModule (.runtime (.inc amount true)) =
      some index :=
    forall₂_at (relation := fun amount callIndex =>
      callIndex? sourceModule (.runtime (.inc amount true)) = some callIndex)
      layout.incrementCalls amountAt indexAt
  obtain ⟨imp, imported, params, results, installed⟩ :=
    concreteIncrementRow spec callFound
  have trace := execResolvedIncrementLocalGet_overflow
    target.wasmModule hosts.env store locals layout.objectIndex bits index amount
    count header imp tail objectRead emptyStack imported params results installed
    heapAddress read ordinary nonpersistent headerCount overflow
  exact ⟨trace, by rfl, by simpa [failureStore] using read⟩

/-- Exact execution of the production compiled increment-body suffix through
an arbitrary safe prefix and the first overflowing call. The crossing header
is derived from the initial boxed UInt64 state; the concrete Wasm store reaches
that paid header and the trap leaves the heap unchanged. -/
theorem compiledPrefixFirstOverflow
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {amounts prefixAmounts suffix prefixIndices suffixIndices : List Nat}
    {amount index : Nat} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context
      (IncrementSequence.body amounts) sourceModule sourceFunction target hosts)
    (layout : CompiledSequenceLayout sourceModule sourceFunction
      spec.targetBody amounts)
    (amountsSplit : amounts = prefixAmounts ++ amount :: suffix)
    (indicesSplit : layout.incrementCallIndices = prefixIndices ++ index :: suffixIndices)
    (prefixLengths : prefixAmounts.length = prefixIndices.length)
    (store : Wasm.Store Host) (heap : MemoryState)
    (bits : UInt32) (payload : UInt64) (header : Header) (count : Nat)
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (boxed : BoxedObjectRel heap (Word32.ofUInt32 bits)
      .uint64 (.uint64 payload) header)
    (frontier : heap.FrontierInvariant)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (safePrefix : count + IncrementSequence.total prefixAmounts < UInt32.size)
    (firstOverflow : ¬ count + IncrementSequence.total prefixAmounts + amount <
      UInt32.size)
    (locals : Wasm.Locals)
    (objectRead : locals.get layout.objectIndex = some (.i32 bits))
    (emptyStack : locals.values = []) :
    ∃ priorHeap priorHeader finalStore,
      applyPrefix (Word32.ofUInt32 bits) heap prefixAmounts = .ok priorHeap ∧
      BoxedObjectRel priorHeap (Word32.ofUInt32 bits)
        .uint64 (.uint64 payload) priorHeader ∧
      priorHeader.refCount.toNat = count + IncrementSequence.total prefixAmounts ∧
      Wasm.exec 1 target.wasmModule (replaceHeap store heap) locals
        (incrementBody layout.objectIndex layout.incrementCallIndices) hosts.env =
        .Trap (failureStore finalStore
          (count + IncrementSequence.total prefixAmounts + amount))
          (failureMessage
            (count + IncrementSequence.total prefixAmounts + amount)) ∧
      finalStore.host.runtime.heap = priorHeap ∧
      finalStore.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
        .ok priorHeader := by
  have allCalls : List.Forall₂ (fun amount callIndex =>
      callIndex? sourceModule (.runtime (.inc amount true)) = some callIndex)
      (prefixAmounts ++ amount :: suffix)
      (prefixIndices ++ index :: suffixIndices) := by
    rw [← amountsSplit, ← indicesSplit]
    exact layout.incrementCalls
  have prefixCalls := forall₂_prefix allCalls prefixLengths
  have resolvedPrefix := concreteIncrementRows spec prefixCalls
  have amountAt : amounts[prefixAmounts.length]? = some amount := by
    rw [amountsSplit]
    rw [List.getElem?_append_right (by omega :
      prefixAmounts.length ≤ prefixAmounts.length)]
    simp
  have indexAt : layout.incrementCallIndices[prefixAmounts.length]? =
      some index := by
    rw [indicesSplit]
    rw [List.getElem?_append_right (by omega :
      prefixIndices.length ≤ prefixAmounts.length)]
    simp [prefixLengths]
  obtain ⟨priorHeap, prefixOperation, _priorFrontier, priorHeader,
      priorBoxed, priorPersistent, priorCount⟩ :=
    applyPrefix_boxed (Word32.ofUInt32 bits) heap payload header count
      prefixAmounts boxed frontier nonpersistent headerCount safePrefix
  have priorRead : priorHeap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok priorHeader := priorBoxed.headerRead
  have priorOrdinary : priorHeader.isPromotedTag = false := by
    have kindNe : (ObjectKind.boxed == ObjectKind.natural) = false := by decide
    simp [Header.isPromotedTag, priorBoxed.headerKind, kindNe]
  have initialHeapRead : (replaceHeap store heap).host.runtime.heap = heap := by
    simp [replaceHeap]
  let restCode := incrementCallsFrom layout.objectIndex suffixIndices ++
    [.localGet layout.objectIndex, .ret]
  let tail := .localGet layout.objectIndex :: .call index :: restCode
  obtain ⟨finalStore, prefixRun, finalHeapEq⟩ :=
    wasmPrefixResolved target.wasmModule hosts.env bits layout.objectIndex
      prefixAmounts prefixIndices tail (replaceHeap store heap) heap priorHeap
      locals resolvedPrefix objectRead emptyStack initialHeapRead prefixOperation
  have priorStoreRead : finalStore.host.runtime.heap.readLiveHeader
      (Word32.ofUInt32 bits) = .ok priorHeader := by
    rw [finalHeapEq]
    exact priorRead
  have postObjectRead : ({locals with values := []}).get layout.objectIndex =
      some (.i32 bits) := by
    simpa [Wasm.Locals.get] using objectRead
  have trace := compiledIncrementCall_overflow spec layout amountAt indexAt
    finalStore {locals with values := []} bits
    (count + IncrementSequence.total prefixAmounts) priorHeader restCode
    postObjectRead (by rfl) heapAddress priorStoreRead priorOrdinary
    priorPersistent priorCount firstOverflow
  have tailShape : incrementCallsFrom layout.objectIndex
      (index :: suffixIndices) ++ [.localGet layout.objectIndex, .ret] = tail := by
    simp [tail, restCode, incrementCallsFrom, List.append_assoc]
  have bodyRun : Wasm.exec 1 target.wasmModule (replaceHeap store heap) locals
      (incrementBody layout.objectIndex layout.incrementCallIndices) hosts.env =
      .Trap (failureStore finalStore
        (count + IncrementSequence.total prefixAmounts + amount))
        (failureMessage
          (count + IncrementSequence.total prefixAmounts + amount)) := by
    rw [incrementBody_eq_calls, indicesSplit, incrementCallsFrom_append]
    rw [List.append_assoc]
    rw [tailShape]
    rw [prefixRun]
    exact trace.1
  have finalHeaderRead : finalStore.host.runtime.heap.readLiveHeader
      (Word32.ofUInt32 bits) = .ok priorHeader := priorStoreRead
  exact ⟨priorHeap, priorHeader, finalStore, prefixOperation, priorBoxed,
    priorCount, bodyRun, finalHeapEq, finalHeaderRead⟩

end FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace
