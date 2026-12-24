import FirTalos.HostedClosureCreate

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

open private reenter from FirTalos.HostedContinuation

variable {spell : Lean.Name → String}
variable {E R : Type} {view : Array ConcreteExternalEvent → Array E}
  {event : E → Observed → Prop} {seed : AddrMap} {mod : Spec.Module}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {decl : LCNF.LetDecl .impure} {tail : Spec.Code}
  {st next : Spec.State .bits32} {ctx : Fir.Wasm.Context}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {stack : List Wasm.Value} {outer : Wasm.Program} {frames : List StructuredWasmFrame}
  {before : StructuredWasmState Host} {raw : Array Spec.Arg} {f : Name}
  {isAtomic : Wasm.Instruction → Bool}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}

/-- A PAP let executes on the real hosted machine when its source allocation
fits. The imported call and local store are emitted from the compiled let,
allocation follows the collected module tables, and the result reenters the
compiled continuation with the extended heap relation. -/
theorem CodeImage.advance_pap
    {time : Nat}
    (current : CodeImage mod (ClosureTables.ofModule source) seed ctx source fn labels
      stack outer frames view event st before)
    (ctrl : st.control = .code sc (.let decl tail))
    (pap : decl.value = .pap f raw)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (program : ctx.program = mod.program)
    (lowered : lowerWithTailCalls mod.program = .ok source)
    (body : ∀ {valueCode : List Fir.Wasm.Instruction},
      compileLetValue ctx decl = .ok valueCode →
      ∃ rawSource, Fir.Wasm.lower mod.program = .ok rawSource ∧
        ∃ lowerFn ∈ rawSource.functions, Coverage.Fragment valueCode lowerFn.body)
    (small : source.runtimeOperations.size ≤ UInt32.size)
    (room : heapBase + heapBytes next.rt.heap ≤ wordModulus)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (dispatch : before.store.host.closureDispatch = source.closureDispatch)
    (descriptors : before.store.host.closureDescriptors = source.closureDescriptors)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (setAtomic : ∀ index, isAtomic (.localSet index) = true)
    (start : StructuredWasmState Host)
    (atStart : atTime (targetStepWithTerminal isAtomic
      (fun store => view store.host.runtime.trace) terminal
      (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      start time = .inr before) :
    ∃ (d : Spec.Decl) (xs : Array (Spec.Value .bits32)) (address : Word32) (mem : MemoryState)
      (m m' : AddrMap) (index : Nat) (ls out : Wasm.Locals) (rest : Wasm.Program),
      mod.program.findDecl? f = some d ∧ raw.mapM sc.arg = .ok xs ∧ xs.size = raw.size ∧
      (∀ value ∈ xs, value.matchesType .tobject = true) ∧
      let allocation := Spec.alloc st.rt.heap (.closure f d.params.size xs)
      next = { st with
        rt.heap := allocation.1
        control := .code {sc with env := (decl.fvarId, allocation.2) :: sc.env} tail } ∧
      seed.Extends m ∧ m.Extends m' ∧ HeapRel (ClosureTables.ofModule source) next.rt.heap
        (replaceHeap before.store mem).host.runtime.heap m' ∧
      SpecValueRel m' (.word32 address) allocation.2 ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) decl.fvarId = some index ∧
      LocalUpdate ls out index (.i32 (UInt32.ofNat address.value)) ∧
      out.params.length = ls.params.length ∧ out.locals.length = ls.locals.length ∧
      out.values = stack ∧
      let after : StructuredWasmState Host :=
        ⟨replaceHeap before.store mem, .running out rest, frames⟩
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) (raw.size + 2) before after ∧
      atTime (targetStepWithTerminal isAtomic
        (fun store => view store.host.runtime.trace) terminal
        (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
        start (time + raw.size + 2) = .inr after ∧
      CodeImage mod (ClosureTables.ofModule source) seed ctx source fn labels stack outer
        frames view event next after := by
  obtain ⟨trace, world, saved, fullScope, fullBody, compiledBody, emittedProgram,
    ls, map, state, compiledBodyOk, emittedBody, running, same, seedExtends, heap, budget,
    ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  have emitted : ∃ program, instructions source fn labels compiledBody = .ok program ∧
      before.control = .running ls (program ++ outer) :=
    ⟨emittedProgram, by simpa using emittedBody, running⟩
  have prefixResult := partialApply_reachedCall_noBudget
    (m := map) (ctrl := ctrl) (compiled := compiledBodyOk) (emitted := emitted)
    (seedExtends := seedExtends) (heap := heap) (image := image) (saved := saved)
    pap step program constAtomic getAtomic start atStart
  obtain ⟨initial, d, xs, args, kinds, result, id, callIndex, valueCode,
    suffixCode, suffixProgram, rest, seedExtends', initialSame, heapAtCall, found, boxed, lt,
    mapped, len, objects, sourceShape, valueCompiled, codeShape, tailCompiled,
    suffixEmitted, restEq, count, fields, loads, values, decoded, called, foundLocal,
    callSetEmitted, atCallPath, atCallTime⟩ := prefixResult
  subst initial rest
  obtain ⟨rawSource, rawLowered, lowerFn, lowerFnMember, fragment⟩ := body valueCompiled
  have indexed := Coverage.lowerWithTailCalls_indexed rawLowered lowered lowerFnMember fragment
  have runtimeMember : RuntimeOp.partialApply f d.params.size raw.size kinds result ∈
      source.runtimeOperations := by
    exact indexed _ (by rw [codeShape]; simp)
  have closureShape := lowered_closure_shape lowered small runtimeMember
  have resolves : (ClosureTables.ofModule source).resolves f kinds = true :=
    (mem_moduleClosures.mp closureShape).2
  have captures : Captures map kinds xs (args.map ConcreteValue.toLaneValue) :=
    Captures.of_fields (count.trans len.symm) fields objects values
  have aritySmall : d.params.size < 65536 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp boxed).1).1).2
  have arityFits : d.params.size < UInt32.size :=
    Nat.lt_trans aritySmall (by decide : 65536 < UInt32.size)
  have allocRoom : heapBase + heapBytes
      (Spec.alloc st.rt.heap (.closure f d.params.size xs)).1 ≤ wordModulus := by
    simpa [sourceShape] using room
  obtain ⟨mem, address, m', allocated, mapExt, heapAfter, valueRelated, chargeAfter⟩ :=
    heapAtCall.closure_of_captures budget captures resolves (by rw [len]; exact lt)
      arityFits allocRoom
  let physicalArgs := fieldValues (args.toList.map (fun arg =>
    match arg with | .word32 word => word | _ => Word32.zero))
  have decodedLanes : decodePhysicalLanes 0 kinds.toList physicalArgs =
      .ok (args.map ConcreteValue.toLaneValue).toList := by
    rw [Array.toList_map]
    exact decoded
  have physicalCount : physicalArgs.length = kinds.size := by
    calc
      physicalArgs.length = args.size := by simp [physicalArgs, fieldValues]
      _ = raw.size := values.1.trans len
      _ = kinds.size := count.symm
  obtain ⟨localIndex, out, localFound, write, pars, locals, valuesOut,
    callPath, callTime⟩ := partialApply_call_set_segment
      (observe := viewEvents view) (terminal := terminal) (fallback := fallback)
      adapted resolved callSetEmitted dispatch descriptors count.symm physicalCount
      decodedLanes allocated image.shape setAtomic
      (rest := suffixProgram ++ outer) (frames := frames)
  have indexEq : localIndex = callIndex :=
    Option.some.inj (localFound.symm.trans foundLocal)
  subst localIndex
  let after : StructuredWasmState Host :=
    ⟨replaceHeap before.store mem, .running out (suffixProgram ++ outer), frames⟩
  let alloc := Spec.alloc st.rt.heap (.closure f d.params.size xs)
  have heap' : HeapRel (.ofModule source) next.rt.heap mem m' := by
    rw [sourceShape]
    exact heapAfter
  have bind : BindingAfter (.ofModule source) st sc decl.fvarId tail map
      (fun _ => True) fn before.store ls (suffixProgram ++ outer) frames next after := by
    refine ⟨alloc.2, out, m', ?_, rfl, rfl, valuesOut, .inr rfl, mapExt, heap', ?_,
      ⟨image.assign foundLocal mapExt valueRelated write pars locals⟩⟩
    · rw [sourceShape]
      rfl
    · rw [sourceShape]
      exact chargeAfter
  refine ⟨d, xs, address, mem, map, m', callIndex, ls, out, suffixProgram ++ outer,
    found, mapped, len, objects, sourceShape, seedExtends, mapExt, heap', valueRelated,
    foundLocal, write, pars, locals, valuesOut.trans same, ?_, ?_, ?_⟩
  · exact FinitePath.trans atCallPath callPath
  · exact callTime start (time + raw.size) atCallTime
  · exact reenter (decl := decl) trace world tailCompiled suffixEmitted same seedExtends bind

end FirTalos.HostedSteps
