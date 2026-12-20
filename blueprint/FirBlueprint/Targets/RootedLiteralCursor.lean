import FirBlueprint.Targets.RootedPaidAdvance

/-! A continuation quantified over every postcondition fixes its intermediate store. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {s t : MachineState} {physical : StructuredWasmState Host} {reserve : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}
  {shape : PureExternalResultShape}

variable {next : Wasm.Store Host} {ls : Wasm.Locals} {idx : Nat} {nw : RefinementWitness}
  {tape : Wasm.Program} {module : Wasm.Module} {host : Wasm.HostEnv Host}

theorem storeDetermined {next' : Wasm.Store Host} {ls' : Wasm.Locals} {nw' : RefinementWitness}
    {rt' : RuntimeState} {val' : Value}
    (first : FirTalos.Concrete.LetStepSimulates ctx fn module host decl tape rt after env val
      st next locals ls idx w nw)
    (second : FirTalos.Concrete.LetStepSimulates ctx fn module host decl tape rt rt' env val'
      st next' locals ls' idx w nw') : next = next' := by
  have left := first.2.2.2 []
    (fun c => c = .Fallthrough next {ls with values := []}) [] (Wasm.wp_nil.mpr rfl)
  have right := second.2.2.2 []
    (fun c => c = .Fallthrough next' {ls' with values := []}) [] (Wasm.wp_nil.mpr rfl)
  unfold Wasm.wp at left right
  obtain ⟨n,run⟩ := left
  obtain ⟨m,run'⟩ := right
  exact (Wasm.Continuation.Fallthrough.inj
    ((run (n+m) (by omega)).symm.trans (run' (n+m) (by omega)))).1

theorem literalCursor {valueCode : List Fir.Wasm.Instruction}
    (spec : ConcreteSupportedFunction program ctx body sym fn target hosts)
    (literal : NaturalLiteralSupported ctx decl)
    (frame : ConcreteLocalFrameAligned fn rt env st locals w)
    (space : st.host.runtime.heap.AddressSpaceBudget reserve)
    (paid : directLetAllocationCost decl ≤ reserve)
    (compiled : compileLetValue ctx decl = .ok valueCode)
    (adapted : FirTalos.instructions sym fn [] valueCode = .ok tape)
    (found : FirTalos.findFVar? (functionBindings fn) decl.fvarId = some idx)
    (step : FirTalos.Concrete.LetStepSimulates ctx fn target.wasmModule hosts.env decl tape
      rt after env val st next locals ls idx w nw) :
    next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor +
      directLetAllocationCost decl := by
  obtain ⟨n,op,kind,written⟩ := literal
  have eq : directLetAllocationCost decl = naturalAllocationBytes n := by
    simp [directLetAllocationCost,op]
  rw [eq] at paid ⊢
  obtain ⟨heap,word,made,_⟩ :=
    step.2.1.1.heap.frontier.allocateNatural_eq_ok_of_budget n space paid
  have atSlot : (functionBindings fn)[idx]?.map Prod.snd = some .tobject := by
    obtain ⟨j,h,k⟩ := spec.localsAligned written
    cases Option.some.inj (h.symm.trans found)
    exact k
  cases Except.ok.inj (compiled.symm.trans (compileLetValue_naturalLiteral op kind))
  cases h : FirTalos.callIndex? sym (.runtime (.literal (.nat n) .tobject)) with
  | none => simp [FirTalos.instructions,FirTalos.instruction,h] at adapted
  | some id =>
    have eq : tape = [.call id] := by
      simp [FirTalos.instructions,FirTalos.instruction,h] at adapted
      exact (Except.ok.inj adapted).symm
    subst tape
    obtain ⟨imp,imported,inside,contract,params,results⟩ := spec.naturalLiteralCall h
    obtain ⟨updated,set⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := locals) (frame.validIndex found) (value := .i32 (UInt32.ofNat word.value))
    obtain ⟨_,_,_,_,_,exactStep⟩ :=
      letStepSimulates_naturalLiteral (context := ctx) op step.2.1 found atSlot made imported
        spec.hostsSatisfy inside contract params results set
    rw [storeDetermined step exactStep]
    exact NatAddRun.cursor step.2.1.1.heap.frontier made

end FirBlueprint.Targets.Rooted
