import FirBlueprint.Targets.NumericFaultStep

/-! Locate the first unpaid binding using only the source environment, runtime and starting cursor. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.Rooted

namespace FirBlueprint.Targets.NumericFault

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {after : RuntimeState}
  {st last : Wasm.Store Host} {w : RefinementWitness} {ls : Wasm.Locals}
  {m : Wasm.Module} {host : Wasm.HostEnv Host} {msg : String}
  {p q : StructuredWasmState Host} {reserve : Nat}

structure Stop where
  binder : FVarId
  cursor : Nat
  bytes : Nat
  completed : Nat
  error : MemoryError
  deriving BEq

def first? (program : Fir.LeanIR.ImpureProgram) (rt : RuntimeState) (env : Env) (cursor : Nat) :
    LCNF.Code .impure → Option Stop
  | .let decl tail => do
    let r ← one? program rt env decl
    if cursor + r.bytes ≤ wordModulus then
      first? program r.runtime (bind env decl.fvarId r.value) (cursor+r.bytes) tail
    else return ⟨decl.fvarId,cursor,r.bytes,rt.trace.size,requestError decl cursor r.bytes⟩
  | _ => none

theorem measure {req : ExternalRequest} {sh : PureExternalResultShape}
    (called : source.call req rt = .ok (sh.response rt)) :
    ∃ a, compute? rt req = some a ∧ a.shape.response rt = sh.response rt ∧ a.shape.cost = sh.cost := by
  have known : ∃ a, compute? rt req = some a ∧ a.shape.response rt = sh.response rt := by
    by_cases name : req.name = ``Nat.add
    · simp only [source,name,↓reduceIte] at called
      obtain ⟨a,b,input,eq⟩ := NatFragment.Provider.implements _ _ _ called
      exact ⟨_,ExternalSite.add input,eq.symm⟩
    · simp only [source,name,↓reduceIte] at called
      obtain ⟨op,named,z,input,eq⟩ := Signed.implements _ _ _ called
      exact ⟨_,signed named input,(signedShape_eq z rt).2.1.trans eq⟩
  obtain ⟨a,h,eq⟩ := known
  refine ⟨_,h,eq,price_eq rt eq ?_⟩
  rw [a.kind]
  have wide := Rooted.object rt a.kind
  rw [eq] at wide
  cases sh with
  | integer | natural => rfl
  | scalar b => cases b <;> cases wide

theorem predicted {sh : PureExternalResultShape}
    (site : ExternalCallShape ctx source rt env decl after v)
    (response : site.response = sh.response rt) :
    one? ctx.program rt env decl = some ⟨after,v,sh.cost⟩ := by
  obtain ⟨a,h,eq,price⟩ := measure (sh := sh) (site.semanticCalled.trans (congrArg Except.ok response))
  simp [one?,site.valueEq,site.declarationFound,site.argumentsEvaluated,Except.toOption,h,eq,price,
    site.nextRuntimeEq,site.sourceValueEq,response]

theorem direct {n : Nat} (op : decl.value = .lit (.nat n))
    (made : SourceLetResult ctx rt env decl after v) :
    one? ctx.program rt env decl = some ⟨after,v,directLetAllocationCost decl⟩ := by
  have actual : SourceLetResult ctx rt env decl (Fir.LeanIR.Impure.literal rt (.nat n)).1
      (Fir.LeanIR.Impure.literal rt (.nat n)).2 := by
    simp [SourceLetResult,evalLetValue,op,Pure.pure,Except.pure]
  obtain ⟨rfl,rfl⟩ := SourceLetResult.deterministic made actual
  simp [one?,op,directLetAllocationCost]

theorem clear {result : NumericBody.Result} (body : Body program code) (cursor : Nat)
    (pred : predict? program rt env code = some result)
    (room : cursor + result.bytes ≤ wordModulus) :
    first? program rt env cursor code = none := by
  induction body generalizing rt env cursor result with
  | @cons decl tail _ _ ih =>
    rw [predict?] at pred
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at pred
    obtain ⟨r,h,rest,later,rfl⟩ := pred
    change cursor + (r.bytes + rest.bytes) ≤ wordModulus at room
    simpa [first?,h,show cursor + r.bytes ≤ wordModulus by omega] using
      ih (cursor + r.bytes) later (by omega)
  | ret => simp [first?]

/-! The first unpaid producer is reached along the real structured machine path. -/

open private executeStep_source_let from FirTalos.Correctness.Program

variable {body : LCNF.Code .impure}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {cost steps : Nat}

theorem reach (path : PaidBody ctx source spec.sourceResultKind rt env code after v steps cost)
    (priced : Rooted.Priced code)
    (aligned : Focus spec source (sourceCodeState ctx rt env code) code reserve p)
    (installed : Rejects p.store.host.externals)
    (full : p.store.host.runtime.heap.heapCursor + reserve = wordModulus)
    (short : reserve < cost) :
    ∃ stop, first? ctx.program rt env p.store.host.runtime.heap.heapCursor code = some stop ∧
      wordModulus < stop.cursor + stop.bytes ∧ Stops target.wasmModule hosts.env p stop.cursor stop.completed stop.error := by
  induction path generalizing p reserve with
  | ret => omega
  | @direct rt env decl tail next out final result steps cost supported made _ ih =>
    rw [Rooted.Priced] at priced
    have head := priced.1
    rcases head with ⟨n,op,kind⟩|⟨name,xs,op⟩
    · have h := direct op made
      have price : directLetAllocationCost decl = naturalAllocationBytes n := by
        simp [directLetAllocationCost,op]
      by_cases fits : directLetAllocationCost decl ≤ reserve
      · have step := executeStep_source_let source ctx rt next env decl tail out made
        obtain ⟨_,q,run,resumed,table,moved⟩ := directAdvance aligned supported fits made step
        have cursor := moved priced.1
        obtain ⟨stop,found,overflow,trap⟩ := ih priced.2 resumed (by rw [table]; exact installed)
          (by omega) (by omega)
        refine ⟨stop,?_,overflow,trap.before run⟩
        rw [cursor] at found
        simpa [first?,h,show p.store.host.runtime.heap.heapCursor +
          directLetAllocationCost decl ≤ wordModulus by omega] using found
      · refine ⟨⟨decl.fvarId,p.store.host.runtime.heap.heapCursor,directLetAllocationCost decl,rt.trace.size,
          requestError decl p.store.host.runtime.heap.heapCursor (directLetAllocationCost decl)⟩,
          ?_,by dsimp; omega,?_⟩
        · simp [first?,h,show ¬ p.store.host.runtime.heap.heapCursor +
            directLetAllocationCost decl ≤ wordModulus by omega]
        dsimp only
        rw [price]
        exact literal op kind aligned (by omega)
    · exact ((supported []).value_ne_fap name xs op).elim
  | @call rt env decl tail next out final result steps cost site shape kind response _ ih =>
    rw [Rooted.Priced] at priced
    have h := predicted site response
    by_cases fits : shape.cost ≤ reserve
    · obtain ⟨_,_,q,run,resumed,table,moved⟩ := pureAdvance site kind response fits aligned
      obtain ⟨stop,found,overflow,trap⟩ := ih priced.2 resumed (by rw [table]; exact installed)
        (by omega) (by omega)
      refine ⟨stop,?_,overflow,trap.before run⟩
      rw [moved] at found
      simpa [first?,h,show p.store.host.runtime.heap.heapCursor + shape.cost ≤ wordModulus
        by omega] using found
    · refine ⟨⟨decl.fvarId,p.store.host.runtime.heap.heapCursor,shape.cost,rt.trace.size,
        requestError decl p.store.host.runtime.heap.heapCursor shape.cost⟩,?_,by dsimp; omega,
        external site response aligned installed (by omega)⟩
      simp [first?,h,show ¬ p.store.host.runtime.heap.heapCursor + shape.cost ≤ wordModulus
        by omega]

end FirBlueprint.Targets.NumericFault
