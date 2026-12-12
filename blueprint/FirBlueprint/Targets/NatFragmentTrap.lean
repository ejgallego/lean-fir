import FirBlueprint.Targets.NatFragmentPressure

/-! Follow a paid prefix to the precise failing import. Each successful
materialization preserves the semantic environment and advances the cursor
by exactly its analyzed price. -/

open private NatFrame NatFrame.runtimeRelated NatFrame.budget NatFrame.installed NatFrame.emptyStack
  NatFrame.read NatFrame.write wpCallBind literalInstalled additionInstalled entryFrame
  from FirBlueprint.Targets.NatFragmentPreservation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

private theorem trapBody (p : EntryProfile program entryName)
    (k : AbiKind) {entryBody body : Wasm.Program} {hosts : ResolvedHosts}
    {st : Wasm.Store Host} {ls : Wasm.Locals} {w : RefinementWitness}
    {values : Name → Form} {a b stop n : Nat}
    (resolved : resolveHosts (p.symbolic k) = .ok hosts)
    (layout : CodeLayout p.bindings (p.symbolic k) borrowed produced code body)
    (frame : NatFrame p (borrowed ++ produced) (specialize values a b) rt env st ls w 0)
    (failed : firstUnpaid st.host.runtime.heap.heapCursor ((analyze values code).demands a b) =
      some (stop, n)) :
    Wasm.wp (p.physicalModule k entryBody) body (ConcreteFunctionFaultPost (unpaidPost stop n))
      st ls hosts.env := by
  induction layout generalizing values rt env st ls w with
  | ret => simp [analyze, Formula.demands, firstUnpaid] at failed
  | @literal produced decl tail body natural slot index value found imported next ih =>
    let f := Form.mk 0 0 natural
    have eq : f.atPair a b = natural := by simp [Form.atPair, f]
    have shape : (analyze values (.let decl tail)).demands a b =
        natural :: (analyze (writeForm values decl.fvarId f) tail).demands a b := by
      simp only [analyze, value, Formula.prepend, Formula.demands, List.map_cons,
        show Form.mk 0 0 natural = f from rfl, eq]
    rw [shape, firstUnpaid] at failed
    dsimp only at failed
    have rel := (NatFrame.runtimeRelated frame)
    have stack : {ls with values := []} = ls := by
      have empty := (NatFrame.emptyStack frame)
      cases ls
      cases empty
      rfl
    split at failed
    · rename_i fits
      have paid : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes natural) :=
        ⟨(NatFrame.budget frame).1, fits⟩
      obtain ⟨heap, word, allocated, rest⟩ :=
        rel.heap.frontier.allocateNatural_eq_ok_of_budget natural paid (Nat.le_refl _)
      obtain ⟨_, extension, _, invoked, after, repr⟩ :=
        naturalLiteralStep_of_refines rel allocated
      have installed := NatFrame.installed frame
      obtain ⟨updated, stored, nextFrame⟩ :=
        NatFrame.write frame found extension after installed (rest.weaken (Nat.zero_le _)) rfl repr
      rw [← NatAddRun.cursor rel.heap.frontier allocated] at failed
      have nextWP := ih (values := writeForm values decl.fvarId f)
        (by rw [specialize_write, eq]; exact nextFrame) failed
      have call : (naturalLiteralFn natural).invoke st [] =
          .Return [.i32 (UInt32.ofNat word.value)] (replaceHeap st heap) := invoked
      have wp := wpCallBind (arguments := []) (p.physicalImport k entryBody imported)
        (literalInstalled resolved imported) rfl rfl call (NatFrame.emptyStack frame) stored nextWP
      simpa only [List.reverse_nil, stack] using wp
    · rename_i short
      obtain ⟨eqStop, eqN⟩ := Prod.mk.inj (Option.some.inj failed)
      subst stop n
      have exhausted := NatAddRun.exhausted (n := natural) rel.heap.frontier (NatFrame.budget frame)
        (fun pay => short pay.2)
      have wp := wpUnpaid (args := []) (locals := ls) (n := natural) (tail := .localSet slot :: body)
        (st := st) (p.physicalImport k entryBody imported) (literalInstalled resolved imported) rfl
        (by simp only [naturalLiteralFn, naturalLiteralStep,
          show (clearFailure st).host.runtime.heap = st.host.runtime.heap by rfl, exhausted])
      simpa only [List.reverse_nil, stack] using wp
  | @add produced decl tail body x y xSlot ySlot slot index op xMem yMem xFound yFound found imported next ih =>
    let f := (values x.name).plus (values y.name)
    let sum := (specialize values a b) x.name + (specialize values a b) y.name
    have eq : f.atPair a b = sum := Form.sum ..
    have shape : (analyze values (.let decl tail)).demands a b =
        sum :: (analyze (writeForm values decl.fvarId f) tail).demands a b := by
      simp only [analyze, op, Formula.prepend, Formula.demands, List.map_cons,
        show (values x.name).plus (values y.name) = f from rfl, eq]
    rw [shape, firstUnpaid] at failed
    dsimp only at failed
    have rel := (NatFrame.runtimeRelated frame)
    obtain ⟨u, l, _, left, loadedX, first⟩ := NatFrame.read frame xMem xFound
    obtain ⟨v, r, _, right, loadedY, second⟩ := NatFrame.read frame yMem yFound
    let stacked := physicalOfLane (.word32 l) :: ls.values
    have afterX : ({ls with values := stacked} : Wasm.Locals).get ySlot =
        some (physicalOfLane (.word32 r)) := loadedY
    rw [Wasm.wp_localGet_cons, loadedX]
    change Wasm.wp (p.physicalModule k entryBody)
      (.localGet ySlot :: .call index :: .localSet slot :: body)
      (ConcreteFunctionFaultPost (unpaidPost stop n)) st {ls with values := stacked} hosts.env
    rw [Wasm.wp_localGet_cons, afterX]
    split at failed
    · rename_i fits
      have paid : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes sum) :=
        ⟨(NatFrame.budget frame).1, fits⟩
      obtain ⟨after, word, _, extension, invoked, related, repr, _, installed, remaining⟩ :=
        additionHostStep rel (NatFrame.installed frame) first second left right paid (Nat.le_refl _)
      obtain ⟨heap, _, made, _⟩ :=
        rel.heap.frontier.allocateNatural_eq_ok_of_budget sum paid (Nat.le_refl _)
      have cursor : after.host.runtime.heap.heapCursor =
          st.host.runtime.heap.heapCursor + naturalAllocationBytes sum := by
        have call := NatAddRun.primitive rel (NatFrame.installed frame) first second left right
        rw [invoked, made] at call
        rw [(Wasm.HostResult.Return.inj call).2]
        exact NatAddRun.cursor rel.heap.frontier made
      have same : (additionRuntime rt u v sum).heap = (literal rt (.nat sum)).1.heap := rfl
      obtain ⟨updated, stored, nextFrame⟩ := NatFrame.write frame found extension related installed
        (remaining.weaken (Nat.zero_le _)) same repr
      rw [← cursor] at failed
      have nextWP := ih (values := writeForm values decl.fvarId f)
        (by rw [specialize_write, eq]; exact nextFrame) failed
      have wp := wpCallBind (p.physicalImport k entryBody imported) (additionInstalled resolved imported)
        rfl rfl invoked (NatFrame.emptyStack frame) stored nextWP
      simpa [stacked, (NatFrame.emptyStack frame)] using wp
    · rename_i short
      obtain ⟨eqStop, eqN⟩ := Prod.mk.inj (Option.some.inj failed)
      subst stop n
      have exhausted := NatAddRun.exhausted (n := sum) rel.heap.frontier (NatFrame.budget frame)
        (fun pay => short pay.2)
      have call := NatAddRun.primitive rel (NatFrame.installed frame) first second left right
      rw [exhausted] at call
      have wp := wpUnpaid (locals := ls) (n := sum) (tail := .localSet slot :: body)
        (p.physicalImport k entryBody imported) (additionInstalled resolved imported) rfl call
      simpa [stacked, (NatFrame.emptyStack frame)] using wp


theorem EntryProfile.traps (p : EntryProfile program entryName)
    {hosts : ResolvedHosts} {st : Wasm.Store Host} {w : RefinementWitness} {l r : Word32}
    {u v : Value} {a b stop n : Nat}
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (related : ConcreteRuntimeRel st.host.runtime w rt) (installed : st.host.externals = natAddProvider)
    (first : ValueRel w .tobject (.word32 l) u) (second : ValueRel w .tobject (.word32 r) v)
    (left : NatArgument rt u a) (right : NatArgument rt v b)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (failed : firstUnpaid st.host.runtime.heap.heapCursor ((formula program entryName).demands a b) =
      some (stop, n)) :
    ConcreteExportTrapsWith hosts.env target.wasmModule entryName.toString st
      [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] (unpaidPost stop n) := by
  obtain ⟨k, compatible, lowered⟩ := p.lowered
  cases Except.ok.inj (lower.symm.trans lowered)
  obtain ⟨other, body, adapted, eq, layout⟩ := p.adapted k compatible
  cases Except.ok.inj (adapt.symm.trans adapted)
  rw [p.formula_eq] at failed
  have frame := entryFrame p body related installed first second left right valid
  rw [← specialize_input] at frame
  have wp := trapBody p k (entryBody := body) resolve layout frame failed
  rw [eq]
  let index := (p.symbolic k).imports.size
  have length : (p.physicalModule k body).imports.length = index := by
    simp [EntryProfile.physicalModule, index]
  refine ⟨index, by simp [EntryProfile.physicalModule, Wasm.Module.findExport, index], ?_⟩
  apply concreteTrapsWith_of_wp_body_at (function := p.physicalFunction body)
  · exact List.getElem?_eq_none (by rw [length])
  · rw [length, Nat.sub_self]
    rfl
  · exact wp

end FirBlueprint.Targets.NatFragment
