import FirBlueprint.Targets.UnifiedFragmentCallPreservation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

/-- A let value pushes one related physical value and transfers the unspent
allocation reserve to the code following the assignment. -/
def ValueRun (wasm : Wasm.Module) (hosts : FirTalos.Concrete.ResolvedHosts) (code : Wasm.Program)
    (store : Wasm.Store Host) (locals : Wasm.Locals) (w : RefinementWitness) (middle : RuntimeState)
    (kind : AbiKind) (value : Value) (reserve : Nat) : Prop :=
  ∃ after next physical, w.Extends next ∧ ExecutionState unifiedProvider middle after next reserve ∧
    PhysicalValueRel next kind physical value ∧ ∀ rest Q,
    Wasm.wp wasm rest Q after {locals with values := [physical]} hosts.env →
    Wasm.wp wasm (code ++ rest) Q store locals hosts.env

theorem BodyRun.bindValue {wasm hosts ctx program fn labels symbolic scope joins result decl tail tape
    st ls w middle value pending final outcome reserve env}
    (ready : PreparedBody program ctx scope joins result (.let decl tail))
    (layout : LocalLayoutAligned ctx fn) (ad : CodeAdapted ctx symbolic fn labels (.let decl tail) tape)
    (frame : LocalFrame fn w env ls) (suffix : Wasm.Program)
    (head : ∀ {declared kind raw code}, unifiedAbi? decl.type = some declared →
      checkLet program scope declared decl.value = true → supportedLetDeclKind? program scope decl = some kind →
      compileLetValue ctx decl = .ok raw → instructions symbolic fn labels raw = .ok code →
      ValueRun wasm hosts code st ls w middle kind value pending)
    (body : ∀ {kind code after next updated},
      PreparedBody program ctx (insertLocal scope decl.fvarId kind) joins result tail →
      CodeAdapted ctx symbolic fn labels tail code → ExecutionState unifiedProvider middle after next pending →
      LocalFrame fn next (bind env decl.fvarId value) updated →
      BodyRun wasm hosts fn labels result (code ++ suffix) after updated next final outcome reserve) :
    BodyRun wasm hosts fn labels result (tape ++ suffix) st ls w final outcome reserve := by
  obtain ⟨_, _, ann, admitted, selected, slot, prepared⟩ := ready.letParts
  obtain ⟨_, _, _, _, _, rc, tc, ra, ta, index, rfl⟩ := CodeAdapted.let_eq ad
  obtain ⟨_, index', typed⟩ := layout slot
  obtain rfl := Option.some.inj (index'.symm.trans index)
  obtain ⟨_, _, _, grows, state, repr, ran⟩ := head ann admitted selected rc ra
  obtain ⟨ls', stored, frame'⟩ := frame.write grows index typed repr
  obtain ⟨last, control, growth, post, tailRun⟩ := body prepared ⟨_, tc, ta⟩ state frame'
  refine ⟨last, control, grows.trans growth, post, ?_⟩
  rw [List.append_assoc, List.cons_append]
  apply ran
  apply FirTalos.Concrete.wp_localSet_of_set stored
  rwa [← frame'.empty]

theorem ValueRun.host {wasm hosts code st ls w middle kind value reserve args after next physical idx imp} {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (prepared : ConstructorArgsReady ls code args) (empty : ls.values = [])
    (imported : wasm.imports[idx]? = some imp) (valid : hosts.env.Satisfies wasm hosts.spec)
    (within : idx < wasm.imports.length)
    (contract : hosts.spec.contracts[idx]? = some (fun s a r => r = step s a))
    (params : imp.params.length = args.length) (results : imp.results.length = 1)
    (called : step st args = .Return [physical] after)
    (extension : w.Extends next) (state : ExecutionState unifiedProvider middle after next reserve)
    (repr : PhysicalValueRel next kind physical value) :
    ValueRun wasm hosts (code ++ [.call idx]) st ls w middle kind value reserve := by
  refine ⟨after, next, physical, extension, state, repr, ?_⟩
  intro rest Q tail
  rw [List.append_assoc]
  have run := prepared.wp (module := wasm) (env := hosts.env) (store := st) (tail := ls.values)
    (rest := .call idx :: rest) (Q := Q)
  apply run
  apply FirTalos.Concrete.wp_exact_host_call_of_return imported valid within contract _ called
  · simpa [empty, params, results, List.drop_eq_nil_of_le] using tail
  · simp [empty, params, List.take_of_length_le]

open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering
open private FirBlueprint.Targets.CoreFragment.AllObjectFields.literal from FirBlueprint.Targets.CoreFragmentUniversal

private theorem literalTables {n st physical after}
    (called : (naturalLiteralFn n).invoke st [] = .Return [physical] after) :
    after.host.closureDispatch = st.host.closureDispatch ∧ after.host.closureDescriptors = st.host.closureDescriptors := by
  simp only [naturalLiteralFn, naturalLiteralStep] at called
  split at called <;> cases called
  exact ⟨rfl, rfl⟩

theorem ValueRun.literal {ctx scope declared kind decl lit raw symbolic fn labels code wasm hosts w runtime st ls reserve}
    (annotation : unifiedAbi? decl.type = some declared)
    (source : decl.value = .lit lit) (admitted : checkLet ctx.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? ctx.program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok raw) (adapted : instructions symbolic fn labels raw = .ok code)
    (calls : ConcreteRuntimeCallsAligned symbolic wasm hosts) (valid : hosts.env.Satisfies wasm.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime st w (directLetAllocationCost decl + reserve)) (empty : ls.values = []) :
    ValueRun wasm.wasmModule hosts code st ls w (literal runtime lit).1 kind (literal runtime lit).2 reserve := by
  have abi := abiOfUnified annotation
  have rawKind : letValueKind decl = .ok declared := by
    simp [letValueKind, source, checkedAbiKind, Fir.Wasm.abiKind, abi, Bind.bind, Except.bind, pure, Except.pure]
  cases fits : declared.acceptsLiteralInvariant lit with
  | false => simp [supportedLetDeclKind?, abiValueKind?, abi, source, fits] at selected
  | true =>
    have eq : declared = kind := by simpa [supportedLetDeclKind?, abiValueKind?, abi, source, fits] using selected
    subst declared
    have comp : raw = compileLiteral kind lit := by
      simpa [compileLetValue, rawKind, source, AbiKind.acceptsLiteral_of_acceptsLiteralInvariant fits,
        Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
    subst raw
    rw [source] at admitted
    cases lit with
    | nat n =>
      obtain ⟨args, idx, argEq, called, rfl⟩ := instructions_append_call_eq (argumentCode := [])
        (operation := .literal (.nat n) kind) adapted
      have eq : args = [] := by simpa [instructions, pure, Except.pure] using argEq.symm
      subst args
      obtain ⟨imp, impEq, hi, contract, params, results⟩ := calls called
      obtain ⟨after, word, next, step, related, repr, growth, installed, clear, budget⟩ :=
        naturalLiteralHostStep admitted state.related (reserve := reserve) (by simpa [directLetAllocationCost, source] using state.budget)
      have ⟨d, desc⟩ := literalTables step
      apply ValueRun.host ConstructorArgsReady.nil empty impEq valid hi contract params results step growth _ repr
      exact ⟨related, FirBlueprint.Targets.CoreFragment.AllObjectFields.literal state.objects _,
        installed.trans state.installed, clear, ⟨growth.closureDispatch.trans (state.tables.dispatch.trans d.symm),
          desc.trans (state.tables.descriptors.trans growth.closureDescriptors.symm)⟩, budget⟩
    | uint8 x =>
      cases kind <;> cases fits
      have cost : directLetAllocationCost decl = 0 := by simp [directLetAllocationCost, source]
      rw [cost, Nat.zero_add] at state
      simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at adapted
      subst code
      refine ⟨st, w, _, .refl _, state,
        PhysicalValueRel.word32 (word := Word32.ofUInt8 x) (.uint8 (value := x) rfl), ?_⟩
      intro rest Q tail
      simpa [Wasm.wp_const_cons, empty, Word32.ofUInt8] using tail
    | uint32 x =>
      cases kind <;> cases fits
      have cost : directLetAllocationCost decl = 0 := by simp [directLetAllocationCost, source]
      rw [cost, Nat.zero_add] at state
      simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at adapted
      subst code
      have repr : PhysicalValueRel w .uint32 (.i32 x) (.scalar (.uint32 x)) := by
        simpa [Word32.ofUInt32, UInt32.ofNat_toNat] using
          (PhysicalValueRel.word32 (word := Word32.ofUInt32 x) (.uint32 (value := x) rfl) :
            PhysicalValueRel w .uint32 _ _)
      refine ⟨st, w, _, .refl _, state, repr, ?_⟩
      intro rest Q tail
      simpa [Wasm.wp_const_cons, empty] using tail
    | uint64 x =>
      cases kind <;> cases fits
      have cost : directLetAllocationCost decl = 0 := by simp [directLetAllocationCost, source]
      rw [cost, Nat.zero_add] at state
      simp [compileLiteral, instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at adapted
      subst code
      refine ⟨st, w, _, .refl _, state, PhysicalValueRel.word64 (.uint64 (value := x)), ?_⟩
      intro rest Q tail
      simpa [Wasm.wp_constI64_cons, empty] using tail
    | _ => simp [checkLet] at admitted

end FirBlueprint.Targets.UnifiedFragment
