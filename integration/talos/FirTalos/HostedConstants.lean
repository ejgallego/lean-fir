module

public import FirTalos.HostedSteps

/-!
# Literal bindings on the hosted Wasm32 path

Scalar literals push an immediate and write the destination local.
Natural and string literals use the resolved runtime call. Both paths
take two machine steps, including for a 64-bit result.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

variable {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {fn : Fir.Wasm.Function} {labels : LabelContext} {x : FVarId}
  {lit : LCNF.LitValue} {k : AbiKind} {program : Wasm.Program}
  {h g : Spec.Heap .bits32} {v : Spec.Value .bits32} {m : AddrMap}

private inductive Push : Wasm.Instruction → Wasm.Value → Prop
  | i32 (n : UInt32) : Push (.const n) (.i32 n)
  | i64 (n : UInt64) : Push (.constI64 n) (.i64 n)

private theorem push32 (n : UInt32) : Push (.const n)
    (physicalOfLane (ConcreteValue.word32 (Word32.ofUInt32 n)).toLaneValue) := by
  simp only [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32_value, UInt32.ofNat_toNat]
  exact .i32 _

private theorem scalar_shape (m : AddrMap)
    (scalar : ¬∃ p, RuntimeLiteral lit p)
    (value : Spec.literal h lit = .ok (g, v))
    (emitted : instructions source fn labels (compileLiteral k lit ++ [.localSet x]) = .ok program) :
    ∃ index inst c, g = h ∧ SpecValueRel m c v ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      program = [inst, .localSet index] ∧ Push inst (physicalOfLane c.toLaneValue) := by
  cases lit with
  | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
  | str s => exact False.elim (scalar ⟨_, .str s⟩)
  | _ =>
    simp only [compileLiteral, List.cons_append, List.nil_append,
      instructions, instruction, bind, Except.bind, pure, Except.pure] at emitted
    cases dest : findFVar? (fn.params.toList ++ fn.locals.toList) x with
    | none => simp [dest, throw] at emitted
    | some index =>
      simp only [dest, Except.ok.injEq] at emitted
      cases value
      cases emitted
      first
      | exact ⟨_, _, _, rfl, .uint8 _, rfl, rfl, .i32 _⟩
      | exact ⟨_, _, _, rfl, .uint16 _, rfl, rfl, .i32 _⟩
      | exact ⟨_, _, _, rfl, .uint32 _, rfl, rfl, push32 _⟩
      | exact ⟨_, _, _, rfl, .uint64 _, rfl, rfl, .i64 _⟩
      | exact ⟨_, _, _, rfl, .usize _, rfl, rfl, push32 _⟩

variable {E R : Type} (isAtomic : Wasm.Instruction → Bool)
  (trace : Wasm.Store Host → Array E)
  (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
  (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
  {initial : Wasm.Store Host}

private theorem Push.step {inst : Wasm.Instruction} {w : Wasm.Value}
    (shape : Push inst w)
    (i32 : ∀ n, isAtomic (.const n) = true)
    (i64 : ∀ n, isAtomic (.constI64 n) = true)
    (wm : Wasm.Module) (env : Wasm.HostEnv Host) (ls : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    let before : StructuredWasmState Host := ⟨initial, .running ls (inst :: rest), frames⟩
    let after : StructuredWasmState Host :=
      ⟨initial, .running {ls with values := w :: ls.values} rest, frames⟩
    StructuredWasmStep wm env before after ∧
      ∀ n, targetStepWithTerminal isAtomic trace terminal classify wm env n before = .inr after := by
  have exec : Wasm.execOne 1 wm initial ls inst env =
      .Fallthrough initial {ls with values := w :: ls.values} := by
    cases shape <;> simp only [Wasm.execOne.eq_def]
  refine ⟨.atomic (by cases shape <;> trivial) exec, ?_⟩
  intro n
  cases shape with
  | i32 => simp only [targetStepWithTerminal, i32, ↓reduceIte, exec]
  | i64 => simp only [targetStepWithTerminal, i64, ↓reduceIte, exec]

variable {tables : ClosureTables} {mod : Spec.Module} {st next : Spec.State .bits32}
  {sc : Spec.Scope .bits32} {decl : LCNF.LetDecl .impure} {tail : Spec.Code}
  {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}

/-- All seven literal forms have one uniform machine segment. The target
preserves the caller stack and updates exactly the selected numeric local.
The next store has the related heap and keeps the entire runtime outside it. -/
theorem all_literals {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat}
    (small : SmallRun mod oracle entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (literal : decl.value = .lit lit)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (rel : HeapRel tables st.rt.heap initial.host.runtime.heap m)
    (budget : WithinCharge initial.host.runtime.heap st.rt.heap)
    (ls : Wasm.Locals) (shape : fn.params.size + fn.locals.size =
      ls.params.length + ls.locals.length)
    (i32 : ∀ v, isAtomic (.const v) = true)
    (i64 : ∀ v, isAtomic (.constI64 v) = true)
    (atomic : ∀ i, isAtomic (.localSet i) = true)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    ∃ (index : Nat) (out : Wasm.Locals) (final : Wasm.Store Host) (m' : AddrMap)
      (c : ConcreteValue) (v : Spec.Value .bits32),
      findFVar? (fn.params.toList ++ fn.locals.toList) decl.fvarId = some index ∧
      next = { st with rt.heap := next.rt.heap
                       control := .code { sc with env := (decl.fvarId, v) :: sc.env } tail } ∧
      (final = initial ∨ final = replaceHeap initial final.host.runtime.heap) ∧
      m.Extends m' ∧ HeapRel tables next.rt.heap final.host.runtime.heap m' ∧
      WithinCharge final.host.runtime.heap next.rt.heap ∧ SpecValueRel m' c v ∧
      LocalUpdate ls out index (physicalOfLane c.toLaneValue) ∧
      out.params.length = ls.params.length ∧ out.locals.length = ls.locals.length ∧
      out.values = ls.values ∧
      let before : StructuredWasmState Host := ⟨initial, .running ls (program ++ rest), frames⟩
      let after : StructuredWasmState Host := ⟨final, .running out rest, frames⟩
      let machine := targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2 before after ∧
        ∀ start time, atTime machine start time = .inr before →
          atTime machine start (time + 2) = .inr after := by
  by_cases useImport : ∃ p, RuntimeLiteral lit p
  · obtain ⟨p, runtime⟩ := useImport
    obtain ⟨idx, out, mem, a, m', v, found, eq, ext, heap, charge, val, update,
        pars, locals, stack, path, execute⟩ :=
      literal_let isAtomic trace terminal classify small reached ctrl literal runtime
        step compiled adapted resolved emitted rel budget ls shape atomic rest frames
    exact ⟨idx, out, replaceHeap initial mem, m', .word32 a, v, found, eq, .inr rfl,
      ext, heap, charge, val, update, pars, locals, stack, path, execute⟩
  obtain ⟨k, v, rfl, _, value, eq⟩ := step_literal literal ctrl step compiled
  obtain ⟨idx, inst, c, same, val, found, rfl, push⟩ :=
    scalar_shape m useImport value emitted
  obtain ⟨load, exec⟩ := Push.step (initial := initial) isAtomic trace terminal classify
    push i32 i64 target.wasmModule hosts.env ls (.localSet idx :: rest) frames
  obtain ⟨out, update, pars, locals, stack, write, assign⟩ :=
    assign_step isAtomic trace terminal classify found ls (by simpa using shape) (atomic idx)
      (physicalOfLane c.toLaneValue) target.wasmModule hosts.env initial rest frames
  refine ⟨idx, out, initial, m, c, v, found, eq, .inl rfl, .refl _, same.symm ▸ rel,
    same.symm ▸ budget, val, update, pars, locals, stack, .cons load (.single write), ?_⟩
  intro start time reachedTime
  rw [atTime_succ, atTime_succ, reachedTime]
  simp only [List.cons_append, List.nil_append, exec]
  exact assign (time + 1)

end FirTalos.HostedSteps
