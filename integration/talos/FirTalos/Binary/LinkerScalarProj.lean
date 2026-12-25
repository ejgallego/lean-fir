import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.LinkerSameMemory
import FirTalos.ResidentScalarProj

/-!
# `scalarProj` as an operation of the linking theorem

Proves `Linking.Operation` for BOTH emitted resident scalar-projection helpers:
1. `ResidentRuntime.scalarProjectionFunction width byteOffset kind` — across all 6
   `AbiKind`s accepted by `ConcreteRuntime.scalarProjStep` (`.uint8`, `.uint16`,
   `.uint32`, `.uint64`, `.float32`, `.float`) with ZERO mismatches and ZERO
   `Header.ExactWords` assumptions.
2. `ResidentFloat.scalarProjectionFunction width byteOffset` — for `.float`, taking
   only `heapBase ≤ bits.toNat` on the operand of a succeeding call (no global
   `Header.ExactWords` assumption).
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentScalarProj
open private scalarProjectionFunction from Fir.Wasm.Emit.ResidentRuntime

/-- `ResidentRuntime.scalarProjectionFunction width byteOffset kind` implements
`.scalarProj width byteOffset kind` as a `Linking.Operation` over every store
relation `R` with `memory`, `clear`, and `ReadFault` (covers all 6 valid
`scalarProjStep` kinds with ZERO `Header.ExactWords` and ZERO extra per-call
hypotheses). -/
theorem operation_scalarProj {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i width byteOffset : Nat} {kind : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends (scalarProjFn width byteOffset kind))
    (closed : n.imports = []) (emitted : Emitted n)
    (function : scalarProjectionFunction width byteOffset kind = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (scalarProjFn width byteOffset kind)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change scalarProjStep width byteOffset kind a args = .Return vs a' at ran
  have hArgs : ∃ bits : UInt32, args = [.i32 bits] := by
    unfold scalarProjStep at ran
    dsimp only at ran
    match args with
    | [.i32 bits] => exact ⟨bits, rfl⟩
    | [.i64 _] | [.f32 _] | [.f64 _] | [.funcref _] => simp [trap] at ran
    | [] | _ :: _ :: _ => simp [trap] at ran
  obtain ⟨bits, rfl⟩ := hArgs
  have hOutEq : (∃ v, vs = [v]) ∧ a' = clearFailure a := by
    unfold scalarProjStep at ran
    cases kind <;> dsimp only at ran <;> first
      | (simp [trap] at ran; done)
      | (split at ran <;> first
          | (simp only [Wasm.HostResult.Return.injEq] at ran; exact ⟨⟨_, ran.1.symm⟩, ran.2.symm⟩)
          | simp [trap] at ran)
  obtain ⟨⟨v, rfl⟩, hStEq⟩ := hOutEq
  have hRuns := scalarProj_runs (env := ({} : HostEnv Unit)) (module := n) (st := b)
    (idx := i) (tail := tail) function adapted
    (by rw [closed]; rfl) (by rw [closed]; exact found) (memory rel) ran
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, hStEq ▸ clear rel⟩
  simp [hOut, resultsLen]

/-- `ResidentFloat.scalarProjectionFunction width byteOffset` implements
`.scalarProj width byteOffset .float` as a `Linking.Operation` over every store
relation `R` with `memory`, `clear`, `ReadFault`, and per-call `heapBase ≤ bits.toNat`
on the operand of a succeeding read (no global `Header.ExactWords` required). -/
theorem operation_floatScalarProj {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i width byteOffset : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends (scalarProjFn width byteOffset .float))
    (base : ∀ {a b bits v}, R a b →
      readScalarUInt64Field a.host.runtime.heap (Word32.ofUInt32 bits) width byteOffset = .ok v →
      heapBase ≤ bits.toNat)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : Fir.Wasm.Emit.ResidentFloat.scalarProjectionFunction width byteOffset = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (scalarProjFn width byteOffset .float)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change scalarProjStep width byteOffset .float a args = .Return vs a' at ran
  unfold scalarProjStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      split at ran
      · next val hRead =>
          cases ran
          have hBitsEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          have hRuns := floatScalarProj_runs (env := ({} : HostEnv Unit)) (module := n) (st := b)
            (idx := i) (tail := tail) function adapted
            (by rw [closed]; rfl) (by rw [closed]; exact found) (memory rel)
            (by simpa [Word32.ofUInt32] using base rel hRead) hRead
          rw [hBitsEq] at hRuns
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
          subst st
          refine ⟨out, b, hRun, ?_, clear rel⟩
          simp [hOut, resultsLen]
      · simp [trap] at ran
  all_goals simp [trap] at ran

end FirTalos.Linking
