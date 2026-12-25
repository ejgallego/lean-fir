import FirTalos.Binary.LinkerCall
import FirTalos.ResidentIncrement

/-!
# The increment as an operation of the linking theorem

The helper that the linker emits for an increment does what the hosted model
does, in the form that the linking theorem asks for. The relation `R` between the two stores
is a parameter: `Increments` says what the increment needs of it.
-/

set_option autoImplicit false
namespace FirTalos.Linking
open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ExecSteps

/-- What the increment needs of the relation between the hosted store and the linked store. -/
structure Increments (R : Store Host → Store Unit → Prop) (ends : Store Host → Prop) (amount : Nat) (check : Bool) : Prop where
  memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem
  canonical : ∀ {a b}, R a b → ∀ o hdr, a.host.runtime.heap.readLiveHeader o = .ok hdr →
    hdr.ExactWords a.host.runtime.heap.memory o
  keep : ∀ {a b o t mem}, R a b → incrementReference a.host.runtime.heap o amount check = .ok t →
    ResidentMemoryRel t mem → R (replaceHeap a t) { b with mem := mem }
  /-- An increment allocates nothing, so its failure is not a lack of memory. -/
  fault : ∀ {a b args a' msg}, R a b → incrementStep amount check a args = .Trap a' msg → ¬ ends a'

theorem operation_increment {V : Type} {m n : Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k i ordinal amount : Nat}
    {check : Bool} {imp : ImportDecl} {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Function}
    (needs : Increments R ends amount check)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f)
    (adapted : FirTalos.function sm f = .ok g) (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some (incrementFn amount check)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_ fun rel trap ended => absurd ended (needs.fault rel trap)
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change incrementStep amount check a args = _ at ran
  unfold incrementStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
    split at ran
    · next t done =>
      cases ran
      have h := ResidentIncrement.increment_runs (env := {}) (tail := tail) (a := Word32.ofUInt32 bits) function adapted
        (by rw [closed]; rfl) (by rw [closed]; exact found) (needs.memory rel) (needs.canonical rel _) done
      obtain ⟨N, h⟩ := h
      refine ⟨N, fun fuel le => ?_⟩
      obtain ⟨out, st, ran, same, mem, rfl, rel', _⟩ := h fuel le
      refine ⟨out, _, ?_, by rw [same, List.take_nil, List.nil_append], needs.keep (a := a) rel done rel'⟩
      rw [show UInt32.ofNat (Word32.ofUInt32 bits).value = bits by simp [Word32.ofUInt32]] at ran
      exact ran
    · cases ran
  all_goals cases ran

end FirTalos.Linking
