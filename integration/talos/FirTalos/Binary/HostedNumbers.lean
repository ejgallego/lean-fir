module

public import FirTalos.Binary.HostedView
public import FirTalos.Binary.LinkerScalarProj
public import FirTalos.Binary.LinkerUnbox

/-!
# Number reads as operations of the linked module

The emitted unboxing helpers check more than the host function does: the word
of a small number must be a tagged value in range, and any other word must be a
heap address. The step of the source gives both, because a small number is
never in a heap box (`BoxedLarge`).
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps Fir.Compiler.Primitives FirTalos.ResidentUnbox

variable {start g : Nat} {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k i : Nat} {imp : ImportDecl} {gf : Wasm.Function}

open Fir.Wasm.Emit.ResidentRuntime (scalarProjectionFunction)

theorem operation_scalarProj_linked {width off : Nat} {ty : ScalarType} {sm : Fir.Wasm.Module} {f' : Fir.Wasm.Function}
    (reading : Reading R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (function : scalarProjectionFunction width off (scalarKind ty).abiKind = .ok f') (adapted : FirTalos.function sm f' = .ok gf)
    (found : n.funcs[i]? = some gf) (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.scalarProj width off (scalarKind ty).abiKind)
      (scalarProjFn width off (scalarKind ty).abiKind))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_read pure_scalarProj reading imported host fun memory clear =>
    operation_scalarProj memory clear (fun _ _ no => no) closed emitted function adapted found imported one (withHost_at host)

/-- A word that the source unboxes has the form that the emitted helper checks. -/
theorem unbox_valid {h : Spec.Heap .bits32} {am : AddrMap} {w : Word32}
    {v : Spec.Value .bits32} {t : ScalarType} {x : Spec.ScalarValue .bits32}
    (val : SpecValueRel am (.word32 w) v) (ok : Spec.unbox h v t = .ok x) (large : BoxedLarge h)
    (above : ∀ {l c}, h[l]? = some c → c.live = true → am l = some w → heapBase ≤ w.value) :
    UnboxValid (scalarKind t) w (boxInput x) := by
  cases val with
  | tagged p bound =>
    by_cases tag : t.boxIsTagged .bits32 && decide (p < 256 ^ t.byteWidth .bits32)
    · simp only [Spec.unbox, Spec.ensure, tag, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
      subst x
      obtain ⟨small, lt⟩ := (Bool.and_eq_true _ _).mp tag
      have lt := of_decide_eq_true lt
      cases t <;> cases small
      all_goals exact ⟨rfl, p, by simp, lt⟩
    · simp [Spec.unbox, Spec.ensure, tag, bind, Except.bind] at ok
  | heap l a map heap =>
    cases live : Spec.live h l with
    | error err => simp [Spec.unbox, live, bind, Except.bind] at ok
    | ok c =>
      cases obj : c.object <;> simp only [Spec.unbox, live, bind, Except.bind, obj] at ok
      case boxed y =>
        by_cases same : y.type == t
        · simp only [Spec.ensure, same, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
          subst x
          obtain ⟨cell, alive⟩ := spec_live_iff.mp live
          have big := large l c y cell alive obj
          have above := above cell alive map
          have same : y.type = t := by cases h : y.type <;> cases t <;> first | rfl | (rw [h] at same; cases same)
          subst same
          refine ⟨boxInput_kind y, ?_⟩
          cases y <;> first | exact above | cases big
        · simp [Spec.ensure, same] at ok
      all_goals cases ok
  | _ => cases ok

theorem operation_unbox_linked {t : ScalarType} {sm : Fir.Wasm.Module}
    (reading : Reading R ends start g) (base : heapBase ≤ start) (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm (emittedFunction (scalarKind t)) = .ok gf) (found : n.funcs[i]? = some gf)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.unbox (scalarKind t).abiKind) (unboxFn (scalarKind t)))) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    obtain ⟨⟨tables, h, am, mem, fine⟩, raw⟩ := strict_return ran
    obtain ⟨u, same, mirrors⟩ := (reading.store rel).memory
    have rel' := mirrors.heapRel mem.1 mem.2.blocks
    obtain ⟨w, v, t', x, rfl, val, kind, ok, large⟩ := fine
    have : t' = t := by cases t <;> cases t' <;> first | rfl | cases kind
    subst this
    have pages : 0 < b.mem.pages := by
      have := rel'.cursorPos
      have := rel'.frontier.2
      have := same.size_eq
      rcases Nat.eq_zero_or_pos b.mem.pages with zero | pos
      · rw [zero] at this; omega
      · exact pos
    have above {l : Spec.Location} {c : Spec.HeapCell .bits32} (cell : h[l]? = some c) (live : c.live = true)
        (map : am l = some w) : heapBase ≤ w.value := by
      obtain ⟨hdr, read, _⟩ := mem.1.at_live cell live map
      have room := (MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr read).2.2.2.1
      have : headerBytes = 32 := rfl
      exact Nat.le_trans base (mirrors.own mem.2.blocks cell live map read (Nat.le_refl _) (by omega)).1
    have runs := unbox_runs (env := {}) (idx := i) (tail := tail) adapted (by rw [closed]; rfl)
      (by rw [closed]; exact found) same (fun _ => pages) (rel'.unbox val ok) (unbox_valid val ok large above)
    have back : vs = [physicalOfLane (boxInput x).lane] ∧ a' = clearFailure a := by
      simp only [unboxFn, unboxStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, mem.1.unbox val ok] at raw
      injection raw with e₁ e₂
      exact ⟨e₁.symm, e₂.symm⟩
    obtain ⟨rfl, rfl⟩ := back
    obtain ⟨N, runs⟩ := runs
    refine .inl ⟨N, fun fuel le => ?_⟩
    obtain ⟨out, b', ran', rfl, rfl⟩ := runs fuel le
    exact ⟨_, _, ran', by simp [one], reading.clear rel⟩
  · intro a a' b args tail msg rel ran ended
    rcases strict_trap ran with rfl | ⟨⟨tables, h, am, mem, fine⟩, raw⟩
    · exact absurd ended (reading.refusal _)
    · obtain ⟨_, first, _⟩ := pure_unbox mem.1 mem.1 fine
      cases first.symm.trans raw

end FirTalos.Linking
