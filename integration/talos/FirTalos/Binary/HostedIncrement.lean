module

public import FirTalos.Binary.HelperStays
public import FirTalos.Binary.HostedWrite
public import FirTalos.Binary.LinkerIncrement

/-!
# Tag writes and increments as operations of the linked module

Their helpers compare or keep whole header words. The hosted relation says
that the headers of live objects are canonical, and the linked memory has the
same header bytes.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps Fir.Compiler.Primitives FirTalos.Resident.Reuse

variable {start g : Nat} {tables : ClosureTables} {h h' : Spec.Heap .bits32} {am : AddrMap} {s t u : MemoryState}

/-- The word is a live object, or it is no heap address. -/
def LiveOrNone (h : Spec.Heap .bits32) (am : AddrMap) (w : Word32) : Prop :=
  w.classify ≠ .heap ∨ ∃ (l : Spec.Location) (c : Spec.HeapCell .bits32), h[l]? = some c ∧ c.live = true ∧ am l = some w

theorem Mirrors.exactWords (mirrors : Mirrors start s u) (free : Free s.released h s am) {w : Word32}
    (live : LiveOrNone h am w) (rel : HeapRel tables h s am) {hdr : Header} (read : u.readLiveHeader w = .ok hdr) :
    hdr.ExactWords u.memory w := by
  rcases live with no | ⟨l, c, cell, live, map⟩
  · exact absurd (MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr read).1 no
  · obtain ⟨old, readOld, _⟩ := rel.at_live cell live map
    cases read.symm.trans (mirrors.sameHeader free.blocks cell live map readOld)
    have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr readOld
    exact exactWords_of_bytes_eq (free.headers.header l c w hdr cell live map readOld).2.1 fun off lo hi =>
      readByte_of_get (mirrors.bytes off (mirrors.own free.blocks cell live map readOld lo (by omega)) (by omega)) (by omega)

variable {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k i : Nat} {imp : ImportDecl} {op : Fir.Wasm.RuntimeOp}
  {f : HostFn Host} {gf : Wasm.Function}

/-- Like `operation_write`, for a helper that needs exact header words at the address of the call. -/
theorem operation_write_exact (mutates : Mutates start op f) (writing : Writing R ends start g)
    (object : ∀ {tables h am} {a : Store Host} {args : List Value}, Fine tables h am a args op →
      ∃ w rest, args = objectArg w :: rest ∧ LiveOrNone h am w)
    (closed : n.imports = []) (emitted : Emitted n) (found : n.funcs[i]? = some gf)
    (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some (CallGuard.strict.wrap op f))
    (helper : ∀ {a : Store Host} {b : Store Unit} {w : Word32} {rest vs tail : List Value} {t : MemoryState},
      ResidentMemoryRel a.host.runtime.heap b.mem →
      (∀ hdr, a.host.runtime.heap.readLiveHeader w = .ok hdr → hdr.ExactWords a.host.runtime.heap.memory w) →
      f.invoke a (objectArg w :: rest) = .Return vs (replaceHeap a t) →
      TerminatesWith {} n i b ((objectArg w :: rest).reverse ++ tail) (fun b' out => out = vs.take imp.results.length ++ tail ∧
        ∃ mem, b' = { b with mem := mem } ∧ ResidentMemoryRel t mem ∧ FirTalos.ResidentIncrement.SameTail b.mem mem)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    obtain ⟨⟨tables, h, am, mem, fine⟩, raw⟩ := strict_return ran
    have store := writing.store rel
    obtain ⟨u, same, mirrors⟩ := store.memory
    obtain ⟨w, rest, rfl, live⟩ := object fine
    obtain ⟨_, s', u', first, again, inside, inside', shares, valid⟩ :=
      mutates mem.1 (mirrors.heapRel mem.1 mem.2.blocks) mem.2.blocks mirrors fine
    cases first.symm.trans raw
    obtain ⟨N, runs⟩ := helper (a := replaceHeap a u) (b := b) (t := u') (tail := tail) same
      (fun hdr read => mirrors.exactWords mem.2 live mem.1 read) again
    refine .inl ⟨N, fun fuel le => ?_⟩
    obtain ⟨out, b', ran', eq, mem', rfl, same', tail_⟩ := runs fuel le
    exact ⟨out, _, ran', eq,
      writing.replace rel (inside.quiet inside' mirrors mem.1 mem.2.blocks same same' tail_) (store.write same mirrors mem.1 mem.2.blocks inside inside' shares same' valid writing.base)⟩
  · intro a a' b args tail msg rel ran ended
    rcases strict_trap ran with rfl | ⟨⟨tables, h, am, mem, fine⟩, raw⟩
    · exact absurd ended (writing.refusal _)
    · obtain ⟨u, same, mirrors⟩ := (writing.store rel).memory
      obtain ⟨_, _, _, first, _⟩ := mutates mem.1 (mirrors.heapRel mem.1 mem.2.blocks) mem.2.blocks mirrors fine
      cases first.symm.trans raw

/-! ## The tag -/

theorem operation_setTag_linked {ordinal tag : Nat} {sm : Fir.Wasm.Module} {f' : Fir.Wasm.Function}
    (writing : Writing R ends start g) (closed : n.imports = []) (emitted : Emitted n) (fits : tag < UInt32.size)
    (function : Fir.Wasm.Emit.ResidentMutation.tagSetterFunction ordinal (.setTag tag) = .ok f')
    (adapted : FirTalos.function sm f' = .ok gf) (found : n.funcs[i]? = some gf) (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.setTag tag) (setTagFn tag))) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_write_exact (mutates_setTag fits) writing ?_ closed emitted found imported host ?_
  · rintro tables h am a _ ⟨w, v, h', rfl, val, step⟩
    obtain ⟨l, c, _, _, rfl, cell, live, _⟩ := spec_modifyCtor_decompose step
    cases val with | heap _ _ map _ => exact ⟨w, [], rfl, .inr ⟨l, c, cell, live, map⟩⟩
  · intro a b w rest vs tail t same exact_ ran
    cases rest with
    | cons x rest => simp [setTagFn, setTagStep, objectArg, trap] at ran
    | nil =>
      simp only [setTagFn, setTagStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value] at ran
      split at ran
      · next t' wrote =>
        have eq : t' = t ∧ vs = [] := by
          injection ran with e₁ e₂
          exact ⟨by simpa [replaceHeap, clearFailure] using congrArg (·.host.runtime.heap) e₂, e₁.symm⟩
        obtain ⟨rfl, rfl⟩ := eq
        have runs := setTag_runs (bits := UInt32.ofNat w.value) (tail := tail) (i := i) function adapted (by rw [closed]; rfl)
          (by rw [closed]; exact found) same (by rw [Word32.ofUInt32_ofNat_value]; exact exact_)
          (by rw [Word32.ofUInt32_ofNat_value]; exact wrote)
        simpa [objectArg] using runs
      · cases ran

/-! ## The increment -/

/-- An increment does nothing or writes one header. Which one depends on the old header. -/
theorem writes_increment {a : Word32} {amount : Nat} {check : Bool} (hdr : Header)
    (room : headerBytes ≤ hdr.allocationBytes.toNat) : ∃ write, ∀ {s t}, s.readLiveHeader a = .ok hdr →
      incrementReference s a amount check = .ok t →
      Writes a.value (a.value + hdr.allocationBytes.toNat) write ∧ ∃ r, write s.memory = .ok r ∧ t = { s with memory := r } := by
  have stay : Writes a.value (a.value + hdr.allocationBytes.toNat) (fun m => .ok m) := by
    intro P _ m m' r shares ran
    cases ran
    exact ⟨m', rfl, shares, .refl⟩
  have put (new : Header) : Writes a.value (a.value + hdr.allocationBytes.toNat) (new.write · a) :=
    writes_words (Nat.le_refl _) (by
      have : headerBytes = 32 := rfl
      simp only [Header.words, List.length_cons, List.length_nil]; omega)
  have written {s t : MemoryState} {new : Header} (ran : writeLiveHeader s a new = .ok t) :
      ∃ r, new.write s.memory a = .ok r ∧ t = { s with memory := r } := by
    simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at ran
    split at ran
    · cases ran
    next r wrote => cases ran; exact ⟨r, lifted wrote, rfl⟩
  by_cases one : hdr.isPromotedTag
  · refine ⟨fun m => .ok m, fun {s t} read ran => ⟨stay, s.memory, rfl, ?_⟩⟩
    simp only [incrementReference, (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read).1, read, liftMemory, one,
      bind, Except.bind, pure, Except.pure, ↓reduceIte] at ran
    split at ran <;> cases ran
    rfl
  by_cases two : hdr.persistent || hdr.isFrozen
  · refine ⟨fun m => .ok m, fun {s t} read ran => ⟨stay, s.memory, rfl, ?_⟩⟩
    simp only [incrementReference, (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read).1, read, liftMemory, one, two,
      bind, Except.bind, pure, Except.pure, ↓reduceIte] at ran
    cases ran
    rfl
  by_cases three : hdr.refCount.toNat + amount ≤ stickyRefCountThreshold
  · refine ⟨({ hdr with refCount := UInt32.ofNat (hdr.refCount.toNat + amount) }.write · a), fun {s t} read ran => ⟨put _, ?_⟩⟩
    simp only [incrementReference, (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read).1, read, liftMemory, one, two,
      three, bind, Except.bind, ↓reduceIte] at ran
    exact written ran
  · refine ⟨({ hdr with refCount := frozenRefCount }.write · a), fun {s t} read ran => ⟨put _, ?_⟩⟩
    simp only [incrementReference, (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read).1, read, liftMemory, one, two,
      three, bind, Except.bind, ↓reduceIte] at ran
    exact written ran

/-- An increment of something that is no heap address changes nothing. -/
theorem increment_same {w : Word32} {amount : Nat} {check : Bool} (no : w.classify ≠ .heap)
    (ran : incrementReference s w amount check = .ok t) : t = s := by
  unfold incrementReference at ran
  split at ran
  · split at ran <;> cases ran; rfl
  · next c => exact absurd c no
  · split at ran <;> cases ran; rfl
  · cases ran

theorem retains_live {v : Spec.Value .bits32} {w : Word32} {amount : Nat} {check : Bool} (obj : SpecObjectRel am w v)
    (step : Spec.retains h v amount check = .ok h') : LiveOrNone h am w := by
  cases obj with
  | tagged p b => left; simp
  | erased => left; decide
  | heap l a map class_ =>
    right
    simp only [Spec.retains, bind, Except.bind] at step
    cases found : Spec.live h l with
    | error e => simp only [found] at step; split at step <;> cases step
    | ok c => obtain ⟨cell, live⟩ := spec_live_iff.mp found; exact ⟨l, c, cell, live, map⟩

theorem mutates_increment {amount : Nat} {check : Bool} : Mutates start (.inc amount check) (incrementFn amount check) := by
  rintro tables h am a u _ rel rel' free mirrors ⟨w, v, h', rfl, val, step⟩
  obtain ⟨s', ran, _⟩ := rel.inc_value_with CountStable.trivial True.intro val step
  obtain ⟨u', ran', _⟩ := rel'.inc_value_with CountStable.trivial True.intro val step
  refine ⟨[], s', u', ?_, ?_, ?_⟩
  · simp [incrementFn, incrementStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran, replaceHeap]
  · simp [incrementFn, incrementStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, ran', replaceHeap]
  rcases retains_live val step with no | ⟨l, c, cell, live, map⟩
  · cases increment_same no ran
    cases increment_same no ran'
    exact ⟨⟨rfl, rfl, rfl, .inl rfl⟩, ⟨rfl, rfl, rfl, .inl rfl⟩, fun x own => mirrors.bytes x own.1 own.2, mirrors.frontier⟩
  · obtain ⟨hdr, read, _⟩ := rel.at_live cell live map
    have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr read
    obtain ⟨write, spec⟩ := writes_increment (a := w) (amount := amount) (check := check) hdr facts.2.2.2.1
    obtain ⟨inside, r, wrote, rfl⟩ := spec read ran
    obtain ⟨_, r', wrote', rfl⟩ := spec (mirrors.sameHeader free cell live map read) ran'
    obtain ⟨_, again, one, two, shares, valid⟩ := mirrors.write rel free cell live map read inside wrote
    cases wrote'.symm.trans again
    exact ⟨one, two, shares, valid⟩

theorem operation_increment_copy {ordinal amount : Nat} {check : Bool} {sm : Fir.Wasm.Module} {f' e : Fir.Wasm.Function}
    (writing : Writing R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (function : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f')
    (same : FirTalos.Binary.HelperStays.Same f' e) (adapted : FirTalos.function sm e = .ok gf) (found : n.funcs[i]? = some gf) (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.inc amount check) (incrementFn amount check))) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_write_exact mutates_increment writing ?_ closed emitted found imported host ?_
  · rintro tables h am a _ ⟨w, v, h', rfl, val, step⟩
    exact ⟨w, [], rfl, retains_live val step⟩
  · intro a b w rest vs tail t rel exact_ ran
    cases rest with
    | cons x rest => simp [incrementFn, incrementStep, objectArg, trap] at ran
    | nil =>
      simp only [incrementFn, incrementStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value] at ran
      split at ran
      · next t' wrote =>
        have eq : t' = t ∧ vs = [] := by
          injection ran with e₁ e₂
          exact ⟨by simpa [replaceHeap, clearFailure] using congrArg (·.host.runtime.heap) e₂, e₁.symm⟩
        obtain ⟨rfl, rfl⟩ := eq
        have runs := ResidentIncrement.increment_copy_runs (env := {}) (tail := tail) (idx := i) function same.params same.results same.locals same.body adapted (by rw [closed]; rfl)
          (by rw [closed]; exact found) rel exact_ wrote
        simpa [objectArg] using runs
      · cases ran

theorem operation_increment_linked {ordinal amount : Nat} {check : Bool} {sm : Fir.Wasm.Module} {f' : Fir.Wasm.Function}
    (writing : Writing R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (function : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f')
    (adapted : FirTalos.function sm f' = .ok gf) (found : n.funcs[i]? = some gf) (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.inc amount check) (incrementFn amount check))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_increment_copy writing closed emitted function (.refl _) adapted found imported host

end FirTalos.Linking
