module

public import Fir.Compiler.LinkCoverage.LiteralRefusal
import all Fir.Compiler.LinkCoverage.FirstFailure
import all Fir.Compiler.LinkCoverage.LiteralRefusal
import all Fir.Wasm.Emit.ResidentRuntime

/-! # Source evidence for closure operations on a planning input -/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Compiler.Contract

@[expose] public section

def Arity (p : ImpureProgram) (a : Nat) : Prop :=
  ∃ d ∈ p.decls, d.params.size = a

def SourceOp (p : ImpureProgram) : RuntimeOp → Prop
  | .literal v _ => BinarySource.HasLiteral p v
  | .closureMatches _ a f => Arity p a ∧ f < a
  | .closureProj _ a f i _ => Arity p a ∧ f < a ∧ i < f
  | .partialApply _ a _ fields _ => Arity p a ∧ fields.size < a
  | _ => True

structure Sources (p : ImpureProgram) (m : Fir.Wasm.Module) : Prop where
  ops : ∀ op ∈ m.runtimeOperations, SourceOp p op
  dispatch : m.closureDispatch.size ≤ p.decls.size
  descriptors : m.closureDescriptors.size ≤ BinarySource.candidateCount p
  captures : ∀ d ∈ m.closureDescriptors, ∃ t ∈ p.decls, d.size < t.params.size

end

variable {p : ImpureProgram} {m : Fir.Wasm.Module} {k : TargetSizeLimit} {n : Nat}

section Runtime
open ResidentRuntime
variable {e : ResidentRuntime.LinkError}

private theorem internalSafe (bs : Array RuntimeBinding) (m : Fir.Wasm.Module)
    (hk : runtimeCheck e k n) : Avoids e (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  repeat' first
    | apply safeIf
    | apply pureSafe
    | apply throwSafe; intro eq; cases eq; simp [runtimeCheck] at hk
    | apply safeThrowBind; intro eq; cases eq; simp [runtimeCheck] at hk
    | apply safeArray; intro a b
    | refine safeBind ?_ (fun _ => ?_)
    | dsimp only
    | split

private theorem projectionError {index : Nat} {kind : AbiKind}
    {globals : ClosureApplicationGlobals} {recycle : Bool}
    (h : closureProjectionFunction globals true index kind recycle = .error e)
    (hk : runtimeCheck e k n) :
    k = .projectionOffset ∧ k.maximum < n ∧ n = 32 + 8 * index := by
  unfold closureProjectionFunction at h
  dsimp only [↓reduceIte] at h
  split at h
  · rcases bindError h with h | ⟨_,_,h⟩
    · unfold checkedProjectionOffset at h
      split at h <;> cases h
      simp [runtimeCheck] at hk
      obtain ⟨rfl,rfl⟩ := hk
      refine ⟨rfl,?_,rfl⟩
      change UInt32.size - 1 < headerBytes + captureSlotBytes * index
      have : UInt32.size > 0 := by decide
      omega
    cases h
  cases h
  simp [runtimeCheck] at hk

private theorem projectionExceeds (src : Sources p m)
    (h : internalizeClosureProjections m false = .error e) (hk : runtimeCheck e k n) :
    Exceeds p k n := by
  unfold internalizeClosureProjections at h
  simp only [validateInput, Bool.false_eq_true, ↓reduceIte] at h
  rcases bindError h with h | ⟨_,_,h⟩
  · cases h
  rcases bindError h with h | ⟨_,_,h⟩
  · obtain ⟨op,mem,err⟩ := mapErrorAt h
    have mem' := (Array.mem_filter.mp mem).1
    split at err
    case h_2 => cases err; simp [runtimeCheck] at hk
    split at err
    · rename_i i kind eq
      rcases bindError err with err | ⟨_,_,err⟩
      · obtain ⟨rfl,high,rfl⟩ := projectionError err hk
        have raw : op ∈ m.runtimeOperations := by
          split at mem' <;> exact mem'
        have orig := src.ops op raw
        cases op <;> simp only [closureProjectionCoordinate?] at eq <;> try contradiction
        split at eq <;> cases eq
        obtain ⟨⟨d,hd,arity⟩,lt,lt'⟩ := orig
        exact ⟨high,d,hd,_,by omega,rfl⟩
      cases err
    · cases err; simp [runtimeCheck] at hk
  · rcases bindError h with h | ⟨_,_,h⟩
    · exact (internalSafe _ _ hk h).elim
    cases h

private theorem wordError {x : Nat} {field : ResidentRuntime.Field}
    (h : checkedClosureWord field x = .error e) :
    UInt32.size - 1 < x ∧ e = .closureMetadataOverflow field x := by
  unfold checkedClosureWord at h
  split at h <;> cases h
  have : UInt32.size > 0 := by decide
  exact ⟨by omega, rfl⟩

private theorem projectedBound (d : Array AbiKind) : projectedCaptureCount d ≤ d.size := by
  unfold projectedCaptureCount
  rw [← Array.foldl_toList]
  have aux (l : List AbiKind) (a : Nat) :
      l.foldl (fun c k => if k == .erased then c else c + 1) a ≤ a + l.length := by
    induction l generalizing a with
    | nil => simp
    | cons hd tl ih =>
      rw [List.foldl_cons, List.length_cons]
      split
      · exact Nat.le_trans (ih a) (by omega)
      · exact Nat.le_trans (ih (a+1)) (by omega)
  simpa using aux d.toList 0

private theorem descriptorError (src : Sources p m)
    {idx : Nat} {globals : ClosureApplicationGlobals} {recycle : Bool}
    (h : closureDescriptorApplicationBody m.closureDescriptors globals idx recycle = .error e)
    (hk : runtimeCheck e k n) : Exceeds p k n := by
  unfold closureDescriptorApplicationBody at h
  split at h
  case isFalse => cases h
  rename_i lt
  rcases bindError h with h | ⟨_,_,h⟩
  · obtain ⟨high,rfl⟩ := wordError h
    simp [runtimeCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    exact ⟨high,Nat.lt_of_lt_of_le lt src.descriptors⟩
  have cap := src.captures _ (Array.getElem_mem lt)
  obtain ⟨d,hd,arity⟩ := cap
  rcases bindError h with h | ⟨_,ok,h⟩
  · obtain ⟨high,rfl⟩ := wordError h
    simp [runtimeCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    exact ⟨high,d,hd,arity⟩
  rcases bindError h with h | ⟨_,_,h⟩
  · unfold beginClosureApplication at h
    rcases bindError h with h | ⟨_,_,h⟩
    · obtain ⟨high,rfl⟩ := wordError h
      unfold checkedClosureWord at ok
      split at ok
      · have := projectedBound m.closureDescriptors[idx]
        omega
      cases ok
    cases h
  rcases bindError h with h | ⟨_,_,h⟩
  · exact descriptorError src h hk
  cases h
termination_by m.closureDescriptors.size - idx

private theorem matchError {op : RuntimeOp} (src : Sources p m) (mem : op ∈ m.runtimeOperations)
    (h : closureMatchFunction m.closureDispatch true op = .error e)
    (hk : runtimeCheck e k n) : Exceeds p k n := by
  have orig := src.ops op mem
  unfold closureMatchFunction at h
  split at h
  case _ =>
    rename_i t a f eq
    cases op <;> simp only [closureMatchCoordinate?] at eq <;> try contradiction
    simp only [Option.map_eq_some_iff] at eq
    obtain ⟨i,hi,eq⟩ := eq
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    obtain ⟨⟨d,hd,arity⟩,lt⟩ := orig
    split at h
    case h_2 => cases h; simp [runtimeCheck] at hk
    rcases bindError h with h | ⟨_,_,h⟩
    · obtain ⟨high,rfl⟩ := wordError h
      simp [runtimeCheck] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact ⟨high,Nat.lt_of_lt_of_le (Array.findIdx?_eq_some_iff_getElem.mp hi).1 src.dispatch⟩
    rcases bindError h with h | ⟨_,_,h⟩
    · obtain ⟨high,rfl⟩ := wordError h
      simp [runtimeCheck] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact ⟨high,d,hd,arity.symm⟩
    rcases bindError h with h | ⟨_,_,h⟩
    · obtain ⟨high,rfl⟩ := wordError h
      simp [runtimeCheck] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact ⟨high,d,hd,by omega⟩
    cases h
  split at h <;> cases h <;> simp [runtimeCheck] at hk



private theorem matchesExceeds (src : Sources p m)
    (h : internalizeClosureMatches m false = .error e) (hk : runtimeCheck e k n) :
    Exceeds p k n := by
  unfold internalizeClosureMatches at h
  simp only [validateInput, Bool.false_eq_true, ↓reduceIte] at h
  rcases bindError h with h | ⟨_,_,h⟩
  · cases h
  split at h
  · cases h
  rcases bindError h with h | ⟨_,_,h⟩
  · unfold existingClosureApplicationGlobals at h
    split at h
    · cases h; simp [runtimeCheck] at hk
    dsimp only at h
    split at h <;> cases h
    simp [runtimeCheck] at hk
  split at h
  · cases h; simp [runtimeCheck] at hk
  rcases bindError h with h | ⟨_,_,h⟩
  · unfold takeClosureApplicationFunction at h
    rcases bindError h with h | ⟨_,_,h⟩
    · exact descriptorError src h hk
    cases h
  rcases bindError h with h | ⟨_,_,h⟩
  · obtain ⟨op,mem,err⟩ := mapErrorAt h
    split at err
    · rcases bindError err with err | ⟨_,_,err⟩
      · exact matchError src (Array.mem_filter.mp mem).1 err hk
      cases err
    split at err <;> cases err <;> simp [runtimeCheck] at hk
  rcases bindError h with h | ⟨_,_,h⟩
  · exact (internalSafe _ _ hk h).elim
  cases h

public theorem runtimeExceeds (src : Sources p m) {step : ResidentLinker.Step}
    (which : step = .closureProjections ∨ step = .closureMatches)
    (h : NativeRejection step m k n) : Exceeds p k n := by
  rcases which with rfl | rfl
  · obtain ⟨_,err,hk⟩ := h
    exact projectionExceeds src err hk
  · obtain ⟨_,err,hk⟩ := h
    exact matchesExceeds src err hk

end Runtime

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
