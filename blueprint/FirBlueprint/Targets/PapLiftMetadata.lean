import Fir.Wasm.Concrete.ClosureRuntime

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.Wasm
open Fir.Wasm.Concrete

/-- Extending a `ClosureDispatchTable` by appending entries preserves every
existing `ClosureDispatchTable.lookup?` resolution. -/
theorem closureDispatchLookup_ext_of_prefix
    {d d' : ClosureDispatchTable}
    (hPref : d.toList <+: d'.toList) :
    ∀ k fn, ClosureDispatchTable.lookup? d k = some fn →
      ClosureDispatchTable.lookup? d' k = some fn := by
  intro k fn hLook
  obtain ⟨rest, hApp⟩ := hPref
  unfold ClosureDispatchTable.lookup? at hLook ⊢
  rw [← Array.getElem?_toList] at hLook ⊢
  have hLt : k.toNat < d.toList.length :=
    match Nat.lt_or_ge k.toNat d.toList.length with
    | .inl h => h
    | .inr h => by
        rw [List.getElem?_eq_none h] at hLook
        cases hLook
  rw [← hApp, List.getElem?_append_left hLt]
  exact hLook

/-- `readClosureMetadata` is monotone under any `ClosureDispatchTable` extension
that preserves existing lookups. -/
theorem readClosureMetadata_of_dispatchLookup_ext
    (heap : MemoryState) (d d' : ClosureDispatchTable)
    (desc : ClosureDescriptorTable) (addr : Word32)
    (metadata : ClosureMetadata)
    (hExt : ∀ k fn, ClosureDispatchTable.lookup? d k = some fn →
      ClosureDispatchTable.lookup? d' k = some fn)
    (hRead : readClosureMetadata heap d desc addr = .ok metadata) :
    readClosureMetadata heap d' desc addr = .ok metadata := by
  unfold readClosureMetadata at hRead ⊢
  cases hHdr : readClosureHeader heap addr with
  | error e =>
      simp [hHdr, bind, Except.bind] at hRead
  | ok header =>
      simp only [hHdr, bind, Except.bind] at hRead ⊢
      cases hLook : d.lookup? header.aux0 with
      | none =>
          simp [hLook] at hRead
      | some function =>
          have hLook' := hExt header.aux0 function hLook
          simpa [hLook, hLook'] using hRead

/-- `readClosureMetadata` is preserved when extending the dispatch table by a
suffix (`d.toList <+: d'.toList`). -/
theorem readClosureMetadata_of_dispatchPrefix
    (heap : MemoryState) (d d' : ClosureDispatchTable)
    (desc : ClosureDescriptorTable) (addr : Word32)
    (metadata : ClosureMetadata)
    (hPref : d.toList <+: d'.toList)
    (hRead : readClosureMetadata heap d desc addr = .ok metadata) :
    readClosureMetadata heap d' desc addr = .ok metadata :=
  readClosureMetadata_of_dispatchLookup_ext heap d d' desc addr metadata
    (closureDispatchLookup_ext_of_prefix hPref) hRead

/-- `projectClosureCapture` is monotone under any `ClosureDispatchTable`
extension that preserves existing lookups. -/
theorem projectClosureCapture_of_dispatchLookup_ext
    (heap : MemoryState) (d d' : ClosureDispatchTable)
    (desc : ClosureDescriptorTable) (addr : Word32)
    (function : Lean.Name) (arity fixed index : Nat) (kind : AbiKind)
    (lane : LaneValue)
    (hExt : ∀ k fn, ClosureDispatchTable.lookup? d k = some fn →
      ClosureDispatchTable.lookup? d' k = some fn)
    (hProj : projectClosureCapture heap d desc addr function arity fixed index kind = .ok lane) :
    projectClosureCapture heap d' desc addr function arity fixed index kind = .ok lane := by
  unfold projectClosureCapture at hProj ⊢
  cases hRead : readClosureMetadata heap d desc addr with
  | error e =>
      simp [hRead, bind, Except.bind] at hProj
  | ok metadata =>
      have hRead' :=
        readClosureMetadata_of_dispatchLookup_ext heap d d' desc addr metadata hExt hRead
      simp only [hRead, bind, Except.bind] at hProj
      simpa [hRead', bind, Except.bind] using hProj


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
