namespace Fir.LcnfCWasm.ExpandResetReuse

private structure ObjPair where
  kept : String
  changed : String

@[noinline]
private def mkObjPair (kept changed : String) : ObjPair :=
  { kept, changed }

@[noinline]
private def bumpString (s : String) : String :=
  s ++ "!"

/-- Match-and-rebuild pair that leaves field 0 unchanged (`ExpandResetReuse`
omits self-`oset` on slot 0 in the exclusive reuse branch) and mutates field 1. -/
@[noinline]
private def updateObjPair (p : ObjPair) : ObjPair :=
  match p with
  | ⟨a, b⟩ => ⟨a, bumpString b⟩

private structure MixedReuseRecord where
  keptObj : String
  mutatedObj : String
  keptUSize : USize
  mutatedUSize : USize
  keptScalar : UInt32
  mutatedScalar : UInt32

@[noinline]
private def mkMixedReuse
    (keptObj mutatedObj : String)
    (keptUSize mutatedUSize : USize)
    (keptScalar mutatedScalar : UInt32) : MixedReuseRecord :=
  { keptObj, mutatedObj, keptUSize, mutatedUSize, keptScalar, mutatedScalar }

/-- Match-and-rebuild record covering all three storage classes simultaneously:
- object field 0 (`keptObj`) unchanged → self-`oset` omitted in exclusive reuse
- object field 1 (`mutatedObj`) mutated → `oset` emitted
- `USize` field 2 (`keptUSize`) unchanged → `uset` omitted in exclusive reuse
- `USize` field 3 (`mutatedUSize`) mutated → `uset` emitted
- `UInt32` scalar field (`keptScalar`) unchanged → `sset` omitted in exclusive reuse
- `UInt32` scalar field (`mutatedScalar`) mutated → `sset` emitted -/
@[noinline]
private def updateMixedReuse
    (r : MixedReuseRecord)
    (suffix : String)
    (deltaUSize : USize)
    (deltaScalar : UInt32) : MixedReuseRecord :=
  match r with
  | ⟨a, b, u1, u2, s1, s2⟩ =>
    ⟨a, b ++ suffix, u1, u2 + deltaUSize, s1, s2 + deltaScalar⟩

private def mix64 (acc x : UInt64) : UInt64 :=
  (acc ^^^ x) * 1099511628211

private def hashString (acc : UInt64) (s : String) : UInt64 :=
  let bytes := s.toUTF8
  let init := mix64 acc bytes.size.toUInt64
  bytes.foldl (fun h b => mix64 h b.toUInt64) init

private def hashObjPair (acc : UInt64) (p : ObjPair) : UInt64 :=
  hashString (hashString acc p.kept) p.changed

private def hashMixedRecord (acc : UInt64) (r : MixedReuseRecord) : UInt64 :=
  let h0 := hashString acc r.keptObj
  let h1 := hashString h0 r.mutatedObj
  let h2 := mix64 h1 r.keptUSize.toUInt64
  let h3 := mix64 h2 r.mutatedUSize.toUInt64
  let h4 := mix64 h3 r.keptScalar.toUInt64
  mix64 h4 r.mutatedScalar.toUInt64

@[noinline]
private def combineObjPairs (updated original : ObjPair) : UInt64 :=
  hashObjPair (hashObjPair 14695981039346656037 updated) original

@[noinline]
private def combineMixedRecords (updated original : MixedReuseRecord) : UInt64 :=
  hashMixedRecord (hashMixedRecord 14695981039346656037 updated) original

@[export fir_lcnf_c_expand_reset_reuse_usize_bits]
def usizeBits (_ : UInt32) : UInt32 :=
  System.Platform.numBits.toUInt32

@[export fir_lcnf_c_expand_reset_reuse_obj_exclusive]
def objExclusive (seed : UInt32) : UInt64 :=
  let a := s!"kept:{seed}"
  let b := s!"mut:{seed + 1}"
  let updated := updateObjPair (mkObjPair a b)
  hashObjPair 14695981039346656037 updated

@[export fir_lcnf_c_expand_reset_reuse_obj_shared]
def objShared (seed : UInt32) : UInt64 :=
  let a := s!"kept:{seed}"
  let b := s!"mut:{seed + 1}"
  let original := mkObjPair a b
  let updated := updateObjPair original
  combineObjPairs updated original

@[export fir_lcnf_c_expand_reset_reuse_mixed_exclusive]
def mixedExclusive
    (keptU mutU dU keptS mutS dS : UInt32) : UInt64 :=
  let a := s!"objA:{keptU}"
  let b := s!"objB:{mutU}"
  let r := mkMixedReuse a b keptU.toUSize mutU.toUSize keptS mutS
  let updated := updateMixedReuse r ":upd" dU.toUSize dS
  hashMixedRecord 14695981039346656037 updated

@[export fir_lcnf_c_expand_reset_reuse_mixed_shared]
def mixedShared
    (keptU mutU dU keptS mutS dS : UInt32) : UInt64 :=
  let a := s!"objA:{keptU}"
  let b := s!"objB:{mutU}"
  let original := mkMixedReuse a b keptU.toUSize mutU.toUSize keptS mutS
  let updated := updateMixedReuse original ":upd" dU.toUSize dS
  combineMixedRecords updated original

end Fir.LcnfCWasm.ExpandResetReuse
