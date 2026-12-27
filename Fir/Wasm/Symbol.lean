import Fir.LeanIR.Phase

/-!
# Source symbols at the Wasm boundary

The pretty printer for Lean names is not injective on arbitrary names.
Keep a familiar spelling when it round-trips. Otherwise encode the actual
components with distinct string, number and end tags. A source name that
already uses the escape prefix is itself escaped.
-/

namespace Fir.Wasm.Symbol

open Lean

private def bits (n : Nat) (rest : List Char) : List Char :=
  if h : n = 0 then 'z' :: rest
  else (if n % 2 = 0 then 'e' else 'o') :: bits (n / 2) rest
termination_by n

private theorem bits_inj {n m : Nat} {xs ys : List Char}
    (h : bits n xs = bits m ys) : n = m ∧ xs = ys := by
  unfold bits at h
  by_cases hn : n = 0
  · by_cases hm : m = 0
    · simp_all
    · rw [dite_eq_left hn, dite_eq_right hm] at h
      split at h <;> simp at h
  · by_cases hm : m = 0
    · rw [dite_eq_right hn, dite_eq_left hm] at h
      split at h <;> simp at h
    rw [dite_eq_right hn, dite_eq_right hm, List.cons.injEq] at h
    obtain ⟨hd,ht⟩ := bits_inj h.2
    refine ⟨?_,ht⟩
    have := h.1
    split at this <;> split at this <;> first | contradiction | omega
termination_by n

private def chars : List Char → List Char → List Char
  | [], rest => 'z' :: rest
  | c :: cs, rest => 'c' :: bits c.toNat (chars cs rest)

private theorem chars_inj {a b xs ys : List Char}
    (h : chars a xs = chars b ys) : a = b ∧ xs = ys := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [chars]
  | cons c cs ih =>
    cases b with
    | nil => simp [chars] at h
    | cons d ds =>
      simp only [chars, List.cons.injEq, true_and] at h
      obtain ⟨eq,tail⟩ := bits_inj h
      obtain ⟨rfl,rfl⟩ := ih tail
      have hd : c = d := Char.ext (UInt32.toNat_inj.mp eq)
      exact ⟨by rw [hd],rfl⟩

private def encode : Name → List Char
  | .anonymous => ['a']
  | .str p s => 's' :: chars s.toList (encode p)
  | .num p i => 'n' :: bits i (encode p)

private theorem encode_inj {a b : Name} (h : encode a = encode b) : a = b := by
  induction a generalizing b with
  | anonymous => cases b <;> simp_all [encode]
  | str p s ih =>
    cases b <;> simp [encode] at h
    obtain ⟨str,tail⟩ := chars_inj h
    simp [ih tail, String.toList_injective str]
  | num p i ih =>
    cases b <;> simp [encode] at h
    obtain ⟨rfl,tail⟩ := bits_inj h
    simp [ih tail]

/-- An escaped representation with no dependency on the pretty printer. -/
def escaped (n : Name) : String := "#fir$." ++ String.ofList (encode n)

theorem escaped_inj {a b : Name} (h : escaped a = escaped b) : a = b := by
  simp [escaped] at h
  exact encode_inj (String.ofList_injective h)

/-- A total reader for ordinary dot-separated components. The parser for
Lean identifier syntax assumes that a component starting with a digit is
a valid numeral. Arbitrary source names need not satisfy that assumption. -/
private def readOrdinary (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun parent part =>
    match part.toNat? with
    | some n => .num parent n
    | none => .str parent part

def ordinary (n : Name) : Bool :=
  readOrdinary n.toString == n && !n.toString.startsWith "#fir$"

/-- Text for an external item. The operation key retains its source name. -/
def spelling (n : Name) : String := if ordinary n then n.toString else escaped n

theorem spelling_inj {a b : Name} (h : spelling a = spelling b) : a = b := by
  unfold spelling at h
  split at h <;> split at h
  · rename_i ha hb
    simp [ordinary] at ha hb
    exact ha.1.symm.trans ((congrArg readOrdinary h).trans hb.1)
  · rename_i ha _
    simp [ordinary, h, escaped] at ha
  · rename_i _ hb
    simp [ordinary, ← h, escaped] at hb
  · exact escaped_inj h

/-- A user definition in the resident binary must also avoid the names of
the allocator, runtime helpers, internal `_fir_` linker probes/temporaries,
and exported linear memory. -/
def binaryPlain (n : Name) : Bool :=
  ordinary n && n.toString != "memory" &&
    !n.toString.startsWith "fir_" && !n.toString.startsWith "_fir_"

private def escapedName (n : Name) : Name :=
  .str (Name.mkSimple "#fir$") (String.ofList (encode n))

def binaryName (n : Name) : Name :=
  if binaryPlain n then n else escapedName n

private theorem escaped_print (n : Name) : (escapedName n).toString = escaped n := by
  unfold Name.toString Name.toStringWithToken
  have hash : "#".isPrefixOf "#fir$" = true := by
    change ("#" ++ "fir$").startsWith "#" = true
    simp
  change Name.toStringWithSep "."
    (true && !(escapedName n).isInaccessibleUserName && !(escapedName n).hasMacroScopes &&
      !(if escapedName n == `_ then true else ("#".isPrefixOf "#fir$" || "?".isPrefixOf "#fir$")))
    (escapedName n) (fun _ => false) = _
  simp only [hash, Bool.true_or, ite_self, Bool.not_true, Bool.and_false]
  rfl

theorem binaryName_inj {a b : Name}
    (h : (binaryName a).toString = (binaryName b).toString) : a = b := by
  unfold binaryName at h
  split at h <;> split at h <;> try simp only [escaped_print] at h
  · rename_i ha hb
    simp [binaryPlain, ordinary] at ha hb
    exact ha.1.1.1.1.symm.trans ((congrArg readOrdinary h).trans hb.1.1.1.1)
  · rename_i ha _
    simp [binaryPlain, ordinary, h, escaped] at ha
  · rename_i _ hb
    simp [binaryPlain, ordinary, ← h, escaped] at hb
  · exact escaped_inj h

theorem binaryName_separate (n : Name) :
    (binaryName n).toString ≠ "memory" ∧
    (binaryName n).toString.startsWith "fir_" = false := by
  unfold binaryName
  split
  · rename_i h
    simp [binaryPlain] at h
    exact ⟨h.1.1.2, by simpa using h.1.2⟩
  · rw [escaped_print]
    simp [escaped, String.startsWith_string_eq_false_iff, ← String.toList_inj]

theorem binaryName_not_underscore_fir (n : Name) :
    (binaryName n).toString.startsWith "_fir_" = false := by
  unfold binaryName
  split
  · rename_i h
    simp [binaryPlain] at h
    simpa using h.2
  · rw [escaped_print]
    simp [escaped, String.startsWith_string_eq_false_iff]

/-- A function parameter or local variable in the resident binary must avoid
the internal `_fir_` and `inline` call-site temporary local namespaces. -/
def binaryLocalPlain (n : Name) : Bool :=
  ordinary n && !n.toString.startsWith "_fir_" && !n.toString.startsWith "inline"

def binaryLocalName (id : FVarId) : FVarId :=
  ⟨if binaryLocalPlain id.name then id.name else escapedName id.name⟩

theorem binaryLocalName_eq_self {id : FVarId} (h : binaryLocalPlain id.name = true) :
    binaryLocalName id = id := by
  cases id
  simp [binaryLocalName, h]

theorem binaryLocalName_inj {a b : FVarId}
    (h : binaryLocalName a = binaryLocalName b) : a = b := by
  cases a with
  | mk na =>
    cases b with
    | mk nb =>
      have hs : (if binaryLocalPlain na then na else escapedName na).toString =
          (if binaryLocalPlain nb then nb else escapedName nb).toString := by
        have hn : (if binaryLocalPlain na then na else escapedName na) =
            (if binaryLocalPlain nb then nb else escapedName nb) := by
          simpa [binaryLocalName] using congrArg FVarId.name h
        exact congrArg Name.toString hn
      have hEq : na = nb := by
        split at hs <;> split at hs <;> try simp only [escaped_print] at hs
        · rename_i ha hb
          simp [binaryLocalPlain, ordinary] at ha hb
          exact ha.1.1.1.symm.trans ((congrArg readOrdinary hs).trans hb.1.1.1)
        · rename_i ha _
          simp [binaryLocalPlain, ordinary, hs, escaped] at ha
        · rename_i _ hb
          simp [binaryLocalPlain, ordinary, ← hs, escaped] at hb
        · exact escaped_inj hs
      rw [hEq]

theorem binaryLocalName_separate (id : FVarId) :
    (binaryLocalName id).name.toString.startsWith "_fir_" = false ∧
    (binaryLocalName id).name.toString.startsWith "inline" = false := by
  unfold binaryLocalName
  dsimp only
  split
  · rename_i h
    simp [binaryLocalPlain] at h
    exact ⟨by simpa using h.1.2, by simpa using h.2⟩
  · rw [escaped_print]
    exact ⟨by simp [escaped, String.startsWith_string_eq_false_iff],
           by simp [escaped, String.startsWith_string_eq_false_iff]⟩

#guard spelling `Nat.add == "Nat.add"
#guard binaryName `Nat.add == `Nat.add
#guard binaryName `memory != `memory
#guard binaryName `fir_heap_frontier != `fir_heap_frontier
#guard binaryName `_fir_resident_link_rewrite_probe != `_fir_resident_link_rewrite_probe
#guard binaryLocalName ⟨`x⟩ == ⟨`x⟩
#guard binaryLocalName ⟨`_fir_inline_getTag_object⟩ != ⟨`_fir_inline_getTag_object⟩
#guard binaryLocalName ⟨`inlineNatShiftRightValue⟩ != ⟨`inlineNatShiftRightValue⟩
#guard (Name.mkSimple "a».b").toString == (Name.str (Name.mkSimple "a»") "b").toString
#guard spelling (Name.mkSimple "a».b") != spelling (Name.str (Name.mkSimple "a»") "b")
#guard spelling (.num `xyz 7) != spelling (.str `xyz "7")
#guard spelling (.str .anonymous "0»") != spelling .anonymous

end Fir.Wasm.Symbol
