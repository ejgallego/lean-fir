module

public import Fir.Wasm.Concrete.SizeLimit
public import Fir.Wasm.Emit.ResidentLinker
public import Fir.LeanIR.Spec.Model
import all Lean.Compiler.LCNF.Basic

/-! # Binary support and source witnesses for target limits -/

@[expose] public section

namespace Fir.Compiler
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete

namespace Contract

/-- The linker implements this extern at the signature that lowering gives it. -/
def residentExtern (d : Spec.Decl) : Bool :=
  match Fir.Wasm.externalImport d with
  | .ok i => Fir.Wasm.Emit.ResidentLinker.implements d.name i.signature
  | .error _ => false

end Contract
open Contract

def ValidatedProgram (p : ImpureProgram) : Prop :=
  p.decls.all (supportedDecl p) = true ∧ reuseCapacitySafeProgram p = true

def ValidatedEntries (p : ImpureProgram) (entries : Array Name) : Prop :=
  ValidatedProgram p ∧ entries.toList.Nodup ∧
    ∀ e ∈ entries, ∃ d ∈ p.decls, d.name = e ∧ ∃ code, d.value = .code code

def ValidatedBinary (p : ImpureProgram) (entries : Array Name) : Prop :=
  ValidatedEntries p entries ∧
    ∀ d ∈ p.decls, ∀ attr, d.value = .extern attr → residentExtern d = true

namespace BinarySource

theorem smallerAlt {cs : LCNF.Cases .impure} {a : LCNF.Alt .impure} (ha : a ∈ cs.alts.toList) :
    sizeOf a.getCode < sizeOf (LCNF.Code.cases cs) := by
  have lt : sizeOf a < sizeOf (LCNF.Code.cases cs) := by
    cases cs with
    | mk tn rt d alts =>
      cases alts with
      | mk l =>
        change a ∈ l at ha
        have h1 := List.sizeOf_lt_of_mem ha
        simp +arith at h1 ⊢
        omega
  cases a with
  | default body => change sizeOf body < _; simp +arith at lt ⊢; omega
  | ctorAlt info body => change sizeOf body < _; simp +arith at lt ⊢; omega
  | alt _ _ _ imp => nomatch imp

/-- Visit each source let once, including join bodies and all alternatives. -/
def lets : LCNF.Code .impure → List (LCNF.LetDecl .impure)
  | .let decl cont => decl :: lets cont
  | .fun _ _ imp => nomatch imp
  | .jp decl cont => lets decl.value ++ lets cont
  | .cases cs => cs.alts.toList.attach.flatMap fun a => lets a.val.getCode
  | .oset _ _ _ cont | .uset _ _ _ cont | .sset _ _ _ _ _ cont
  | .setTag _ _ cont | .inc _ _ _ _ cont | .dec _ _ _ _ _ cont
  | .del _ cont => lets cont
  | .jmp _ _ | .return _ | .unreach _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | exact smallerAlt (Subtype.property _)
    | simp +arith
  all_goals cases ‹LCNF.FunDecl .impure›; simp +arith [LCNF.FunDecl.value]

def declLets (d : LCNF.Decl .impure) : List (LCNF.LetDecl .impure) :=
  match d.value with
  | .code c => lets c
  | .extern _ => []

def HasLiteral (p : ImpureProgram) (v : LCNF.LitValue) : Prop :=
  ∃ d ∈ p.decls, ∃ l ∈ declLets d, l.value = .lit v

/-- Each source partial application is a candidate. A declaration of arity
a also has a possible prefix at each length in [0, a). Count sites and
prefixes separately, regardless of descriptor sharing. -/
def candidateCount (p : ImpureProgram) : Nat :=
  (p.decls.toList.map fun d =>
    d.params.size + ((declLets d).filter fun l => l.value matches .pap ..).length).sum

end BinarySource

namespace Contract
open BinarySource

/-- Independent source evidence. Indices require at least n+1 candidates.
The encoded length has its own output-based equivalence. -/
def Exceeds (p : ImpureProgram) (k : TargetSizeLimit) (n : Nat) : Prop :=
  k.maximum < n ∧ match k with
  | .stringBytes => ∃ s, HasLiteral p (.str s) ∧ n = s.utf8ByteSize
  | .naturalLimbs => ∃ v, HasLiteral p (.nat v) ∧ n = v.log2 / 64 + 1
  | .naturalBytes => ∃ v, HasLiteral p (.nat v) ∧ n = 32 + 8 * (v.log2 / 64 + 1)
  | .closureArity => ∃ d ∈ p.decls, n = d.params.size
  | .captureCount => ∃ d ∈ p.decls, n < d.params.size
  | .closureBytes => ∃ d ∈ p.decls, ∃ f < d.params.size, n = 32 + 8 * f
  | .projectionOffset => ∃ d ∈ p.decls, ∃ i, i + 2 ≤ d.params.size ∧ n = 32 + 8 * i
  | .targetIndex => n < p.decls.size
  | .descriptorIndex => n < candidateCount p
  | .descriptorCount => n ≤ candidateCount p
  | .binaryBytes => False

end Contract
end Fir.Compiler
