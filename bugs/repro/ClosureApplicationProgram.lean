import Fir.Compiler.Contract

/-! Compare the source and emitted bytes on a shared or singly owned closure.
The erased slot contains the normal zero sentinel in both programs. -/
set_option autoImplicit false
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open Lean.Compiler.LCNF.ImpureType (object tobject erased uint8 uint64)

namespace ClosureApplicationProgram

/-- A successful inline application row cannot take an object-typed argument
for an erased parameter. This says what type the argument has. The runtime word in a local
is a separate invariant. -/
theorem inline_erased_argument
    {dst clo : FVarId} {result : AbiKind} {code : List Instruction}
    {args params : Array AbiKind} {target : Spec.Decl} {fixed i : Nat}
    {row : List Instruction × List Instruction}
    (made : compileClosureCandidateAt dst clo result code args target params fixed = some row)
    (bound : i < args.size) (slot : params[fixed + i]? = some .erased) :
    args[i] = .erased := by
  have fit : kindsLeanCompatible args (params.extract fixed (fixed + args.size)) = true := by
    apply Classical.byContradiction
    intro bad
    unfold compileClosureCandidateAt at made
    split at made
    · contradiction
    · simp [Bool.eq_false_iff.mpr bad] at made
  simp only [kindsLeanCompatible, Bool.and_eq_true, beq_iff_eq] at fit
  have lane := Array.all_eq_true.mp fit.2 i (by rw [Array.size_zip, ← fit.1, Nat.min_self]; exact bound)
  obtain ⟨_, value⟩ := Array.getElem?_eq_some_iff.mp slot
  simp only [Array.getElem_zip, Array.getElem_extract, value] at lane
  cases h : args[i] <;> simp [h, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at lane ⊢

#print axioms inline_erased_argument

private def v (n : Name) : FVarId := ⟨n⟩
private def param (n : Name) (t : Expr) : Spec.Param := ⟨v n, n, t, false⟩
private def decl (n : Name) (ps : Array Spec.Param) (t : Expr) (body : Spec.Code) : Spec.Decl :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code body }
private def bind (n : Name) (t : Expr) (rhs : LCNF.LetValue .impure) (k : Spec.Code) : Spec.Code :=
  .let ⟨v n,n,t,rhs⟩ k

private def program (shared : Bool) : ImpureProgram :=
  let inspect := decl `inspect #[param `x object, param `e erased, param `z erased] tobject <|
    bind `b uint8 (.isShared (v `x)) <| .dec (v `x) 1 false false none <|
    bind `s tobject (.box uint8 (v `b)) <| .return (v `s)
  let done := bind `y uint8 (.unbox (v `r)) <| .dec (v `r) 1 true false none <| .return (v `y)
  let call := bind `r tobject (.fvar (v `c) #[.erased]) <|
    if shared then .dec (v `c) 1 false false none done else done
  let entry := decl `observe #[param `u uint64] uint8 <|
    bind `p object (.box uint64 (v `u)) <|
    bind `c object (.pap `inspect #[.fvar (v `p), .erased]) <|
    if shared then .inc (v `c) 1 false false call else call
  ⟨#[inspect,entry]⟩

def run : IO Unit := do
  IO.FS.createDirAll ".deps/closure-take"
  for shared in [false, true] do
    let m := Spec.Module.ofProgram (program shared)
    let e := `observe
    let .ok () := Spec.checkTier1Closures .bits32 m e
      | throw (IO.userError "the closure checker rejected the source")
    unless supportedProgram m.program do throw (IO.userError "unsupported Wasm fragment")
    let admission := Spec.checkTier1Ownership .bits32 m e
    IO.println s!"shared={shared}, checkTier1Closures passed, checkTier1Ownership={repr admission}"
    let .inl (.terminates _ _ (.scalar (.uint8 x))) :=
        Spec.atTime m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unexpected")
          (Spec.start m e #[.scalar (.uint64 0xfedcba9876543210)]) 64
      | throw (IO.userError "expected a source result")
    unless x == (if shared then 1 else 0) do throw (IO.userError "unexpected source sharing flag")
    let .ok art := compileBinaryArtifact m.program #[e]
      | throw (IO.userError "compilation failed")
    unless art.linked.imports.isEmpty && (validateModule art.linked).isOk &&
        art.source.closureDescriptors.contains #[.object, .erased] do
      throw (IO.userError "missing erased descriptor or closed artifact")
    IO.FS.writeBinFile s!".deps/closure-take/observe-{shared}.wasm" art.bytes

end ClosureApplicationProgram

def main : IO Unit := ClosureApplicationProgram.run
