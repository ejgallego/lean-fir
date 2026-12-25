import Fir.Wasm.Lower
import Fir.Wasm.Emit.Binary

namespace FirExamples.SelfHostLower

open Lean Lean.Compiler Fir.Wasm

private def mkFVar (n : Name) : FVarId := ⟨n⟩
private def mkParam (id : FVarId) (ty : Expr) : LCNF.Param .impure :=
  { fvarId := id, binderName := id.name, type := ty, borrow := false }
private def mkLet (id : FVarId) (ty : Expr) (v : LCNF.LetValue .impure) : LCNF.LetDecl .impure :=
  { fvarId := id, binderName := id.name, type := ty, value := v }

/-- Construct an actual multi-function Lean IR (`ImpureProgram`) with `.fap`
internal call, `.cases` on `Bool`, and `.lit` `UInt32` values, run FIR's real
`Fir.Wasm.lower` + `Fir.Wasm.Emit.encode` (full IR->Wasm lowering + symbolic
validation + binary encoding) INSIDE Wasm32, and return a standalone zero-import
Wasm32 binary! -/
def compileImpureBranchWasm (k : UInt32) : ByteArray :=
  let bId := mkFVar `b
  let xId := mkFVar `x
  let r0Id := mkFVar `r0
  let r1Id := mkFVar `r1
  let falseInfo : LCNF.CtorInfo :=
    { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
  let u8Ty := LCNF.ImpureType.uint8
  let u32Ty := LCNF.ImpureType.uint32
  let helperDecl : LCNF.Decl .impure := {
    name := `idU32
    levelParams := []
    type := u32Ty
    params := #[mkParam xId u32Ty]
    value := .code (.return xId)
    safe := true
    inlineAttr? := none
  }
  let body : LCNF.Code .impure :=
    .cases (.mk `Bool u32Ty bId #[
      .ctorAlt falseInfo
        (.let (mkLet r0Id u32Ty (.lit (.uint32 k)))
         (.let (mkLet xId u32Ty (.fap `idU32 #[.fvar r0Id]))
          (.return xId))),
      .default
        (.let (mkLet r1Id u32Ty (.lit (.uint32 (k + 100)))) (.return r1Id))
    ])
  let mainDecl : LCNF.Decl .impure := {
    name := `main
    levelParams := []
    type := u32Ty
    params := #[mkParam bId u8Ty]
    value := .code body
    safe := true
    inlineAttr? := none
  }
  let prog : Fir.LeanIR.ImpureProgram := { decls := #[helperDecl, mainDecl] }
  match Fir.Wasm.lower prog with
  | .error _ => ByteArray.empty
  | .ok sym =>
      match Fir.Wasm.Emit.encode sym with
      | .error _ => ByteArray.empty
      | .ok bytes => bytes

end FirExamples.SelfHostLower
