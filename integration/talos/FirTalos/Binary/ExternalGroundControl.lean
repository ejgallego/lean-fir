import FirTalos.Binary.ConstantsControl
import FirTalos.Binary.ExternalImportControl

/-!
# An uncached ground sum alongside a lazy constant

`groundSum` calls the private UInt32 addition primitive. A different
export reads `scalarConst`, giving it a slot. The ground call must return
42 and preserve a value supplied by the caller for that slot. This is a
`program-instance` test at the `retain-control` stage.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalGroundControl

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.CompiledDecode
open FirTalos.Linking FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalProbe
open private addProgram addModule from FirTalos.Binary.ExternalProbe
open private decl ld par scalarConst from FirTalos.Binary.ConstantsControl
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

private def groundSum : Spec.Decl :=
  decl `groundSum LCNF.ImpureType.uint32 #[] <|
    .let (ld `a LCNF.ImpureType.uint32 (.lit (.uint32 17))) <|
    .let (ld `b LCNF.ImpureType.uint32 (.lit (.uint32 25))) <|
    .let (ld `sum LCNF.ImpureType.uint32 (.fap ``UInt32.add #[.fvar ⟨`a⟩, .fvar ⟨`b⟩])) <|
    .return ⟨`sum⟩

private def readConst : Spec.Decl :=
  decl `readConst LCNF.ImpureType.uint32 #[par `u LCNF.ImpureType.uint32] <|
    .let (ld `out LCNF.ImpureType.uint32 (.fap `scalarConst #[])) <|
    .return ⟨`out⟩

private def program : ImpureProgram :=
  { decls := ((addProgram.decls.push groundSum).push readConst).push scalarConst }

private def mod : Spec.Module := Spec.Module.ofProgram program fun n =>
  if n == `groundSum then { initClass := .simpleGround }
  else if n == `scalarConst then { initClass := .closedLazy }
  else { initClass := .regular, publicIO := n != ``UInt32.add }

private def exports : Array Name := #[`groundSum, `scalarConst, `readConst]

private def supported (i : Fir.Wasm.Import) : Bool :=
  match i.key with
  | .runtime (.cacheSet ..) | .external _ => true
  | _ => false

private def checks : Bool :=
  exports.toList.all (fun e => (Spec.checkTier1Ownership .bits32 mod e).isOk) &&
  match typedBinaryBackend.compile mod.program exports with
  | .ok art => art.source.imports.toList.all supported
  | .error _ => false

#guard checks
#guard (FirTalos.hostedBackend.compile program exports).isOk
#guard match typedBinaryBackend.compile mod.program exports with
  | .error _ => false
  | .ok art =>
    art.source.initializers == #[`scalarConst] && binarySlots art == [`scalarConst] &&
      art.source.imports.any (fun i => i.key == .external ``UInt32.add) &&
      exports.all fun e => (typedBinaryBackend.lookupExport art e).isSome

/-- Decode and call the linked bytes. A cold ground call leaves the lazy
slot empty. A warm call must return the very same cache to the caller. -/
private def preservesSlot (cached : Option UInt32) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile mod.program exports | return false
  let .ok d := decodeWasmModule art.bytes | return false
  let some (exp, _) := typedBinaryBackend.lookupExport art `groundSum | return false
  let base := linkedReportFinish art.linked
  let caches := cached.toList.map fun v => (`scalarConst, ConcreteValue.word32 (Word32.ofUInt32 v))
  let init : TargetInit := {
    args := #[], hostAddrs := [], world := 0
    state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches } }
  let slots := binarySlots art
  let .Success vs last := Wasm.run 50000 d exp (binaryInitialStore d slots init)
    (binaryEntryArgs init) {} | return false
  let .terminates reports _ r := returnedBehavior d slots init last vs | return false
  return (match vs with | [.i32 42] => true | _ => false) &&
    reports.isEmpty && r.final.caches == caches && r.final.mem.heapCursor == base

#guard preservesSlot none
#guard preservesSlot (some 85)

private theorem same_external {n : Name} {d : Spec.Decl} {attr : ExternAttrData}
    (found : mod.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    addModule.program.findDecl? n = some d ∧ n = ``UInt32.add := by
  have mem : d ∈ program.decls := Array.mem_of_find?_eq_some found
  have eq : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
  subst n
  simp only [program, addProgram, Fir.Compiler.ContractProbes.externCall, Array.mem_push] at mem
  simp [Array.mem_def] at mem
  rcases mem with (((rfl | rfl) | rfl) | rfl) | rfl <;> first | exact ⟨rfl, rfl⟩ | cases ext

private theorem words : WordDeclarations mod :=
  fun _ _ found _ ext => uint32Add_declarations _ _ (same_external found ext).1 _ ext

private theorem privateImports : PrivateScalarImports mod := by
  intro n d found attr ext
  rw [(same_external found ext).2]
  rfl

private theorem noGround : ∀ n ∈ cachedDeclarationNames program, (mod.metaOf n).initClass ≠ .simpleGround := by
  intro n mem
  have slots : cachedDeclarationNames program = #[`scalarConst] := by
    simp [cachedDeclarationNames, program, addProgram, Fir.Compiler.ContractProbes.externCall,
      groundSum, readConst, scalarConst, decl, ld, collectCachedCallsCode, addUniqueName]
  rw [slots] at mem
  simp at mem
  subst n
  intro eq
  cases eq

theorem ground_and_lazy_of_check {F : Name → Fir.Wasm.Function → Prop} {e : Name}
    (checked : checks = true)
    (artifact : CompiledArtifact typedBinaryBackend mod.program exports e)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program exports e)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (scalarExternalTarget mod))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false →
      ∀ n, ExternalDecl mod n → Installs F n s) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  obtain ⟨_, bytes⟩ := CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled
  have request := CompiledAbi.requested_of_resolved bytes artifact.exported
  unfold checks at checked
  rw [artifact.compiled] at checked
  simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at checked
  refine binaryMeetsContract_words_of_imports artifact h ?_ noGround privateImports words ?_ facts steps
  · have ok := checked.1 e request
    unfold Accepted
    cases run : Spec.checkTier1Ownership .bits32 mod e with
    | ok _ => rfl
    | error err => rw [run] at ok; cases ok
  · intro i mem op key
    have ok := checked.2 i mem
    unfold supported at ok
    rw [key] at ok
    cases op <;> try contradiction
    exact ⟨.inr ⟨_, _, rfl⟩, fun _ _ eq => by cases eq⟩

end FirTalos.Binary.ExternalGroundControl
