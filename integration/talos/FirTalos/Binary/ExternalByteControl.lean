import FirTalos.Binary.ExternalBoundedContract
import FirTalos.Binary.ExternalProbe

/-!
# A narrow argument at the private scalar boundary

The widening helper relies on the incoming word fitting in eight bits.
Exercise the linked export at both endpoints and check the guard just
outside the supported range. This is a `program-instance` test at the
`retain-control` stage.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalByteControl

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Linking FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open FirTalos.Binary.CompiledDecode FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalSlots
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

private def program : ImpureProgram :=
  Fir.Compiler.ContractProbes.externCall ``UInt8.toUInt32
    [LCNF.ImpureType.uint8] LCNF.ImpureType.uint32

private def mod : Spec.Module := Spec.Module.ofProgram program fun n =>
  { initClass := .regular, publicIO := n != ``UInt8.toUInt32 }

private def limit (name : Name) : Option Nat :=
  if name == ``UInt8.toUInt32 then some 256 else none

private def args (x : UInt32) := #[ConcreteValue.word32 (Word32.ofUInt32 x)]

#guard boundedArgs limit ``UInt8.toUInt32 (args 255)
#guard !boundedArgs limit ``UInt8.toUInt32 (args 256)

private def checks : Bool :=
  (Spec.checkTier1Ownership .bits32 mod `zero).isOk &&
  match typedBinaryBackend.compile mod.program #[`zero] with
  | .ok art => art.source.imports.toList.all fun i => i.key == .external ``UInt8.toUInt32
  | .error _ => false

#guard checks
#guard (FirTalos.hostedBackend.compile program #[`zero]).isOk

private def widens (x : UInt8) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile program #[`zero] | return false
  let .ok d := decodeWasmModule art.bytes | return false
  let some (exp, _) := typedBinaryBackend.lookupExport art `zero | return false
  let base := linkedReportFinish art.linked
  let init : TargetInit := {
    args := args x.toUInt32, hostAddrs := [], world := 0
    state := { mem := { memory := Array.replicate base 0, heapCursor := base }, caches := [] } }
  let .Success [.i32 y] _ := Wasm.run 50000 d exp (binaryInitialStore d (binarySlots art) init)
    (binaryEntryArgs init) {} | return false
  return y == x.toUInt32

#guard widens 0
#guard widens 255

private theorem signature {n : Name} {d : Spec.Decl} {attr : ExternAttrData}
    (found : mod.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    n = ``UInt8.toUInt32 ∧ attr = ⟨[]⟩ ∧
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some (.scalar .uint8)] ∧
      ImpureType.ofExpr? d.type = some (.scalar .uint32) := by
  have mem : d ∈ program.decls := Array.mem_of_find?_eq_some found
  have name : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
  subst n
  simp [program, Fir.Compiler.ContractProbes.externCall, Array.mem_def] at mem
  rcases mem with rfl | rfl
  · cases ext
  · exact ⟨rfl, (LCNF.DeclValue.extern.inj ext).symm, rfl, rfl⟩

private theorem words : WordDeclarations mod := by
  intro n d found attr ext
  obtain ⟨rfl, rfl, params, result⟩ := signature found ext
  have read : Reads UInt8 .uint8 := by
    intro v typed
    cases v <;> first | contradiction | exact ⟨_, rfl⟩
  exact ⟨rfl, [.uint8], .uint32,
    .unary UInt8.toUInt32 rfl read (fun _ => ⟨_, rfl, rfl⟩), params, result⟩

private theorem priv : PrivateScalarImports mod := by
  intro n d found attr ext
  rw [(signature found ext).1]
  rfl

private theorem declared : DeclaredBounds mod limit := by
  intro n d found attr ext k bounded p mem
  obtain ⟨rfl, _, params, _⟩ := signature found ext
  have size : some 256 = some k := bounded
  cases size
  have listed := List.mem_map_of_mem (f := fun x : Spec.Param => ImpureType.ofExpr? x.type)
    (Array.mem_toList_iff.mpr mem)
  rw [params] at listed
  exact .inl ⟨List.mem_singleton.mp listed, Nat.le_refl _⟩

/-- Both host success and the implementation laws are still explicit.
The linked contract uses the original scalar target at every input. -/
theorem widens_of_check {F : Name → Fir.Wasm.Function → Prop}
    (checked : checks = true)
    (artifact : CompiledArtifact typedBinaryBackend mod.program #[`zero] `zero)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program #[`zero] `zero)
    (facts : HelperFacts F (ExternalDecl mod) { artifact.artifact with source := h.artifact.symbolic }
      h.artifact (guardedTarget (boundedArgs limit) (scalarExternalTarget mod)))
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false →
      ∀ n, ExternalDecl mod n → Installs F n s) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  unfold checks at checked
  rw [artifact.compiled] at checked
  simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at checked
  refine binaryMeetsContract_words_of_bounds artifact h ?_ (fun _ _ eq => by cases eq)
    priv words declared ?_ facts steps
  · unfold Accepted
    cases run : Spec.checkTier1Ownership .bits32 mod `zero with
    | ok _ => rfl
    | error err => rw [run] at checked; cases checked.1
  · intro i mem op key
    have ext := eq_of_beq (checked.2 i mem)
    rw [key] at ext
    cases ext

end FirTalos.Binary.ExternalByteControl
