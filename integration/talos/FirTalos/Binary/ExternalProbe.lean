import FirTalos.Binary.ExternalContract
import FirTalos.Binary.ExternalWordHandled
import Fir.Compiler.ContractProbes
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.PrimitiveTable
import Fir.Wasm.Emit.ResidentFixedWidth
import FirTalos.HostedBackend

/-!
# Non-vacuity probe for mixed external and runtime contracts

This file pins one exact source external (`UInt32.add`) through the hosted
compiler and the closed binary compiler. The source import is observable before
linking. The binary linker replaces it with the resident fixed-width helper.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ExternalProbe

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm
open Fir.Compiler.Primitives FirTalos.Binary.ExternalWords
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

private def addProgram : ImpureProgram :=
  Fir.Compiler.ContractProbes.externCall ``UInt32.add
    [LCNF.ImpureType.uint32, LCNF.ImpureType.uint32] LCNF.ImpureType.uint32

private def boxParam : LCNF.Param .impure :=
  { fvarId := ⟨`box_input⟩
    binderName := `box_input
    type := LCNF.ImpureType.uint32
    borrow := false }

private def mixedProgram : ImpureProgram :=
  { addProgram with
    decls := addProgram.decls.push {
      name := `box_probe
      levelParams := []
      type := LCNF.ImpureType.tobject
      params := #[boxParam]
      value := .code (.let {
        fvarId := ⟨`boxed_result⟩
        binderName := `boxed_result
        type := LCNF.ImpureType.tobject
        value := .box LCNF.ImpureType.uint32 ⟨`box_input⟩
      } (.return ⟨`boxed_result⟩))
      inlineAttr? := none
    } }

private def addModule : Fir.LeanIR.Spec.Module :=
  Fir.LeanIR.Spec.Module.ofProgram mixedProgram fun name =>
    { initClass := .regular, publicIO := name != ``UInt32.add }

/-- The singleton external family exercised by this probe. -/
def uint32AddExt (name : Name) : Prop := name = ``UInt32.add

theorem uint32Add_external_private :
    (addModule.metaOf ``UInt32.add).publicIO = false := by
  rfl

/-- The concrete external target routes every request for this declaration
through the private `leafHost` backed by `scalarTable`. -/
theorem uint32Add_privateScalarDispatch {args : Array ConcreteValue}
    {store : MemoryState} (world : Nat) :
    withPublicHost addModule scalarTable (fun _ _ _ _ => .refuse "no public host")
      ``UInt32.add args store world =
    leafHost addModule scalarTable ``UInt32.add args store world := by
  simp [withPublicHost, uint32Add_external_private]

/-- The exact scalar-table contract needed by external headroom for the
singleton `UInt32.add` family. Its result is independent of the input heap. -/
theorem uint32Add_scalarNoLeaf : ScalarExternalNoLeaf uint32AddExt := by
  intro name nameEq args c answer o
  change name = ``UInt32.add at nameEq
  subst name
  have answer' : fn2 UInt32.add args = some c := by
    simpa [scalarTable, leafTable, natTable, intTable, byteTable, word32Table] using answer
  cases args with
  | nil => simp [fn2, fn2?] at answer'
  | cons left rest =>
      cases rest with
      | nil => simp [fn2, fn2?] at answer'
      | cons right rest =>
          cases rest with
          | cons third rest => simp [fn2, fn2?] at answer'
          | nil =>
              cases hLeft : Leaf.read (α := UInt32) left with
              | none => simp [fn2, fn2?, hLeft] at answer'
              | some x =>
                  cases hRight : Leaf.read (α := UInt32) right with
                  | none => simp [fn2, fn2?, hLeft, hRight] at answer'
                  | some y =>
                      simp [fn2, fn2?, hLeft, hRight, Leaf.give] at answer'
                      subst c
                      simp

/-- Instantiate the actual cursor premise used by the binary headroom proof. -/
theorem uint32Add_cursorGrow :
    FirTalos.Linking.Headroom.ExternalCallCursorGrow uint32AddExt
      (FirTalos.HostedSteps.hostedServices.externals
        (FirTalos.Binary.ExternalOracleBridge.scalarExternalTarget addModule)) :=
  FirTalos.Linking.hostedScalar_cursorGrow (mod := addModule) uint32Add_scalarNoLeaf

/-- For every pair of `UInt32` arguments, the private scalar table returns
the wrapped scalar sum and does not allocate a heap leaf. -/
theorem uint32Add_scalarTable (left right : UInt32) :
    scalarTable ``UInt32.add
      [.scalar (.uint32 left), .scalar (.uint32 right)] =
      some (.scalar (.uint32 (UInt32.add left right))) := by
  simp [scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
    fn2, fn2?, Leaf.read, Leaf.give]

private def addRequest (left right : UInt32) (params : Array Fir.LeanIR.Spec.Param)
    (attr : ExternAttrData) : Fir.LeanIR.Spec.Request .bits32 where
  name := ``UInt32.add
  params := params
  result := .scalar .uint32
  args := #[.scalar (.uint32 left), .scalar (.uint32 right)]
  publicIO := false
  attr := attr

/-- The source oracle succeeds and preserves heap and world at every scalar input. -/
theorem uint32Add_primitiveReply (left right : UInt32) (params : Array Fir.LeanIR.Spec.Param)
    (attr : ExternAttrData) (heap : Fir.LeanIR.Spec.Heap .bits32) (world : Nat) :
    scalarPrimitives.meaning (addRequest left right params attr) heap world =
      .ok (.scalar (.uint32 (UInt32.add left right))) heap world := by
  have lent : allLent params (addRequest left right params attr).args = true := by
    rcases params with ⟨_ | ⟨p, _ | ⟨q, ps⟩⟩⟩ <;> simp [allLent, addRequest, Fir.LeanIR.Spec.Value.loc?]
  have read : contents heap (addRequest left right params attr).args =
      some [.scalar (.uint32 left), .scalar (.uint32 right)] := rfl
  change leafMeaning (scalarTable ``UInt32.add) (addRequest left right params attr) heap world = _
  unfold leafMeaning
  rw [read, show allLent (addRequest left right params attr).params
    (addRequest left right params attr).args = true from lent]
  simp only [Option.bind_some, uint32Add_scalarTable]
  rfl

open Fir.LeanIR.Spec in
private theorem checked_uint32 {v w : Fir.LeanIR.Spec.Value .bits32}
    (ok : checkedValue v (.scalar .uint32) = .ok w) : ∃ x, v = .scalar (.uint32 x) := by
  have good : v.matchesType (.scalar .uint32) = true := by
    change (do ensure .fir (v.matchesType (.scalar .uint32))
               pure v : Exec _) = .ok w at ok
    obtain ⟨_, test, _⟩ := bind_ok ok
    exact ensure_ok test
  cases v with
  | erased => contradiction
  | object ref => cases ref <;> contradiction
  | scalar x => cases x <;> first | contradiction | exact ⟨_, rfl⟩

open Fir.LeanIR.Spec in
private theorem two_uint32 {args : Array (Fir.LeanIR.Spec.Value .bits32)}
    {p r : Fir.LeanIR.Spec.Param} {env : Env .bits32}
    (lp : ImpureType.ofExpr? p.type = some (.scalar .uint32))
    (rp : ImpureType.ofExpr? r.type = some (.scalar .uint32))
    (bound : bindParams [] #[p,r] args = .ok env) :
    ∃ a b, args = #[.scalar (.uint32 a), .scalar (.uint32 b)] := by
  obtain ⟨len, typed⟩ := RC.bindParams_typed bound
  obtain ⟨_ | ⟨x, _ | ⟨y, _ | rest⟩⟩⟩ := args <;> simp at len
  obtain ⟨t, _, left, vx⟩ := typed (p,x) (by simp)
  obtain ⟨s, _, right, vy⟩ := typed (r,y) (by simp)
  have tl : t = .scalar .uint32 := Option.some.inj (left.symm.trans lp)
  have tr : s = .scalar .uint32 := Option.some.inj (right.symm.trans rp)
  subst t s
  obtain ⟨a, rfl⟩ := checked_uint32 vx
  obtain ⟨b, rfl⟩ := checked_uint32 vy
  exact ⟨a, b, rfl⟩

/-- The private scalar handler accepts every well-formed request of the mixed
module, including requests on heaps with unrelated live objects. -/
theorem uint32Add_wellFormedReply {q : Fir.LeanIR.Spec.Request .bits32}
    (ok : q.wellFormed addModule) (heap : Fir.LeanIR.Spec.Heap .bits32) (world : Nat) :
    ∃ v, scalarPrimitives.meaning q heap world = .ok v heap world := by
  rcases q with ⟨name, params, result, args, publicIO, attr, mode⟩
  dsimp only [Fir.LeanIR.Spec.Request.wellFormed] at ok
  obtain ⟨_, d, found, ext, rfl, ty, rfl, rfl, env, bound⟩ := ok
  have mem : d ∈ mixedProgram.decls := Array.mem_of_find?_eq_some found
  have eq : d.name = name := by simpa [Program.findDecl?] using Array.find?_some found
  subst name
  simp only [mixedProgram, addProgram, Fir.Compiler.ContractProbes.externCall,
    Array.mem_push] at mem
  simp [Array.mem_def] at mem
  rcases mem with (rfl | rfl) | rfl
  · cases ext
  · have ty' : some (ImpureType.scalar .uint32) = some result := ty
    cases ty'
    obtain ⟨a,b,rfl⟩ := two_uint32 (lp := rfl) (rp := rfl) bound
    exact ⟨_, uint32Add_primitiveReply a b _ _ _ _⟩
  · cases ext

/-- Non-vacuity of the declaration premise on the mixed program. This
control is tagged `program-instance` and `retain-control`. -/
theorem uint32Add_declarations : WordDeclarations addModule := by
  intro n d found attr ext
  have mem : d ∈ mixedProgram.decls := Array.mem_of_find?_eq_some found
  have eq : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
  subst n
  simp only [mixedProgram, addProgram, Fir.Compiler.ContractProbes.externCall, Array.mem_push] at mem
  simp [Array.mem_def] at mem
  rcases mem with (rfl | rfl) | rfl
  · cases ext
  · have plain : attr = ⟨[]⟩ := (LCNF.DeclValue.extern.inj ext).symm
    subst attr
    have read : Reads UInt32 .uint32 := by
      intro v h
      cases v <;> first | contradiction | exact ⟨_, rfl⟩
    exact ⟨rfl, [.uint32, .uint32], .uint32,
      .binary UInt32.add rfl read read (fun _ => ⟨_, rfl, rfl⟩), rfl, rfl⟩
  · cases ext

/-- The actual handler premise for either accepted entry of the mixed probe.
This covers every dispatched request, irrespective of heap and arguments.
Blueprint control tags are `program-instance` and `retain-control`. -/
theorem uint32Add_handled {entry : Name} (accepted : Accepted addModule entry)
    (src : Fir.LeanIR.Spec.ExternalOracle .bits32) (input : SourceInput) :
    FirTalos.Linking.ScalarHandled addModule src entry input :=
  uint32Add_declarations.handled accepted src input

#guard (Fir.LeanIR.Spec.checkTier1Ownership .bits32 addModule `zero).isOk
#guard (Fir.LeanIR.Spec.checkTier1Ownership .bits32 addModule `box_probe).isOk
#guard Fir.Wasm.supportedProgram mixedProgram

#guard match FirTalos.hostedBackend.compile mixedProgram #[`zero, `box_probe] with
  | .ok _ => true
  | .error _ => false

#guard match compileBinaryArtifact mixedProgram #[`zero, `box_probe] with
  | .error _ => false
  | .ok artifact =>
      artifact.source.initializers.isEmpty &&
      artifact.source.imports.any
        (fun import_ => import_.declaration? == some ``UInt32.add) &&
      artifact.source.runtimeOperations.any (fun operation =>
        match operation with | .box _ _ => true | _ => false) &&
      !(artifact.linked.imports.any
        (fun import_ => import_.declaration? == some ``UInt32.add)) &&
      artifact.linked.functions.any
        (fun function => function.name ==
          Fir.Wasm.Emit.ResidentFixedWidth.externalName ``UInt32.add)

end FirTalos.Binary.ExternalProbe
