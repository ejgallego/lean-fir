module

public import Fir.Compiler.WideCheck
meta import Fir.Compiler.WideCheck
import all Fir.LeanIR.FloatPrimitives
import all Fir.Wasm.Emit.ExternalRuntime
import Fir.LeanIR.CoreBodies

/-!
# Contract probes

Regression checks for `Contract.lean`: wrong caches, wrong reference counts,
hidden closure captures and starving hosts are rejected, the laws of
`TargetModel` are consistent, and `Correct` has consequences under every model.
-/

@[expose] public section

namespace Fir.Compiler.ContractProbes
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open Lean.Compiler.LCNF.ImpureType (object tobject)

abbrev V := Spec.Value .bits32
def tag (n : Nat) (h : n ≤ WordSize.bits32.maxTaggedPayload := by decide) : V := .object (.tagged n h)
def y : FVarId := ⟨`y⟩
/-- `def zero : Nat := 0` -/
def constDecl : Spec.Decl :=
  {name := `zero, params := #[], levelParams := [], type := tobject, inlineAttr? := none,
   value := .code (.let ⟨y,`y,tobject,.lit (.nat 0)⟩ (.return y))}
def constMod : Spec.Module := Spec.Module.ofProgram ⟨#[constDecl]⟩ (fun _ => {initClass := .closedLazy})
def pol := Spec.stickyRcPolicy .bits32
def start (rt : Spec.Runtime .bits32) := Spec.start constMod `zero #[] rt

#guard (Spec.checkTier1Ownership .bits32 constMod `zero).isOk

-- An accepted code declaration can have the same source name as a resident
-- helper or the memory export. Keep the singleton witness inside the domain.
private def compilesAs (entry : Name) : Bool :=
  let m := Spec.Module.ofProgram ⟨#[{constDecl with name := entry}]⟩
    (fun _ => {initClass := .closedLazy})
  (Spec.checkTier1Ownership .bits32 m entry).isOk &&
    Fir.Wasm.supportedProgram m.program && (compileBinary m.program #[entry]).isOk

#guard [`memory, `fir_heap_frontier, `fir_heap_set_frontier,
  `fir_panic_report_reset, `fir_panic_report_append].all compilesAs

-- Both external names print as a».b. Validation checks uniqueness of the
-- actual wire names before it attempts to rewrite tail calls.
#guard
  let ext := fun (name : Name) => { constDecl with name, value := .extern ⟨[]⟩ }
  let p : ImpureProgram :=
    ⟨#[constDecl, ext (.mkSimple "a».b"), ext (.str (.mkSimple "a»") "b")]⟩
  let m := Spec.Module.ofProgram p fun n =>
    if n == `zero then { initClass := .closedLazy } else { initClass := .simpleGround }
  (Spec.checkTier1Ownership .bits32 m `zero).isOk && Fir.Wasm.supportedProgram p &&
    (lowerWithTailCalls p).isOk

-- Check that a caller, its lazy cache and both public exports agree on
-- the renamed constant. Check the supported external inventory separately.
#guard
  let value := {constDecl with name := `memory}
  let reader := { constDecl with
    name := `fir_heap_frontier
    value := .code (.let ⟨y,`y,tobject,.fap `memory #[]⟩ (.return y)) }
  (compileBinary ⟨#[value,reader]⟩ #[value.name,reader.name]).isOk

#guard Fir.Wasm.Emit.ResidentLinker.closedApplicationExternalDeclarations.all
  fun n => Fir.Wasm.Symbol.binaryName n == n

/-! ## Primitives at another signature

The linker implements `Nat.add` with two parameters. A module can declare an
extern with that name and one parameter. The hosted backend supports it. The
binary backend does not, because the linker has no code for it. -/

/-- `zero` calls the extern `name` with its own parameters. -/
def externCall (name : Name) (params : List Expr) (result : Expr) : ImpureProgram :=
  let ps := (params.mapIdx fun i t =>
    (⟨⟨.num `x i⟩, `x, t, false⟩ : LCNF.Param .impure)).toArray
  let call := .fap name (ps.map fun p => .fvar p.fvarId)
  ⟨#[{ constDecl with
        params := ps, type := result
        value := .code (.let ⟨y,`y,result,call⟩ (.return y)) },
     { constDecl with name, params := ps, type := result, value := .extern ⟨[]⟩ }]⟩

def unaryCall (name : Name) := externCall name [tobject] tobject

private theorem unary_signature {i : Fir.Wasm.Import} {name : Name}
    (ok : Fir.Wasm.externalImport { constDecl with
      name, params := #[⟨⟨.num `x 0⟩, `x, tobject, false⟩], value := .extern ⟨[]⟩ } = .ok i) :
    i.signature.params.size = 1 := by
  simp [Fir.Wasm.externalImport,Fir.Wasm.ExternalTypes.signature,Fir.Wasm.abiKind,
    Fir.Wasm.resultKinds,constDecl,Fir.Wasm.abiKind?_tobject,Bind.bind,Except.bind,pure,Except.pure] at ok
  subst ok; rfl

private theorem signature_size {s t : Fir.Wasm.Signature} (same : (some s == some t) = true) :
    s.params.size = t.params.size := by
  cases s; cases t
  rw [Option.some_beq_some] at same
  simp only [BEq.beq,Fir.Wasm.instBEqSignature.beq,Bool.and_eq_true] at same
  have same := same.1
  simp only [Array.isEqv] at same
  split at same
  · assumption
  · contradiction

private theorem unary_excluded {name : Name} {a b : Fir.Wasm.AbiKind} {results}
    (known : Fir.Wasm.Emit.ResidentLinker.residentSignature? name =
      some { params := #[a,b], results }) :
    residentExtern { constDecl with
      name, params := #[⟨⟨.num `x 0⟩, `x, tobject, false⟩], value := .extern ⟨[]⟩ } = false := by
  unfold residentExtern
  split
  · next i ok =>
    have one := unary_signature ok
    apply Bool.eq_false_iff.mpr
    intro same
    simp only [Fir.Wasm.Emit.ResidentLinker.implements,known] at same
    have two := signature_size same
    rw [one] at two
    exact absurd two (by simp)
  · rfl

theorem unary_not_binary {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    {name : Name} (no : residentExtern { constDecl with
      name, params := #[⟨⟨.num `x 0⟩, `x, tobject, false⟩], value := .extern ⟨[]⟩ } = false) :
    ¬ (binaryBackend lookup).Supported (unaryCall name) #[`zero] := fun h =>
  Bool.false_ne_true (no.symm.trans (h.2 _ (Array.mem_def.mpr (.tail _ (.head _))) _ rfl))

open Fir.Wasm.Emit in
private theorem natAdd_signature : ResidentLinker.residentSignature? `Nat.add =
    some { params := #[.tobject,.tobject], results := #[.tobject] } := by
  simp [ResidentLinker.residentSignature?,ResidentLinker.residentFamilies,
    ExternalRuntime.mathDeclarations,ExternalRuntime.coreOps,
    ExternalRuntime.compiledDeclarations,FloatPrimitives.Op.entry,FloatPrimitives.all,
    ResidentNumeric.externalDeclarations,ResidentNumeric.requiredExternalDeclarations,
    ResidentNumeric.expectedSignature?]

open Fir.Wasm.Emit in
private theorem stringDecEq_signature : ResidentLinker.residentSignature? `String.decEq =
    some { params := #[.object,.object], results := #[.uint8] } := by
  simp [ResidentLinker.residentSignature?,ResidentLinker.residentFamilies,
    ExternalRuntime.mathDeclarations,ExternalRuntime.coreOps,
    ExternalRuntime.compiledDeclarations,FloatPrimitives.Op.entry,FloatPrimitives.all,
    FloatPrimitives.names,
    ResidentNumeric.externalDeclarations,ResidentNumeric.requiredExternalDeclarations,
    ResidentNumeric.additionalExternalDeclarations,ResidentNatArithmetic.externalDeclarations,
    ResidentFixedWidth.externalDeclarations,ResidentFloat.externalDeclarations,
    ResidentRuntime.getObjTagNatDeclaration,ResidentArray.availableExternalDeclarations,
    ResidentArray.externalDeclarations,ResidentByteArray.externalDeclarations,
    ResidentNatMod.declaration,ResidentNatShift.declaration,ResidentNatShift.log2Declaration,
    ResidentPlatform.declaration,ResidentUSize.externalDeclarations,
    ResidentString.availableExternalDeclarations,ResidentString.externalDeclarations,
    ResidentString.expectedSignature?]

theorem unary_natAdd_excluded {Export Abi : Type}
    (lookup : ByteArray → Name → Option (Export × Abi)) :
    ¬ (binaryBackend lookup).Supported (unaryCall `Nat.add) #[`zero] :=
  unary_not_binary lookup (unary_excluded natAdd_signature)

theorem unary_stringDecEq_excluded {Export Abi : Type}
    (lookup : ByteArray → Name → Option (Export × Abi)) :
    ¬ (binaryBackend lookup).Supported (unaryCall `String.decEq) #[`zero] :=
  unary_not_binary lookup (unary_excluded stringDecEq_signature)

theorem unary_hosted {A Export Abi : Type} (adapt : Fir.Wasm.Module → Except String A)
    (lookup : A → Name → Option (Export × Abi)) {name : Name}
    (ok : Fir.Wasm.supportedProgram (unaryCall name) = true) :
    (hostedBackend adapt lookup).Supported (unaryCall name) #[`zero] :=
  ⟨ok, by simp, by simp [unaryCall,externCall,constDecl]⟩

private def externs (p : ImpureProgram) : Bool :=
  p.decls.all fun d => match d.value with | .extern _ => residentExtern d | .code _ => true

#guard [`Nat.add, `String.decEq].all fun name =>
  let p := unaryCall name
  Fir.Wasm.supportedProgram p && (lowerWithTailCalls p).isOk && !externs p &&
    !(compileBinary p #[`zero]).isOk

#guard [externCall `Nat.add [tobject,tobject] tobject,
    externCall `String.decEq [object,object] LCNF.ImpureType.uint8].all fun p =>
  Fir.Wasm.supportedProgram p && (lowerWithTailCalls p).isOk && externs p &&
    (compileBinary p #[`zero]).isOk

def at_ (src) (rt : Spec.Runtime .bits32) := Spec.atTime constMod pol src (start rt)

/-! ## Constants -/

theorem at_succ {src rt n s} (h : at_ src rt n = .inr s) : at_ src rt (n+1) = Spec.step constMod pol src s := by
  simp only [at_,Spec.atTime] at h ⊢; rw [h]

private theorem zero_found : constMod.program.findDecl? `zero = some constDecl := by
  simp [constMod,Spec.Module.ofProgram,Program.findDecl?,constDecl]

/-- The first five states of `zero` from a runtime in which it is not cached yet. -/
private theorem zero_states (src) {rt : Spec.Runtime .bits32} (miss : rt.globals.lookup `zero = none) :
    at_ src rt 1 = .inr ⟨.call `zero #[],[],rt⟩ ∧
    at_ src rt 2 = .inr ⟨.code {env := [],result := some .tobject}
      (.let ⟨y,`y,tobject,.lit (.nat 0)⟩ (.return y)),[.cache `zero],rt⟩ ∧
    at_ src rt 3 = .inr ⟨.code {env := [(y,tag 0)],result := some .tobject} (.return y),[.cache `zero],rt⟩ ∧
    at_ src rt 4 = .inr ⟨.ret (tag 0) .owned,[.cache `zero],rt⟩ ∧
    at_ src rt 5 = .inr ⟨.ret (tag 0) .owned,[],{ rt with globals := (`zero,tag 0) :: rt.globals }⟩ := by
  have found := zero_found
  have kind : (constMod.metaOf `zero).initClass = .closedLazy := rfl
  have eager : (constMod.metaOf `zero).eager = false := rfl
  have ty : ImpureType.ofExpr? constDecl.type = some .tobject := rfl
  have binds : Spec.bindParams [] constDecl.params (#[] : Array V) = .ok [] := rfl
  have s1 : at_ src rt 1 = .inr ⟨.call `zero #[],[],rt⟩ := rfl
  have s2 : at_ src rt 2 = .inr ⟨.code {env := [],result := some .tobject}
      (.let ⟨y,`y,tobject,.lit (.nat 0)⟩ (.return y)),[.cache `zero],rt⟩ := by
    rw [at_succ s1]
    simp only [Spec.step,Spec.advance,Spec.invoke,found,kind,eager,ty,binds,miss,Spec.need,Spec.ensure,Bind.bind,Except.bind]
    rfl
  have s3 : at_ src rt 3 = .inr ⟨.code {env := [(y,tag 0)],result := some .tobject} (.return y),[.cache `zero],rt⟩ := by
    rw [at_succ s2]; rfl
  have s4 : at_ src rt 4 = .inr ⟨.ret (tag 0) .owned,[.cache `zero],rt⟩ := by
    have same : (y == y) = true := (@beq_self_eq_true _ _ CoreBodies.fvarId_lawfulBEq.toReflBEq y)
    rw [at_succ s3]
    simp only [Spec.step,Spec.advance,Spec.runCode,Spec.Scope.get,List.lookup,same,Spec.need,Bind.bind,Except.bind]
    rfl
  have keep : Spec.persistAt rt.heap.size rt.heap (tag 0) = .ok rt.heap := by
    cases rt.heap.size <;> simp [Spec.persistAt,tag]
  have whole : Spec.deepLive rt.heap.size rt.heap (tag 0) = true := by simp [Spec.deepLive,tag]
  refine ⟨s1,s2,s3,s4,?_⟩
  rw [at_succ s4]
  simp only [Spec.step,Spec.advance,Spec.cache,Spec.ensure,whole,keep,↓reduceIte,Bind.bind,Except.bind]; rfl

/-- `zero` returns 0 from every runtime in which it is not cached yet. -/
theorem zero_run (src) {rt : Spec.Runtime .bits32} (miss : rt.globals.lookup `zero = none) :
    at_ src rt 5 = .inr ⟨.ret (tag 0) .owned,[],{ rt with globals := (`zero,tag 0) :: rt.globals }⟩ :=
  (zero_states src miss).2.2.2.2

theorem zero_result {src} {rt : Spec.Runtime .bits32} (miss : rt.globals.lookup `zero = none) {b}
    (beh : SourceBehaves constMod pol src `zero ⟨#[],[],rt⟩ b) :
    b = .terminates #[] rt.world
      ⟨{ rt with globals := (`zero,tag 0) :: rt.globals },tag 0,.owned,[]⟩ := by
  have other : SourceBehaves constMod pol src `zero ⟨#[],[],rt⟩ (.terminates #[] rt.world
      ⟨{ rt with globals := (`zero,tag 0) :: rt.globals },tag 0,.owned,[]⟩) := by
    have t := beh.1; dsimp only at t
    have last : Spec.step constMod pol src ⟨.ret (tag 0) .owned,[],{ rt with globals := (`zero,tag 0) :: rt.globals }⟩ =
        .inl (.terminates #[] rt.world (.tagged 0)) := by
      have obs : Spec.observe rt.heap (tag 0) = .ok (.tagged 0) := by
        simp [Spec.observe,Spec.observeAt,tag]
      have whole : Spec.deepLive rt.heap.size rt.heap (tag 0) = true := by simp [Spec.deepLive,tag]
      simp only [Spec.step,Spec.advance,Spec.ensure,whole,obs,t,↓reduceIte,Bind.bind,Except.bind]; rfl
    exact ⟨beh.1,.terminates #[] rt.world (.tagged 0),.finite (n := 6) ((at_succ (zero_run src miss)).trans last),
      5,_,_,_,zero_run src miss,last,by simp [Spec.publicTrace]⟩
  obtain ⟨c,_,uniq⟩ := sourceBehaves_unique constMod pol src `zero ⟨#[],[],rt⟩ beh.1
  exact (uniq _ beh).symm.trans (uniq _ other)

/-- A cache that holds 1 for `zero` is not legal. -/
theorem stale_rejected {src} {h : Spec.Heap .bits32} : ¬ Genuine constMod src h `zero (tag 1) := by
  rintro ⟨miss,_,_,run,same⟩
  have := zero_result miss run
  simp only [Behavior.terminates.injEq] at this
  obtain ⟨_,_,rfl⟩ := this
  cases same

theorem args0 (m : Spec.Module) (f : Name) (b) :
    Spec.Roots.arguments {owned := b} m f (#[] : Array V) = {owned := b} := by
  simp [Spec.Roots.arguments]; split <;> rfl

theorem empty_owned (m : Spec.Module) : Spec.Ownership m ({} : Spec.Runtime .bits32) {} Spec.noSlots := by
  refine ⟨by simp,by simp,by simp,?_,by simp [Spec.noSlots],⟨fun _ => 0,?_⟩⟩
  · intro l c e; simp at e
  · intro l c j v ch e; simp at e

/-- A correct cache is accepted. -/
theorem genuine_accepted {src} : Genuine constMod src #[] `zero (tag 0) := by
  obtain ⟨b,beh,_⟩ := sourceBehaves_unique constMod pol src `zero ⟨#[],[],{}⟩ rfl
  have e := zero_result (rt := {}) rfl beh
  subst e
  exact .run (rt := {}) (roots := {}) rfl ⟨_,empty_owned _⟩ (by simp) beh (.tagged _ _ _)

/-! ## Results -/

/-- Host and result hold two shares of cell 0, but the count is 1. -/
def short : Spec.Heap .bits32 := #[{object := .ctor ⟨7,#[],#[],#[]⟩, rc := 1}]

theorem undercount_rejected {m : Spec.Module} {src H} {mem addr}
    (only : ∀ h am, H h mem am → h = short ∧ ∀ i, am i = some addr → i = 0) (s : SourceResult)
    (own : s.mode = .owned) :
    ¬ ResultRel m src H ⟨⟨⟨mem,[]⟩,.word32 addr⟩,[addr]⟩ s ∨ ∃ l, s.returned ≠ .object (.heap l) := by
  by_cases ptr : ∃ l, s.returned = .object (.heap l)
  · obtain ⟨l,ptr⟩ := ptr
    left; rintro ⟨rt,v,base,am,st,vr,_,_,ok,_,same,_⟩
    obtain ⟨eq,zero⟩ := only _ _ st.heap
    rw [ptr] at same
    cases same with
    | @heap i j =>
    have hj : j = 0 := by cases vr with | heap _ _ h _ => exact zero _ h
    subst hj
    obtain ⟨len,hb⟩ := st.host
    match base, len with
    | [k], _ =>
      have hk : k = 0 := zero _ (hb 0 (by simp) (by simp)).1
      subst hk
      have c := (ok.heap.coherent 0 _ (by rw [eq]; rfl) rfl).2
      rw [own] at c
      rcases c with ⟨h,_⟩ | ⟨_,h,_⟩ | ⟨_,_,_,_,h⟩
      · cases h
      · cases h
      · change 1 = 2 + _ at h; omega
  · exact .inr ⟨0,fun h => ptr ⟨0,h⟩⟩

/-- Two closures with different captures are not the same result. -/
theorem captures_visible (f : Name) (n : Nat) :
    ¬ Same #[{object := .closure f n #[tag 1]}] #[{object := .closure f n #[tag 2]}]
      (.object (.heap 0)) (.object (.heap 0)) := by
  intro h
  cases h with
  | heap a b _ _ _ all =>
    simp at a b; subst a; subst b
    cases all 0 (tag 1) (tag 2) rfl rfl

/-! ## Hosts -/

/-- A host that always reports exhaustion gives no excuse when the source call
succeeds within the remaining address space. -/
theorem starving_not_frugal {m H src} {req : Spec.Request .bits32} {h mem am xs v h' w' r}
    (wf : req.wellFormed m) (typed : req.typed h = true) (live : LiveArgs h req.args) (hr : H h mem am) (ar : TraceRel (SpecValueRel am) xs req.args)
    (ok : src req h 0 = .ok v h' w' r)
    (room : mem.heapCursor + heapBytes h' + requestBytes h req ≤ wordModulus + heapBytes h)
    (e : ExhaustionWitness) :
    ¬ Frugal m H src (fun _ _ _ _ => .exhausted e) :=
  fun f => (f req h mem am xs 0 wf typed live hr ar).1 v h' w' r ok room e rfl

/-- An empty array costs the same for every capacity. The request pays for the
slots that it reserves, also when the capacity is a heap number. -/
theorem capacity_charged :
    reservedBytes ``Array.mkEmpty #[.erased, .tagged 1000] = 4000 ∧
    reservedBytes ``Array.emptyWithCapacity #[.erased, .natural (2 ^ 31)] = 2 ^ 33 ∧
    reservedBytes ``ByteArray.emptyWithCapacity #[.tagged 1000] = 2000 ∧
    wordModulus ≤ reservedBytes ``ByteArray.emptyWithCapacity #[.natural (2 ^ 31)] ∧
    reservedBytes ``Array.push #[.erased, .array [], .tagged 1000] = 0 := by decide

/-- The charge covers the block that the emitted code allocates for `cap` slots. -/
theorem reserved_covers (cap : Nat) :
    residentArrayAllocationBytes cap ≤ objectBytes (.array #[]) + 4 * cap := by
  simp only [residentArrayAllocationBytes, align8, objectBytes, headerBytes, target, Array.size_empty]; omega

/-- It also covers doubling: up to `2 * n` slots for `n` elements. -/
theorem doubled_covers (xs : Array (Spec.Value .bits32)) {cap : Nat} (le : cap ≤ 2 * xs.size) :
    residentArrayAllocationBytes cap ≤ objectBytes (.array xs) := by
  simp only [residentArrayAllocationBytes, align8, objectBytes, headerBytes, target]; omega

/-- The same for strings. The emitted code reserves at most twice the length, or
20 bytes for a decimal number. -/
theorem string_covers (s : String) {cap : Nat} (le : cap ≤ 2 * s.utf8ByteSize ∨ cap ≤ 20) :
    align8 (headerBytes + cap) ≤ objectBytes (.string s) := by
  simp only [align8, objectBytes, headerBytes]; omega

def refuse : Primitives where
  meaning _ _ _ := .refuse ""
  admissible m := ⟨by simp,fun _ _ _ _ _ _ _ _ => rfl⟩
  pure _ _ _ := fun _ _ _ _ _ => rfl
def refusing : TargetOracle := fun _ _ _ _ => .refuse ""

theorem refusing_hosts (m H) : Hosts m refuse H refuse.meaning refusing :=
  ⟨refuse.admissible m,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
theorem refusing_frugal (m H) : Frugal m H refuse.meaning refusing := by
  intro _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun _ _ _ _ no => (nomatch no), fun _ _ _ _ _ _ _ _ no => (nomatch no)⟩

/-! ## `Correct` has consequences -/

variable {backend : TargetBackend .bits32}

theorem zero_legal {H : HeapRelation} {Abi} {M : Abi → Spec.Module → Name → Prop} {abi src slots}
    (a : M abi constMod `zero) (r : ∃ mem am, H #[] mem am) :
    LegalInput constMod `zero slots src H M abi ⟨#[],[],{}⟩ :=
  { abi := a, trace := rfl
    args := ⟨⟨constDecl,zero_found,.nil⟩,by intro i h; rw [args0] at h; cases h⟩
    owned := ⟨rfl,by
      show Spec.Ownership _ _ (Spec.Roots.arguments {owned := []} constMod `zero #[]) _
      rw [args0]; exact empty_owned _⟩
    caches := by intro g h; cases h
    entrySlot := .inl rfl
    representable := r }

theorem zero_small (src) : SmallRun constMod src `zero ⟨#[],[],{}⟩ := by
  obtain ⟨s1,s2,s3,s4,s5⟩ := zero_states src (rt := {}) rfl
  have stop : ∀ k, at_ src {} (k+6) = .inl (.terminates #[] 0 (.tagged 0)) := by
    intro k; induction k with
    | zero => exact (at_succ s5).trans rfl
    | succ k ih =>
      show Spec.atTime constMod pol src (start {}) (k+6+1) = _
      rw [Spec.atTime,show Spec.atTime constMod pol src (start {}) (k+6) = _ from ih]
  constructor
  · intro n t h
    change at_ src {} n = .inl (.goesWrong t) at h
    rcases n with _|_|_|_|_|_|n
    · cases h
    · cases s1.symm.trans h
    · cases s2.symm.trans h
    · cases s3.symm.trans h
    · cases s4.symm.trans h
    · cases s5.symm.trans h
    rw [stop] at h; cases h
  · intro n s h
    change at_ src {} n = .inr s at h
    rcases n with _|_|_|_|_|_|n
    · cases h; decide
    · cases s1.symm.trans h; decide
    · cases s2.symm.trans h; decide
    · cases s3.symm.trans h; decide
    · cases s4.symm.trans h; decide
    · cases s5.symm.trans h; decide
    rw [stop] at h; cases h

/-- Under every model that satisfies the laws, a correct compiler returns 0
for `zero`. No choice of ABI, heap relation or headroom avoids this. -/
theorem correct_zero (T : TargetModel backend) (ok : Correct T refuse) (acc : Accepted constMod `zero)
    {entries} (mem : `zero ∈ entries) (art : CompiledArtifact backend constMod.program entries `zero) :
    ∃ init r, T.Runs refusing art.artifact art.exportSymbol init (.terminates #[] 0 r) ∧
      r.returned = .word32 (Word32.encodeImmediate 0 (by decide)) := by
  have wf : Spec.checkModule .bits32 constMod := acc.start.1
  have lg : LegalInput constMod `zero (T.slots art.artifact) refuse.meaning (T.HeapRel art.artifact) T.AbiMatches art.abi ⟨#[],[],{}⟩ :=
    zero_legal (T.abi art wf) (T.represents (empty_owned constMod) (by decide) (by simp))
  have hosts := refusing_hosts constMod (T.HostRel art.artifact)
  obtain ⟨init,rel,fits⟩ := T.roomy art hosts (refusing_frugal _ _) lg (zero_small _)
  have pub : PublicImported constMod (T.imports art.artifact) := by
    intro d h a e; simp [constMod,Spec.Module.ofProgram] at h; subst h; cases e
  obtain ⟨ref,room,_⟩ := ok constMod `zero entries acc mem art pub _ _ hosts
  obtain ⟨b,run⟩ := ref.targetTotal _ _ lg rel
  obtain ⟨s,beh,r⟩ := ref.allRelatedRefine _ _ lg rel b run
  have e := zero_result (rt := {}) rfl beh
  subst e
  cases b with
  | terminates t w res =>
    obtain ⟨raw,hr,e⟩ := run
    cases raw <;> cases e
    obtain ⟨tr,rfl,rt,v,base,am,_,vr,_,_,_,_,same,_⟩ := r
    obtain rfl : _ = #[] := Array.eq_empty_of_size_eq_zero tr.1
    refine ⟨init,_,hr,?_⟩
    cases same; dsimp only at vr; generalize RawTargetResult.returned _ = c at vr ⊢; cases vr; rfl
  | exhausted t w e => exact (room _ _ lg rel fits t w e run).elim
  | _ => exact r.elim

/-! ## The laws are consistent -/

theorem slot_fits {l : Nat} (h : l ≤ 2 ^ 20) : 8 * (l + 1) < wordModulus := by
  have : wordModulus = 4294967296 := by decide
  omega

def slot (l : Spec.Location) : Option Word32 :=
  if h : l ≤ 2 ^ 20 then some ⟨8 * (l + 1),slot_fits h⟩ else none

theorem slot_mapped {h : Spec.Heap .bits32} {l} (size : h.size ≤ 2 ^ 20) (live : Spec.LiveAt h l) :
    ∃ addr, slot l = some addr ∧ addr.classify = .heap := by
  obtain ⟨c,e,_⟩ := live
  have := (Array.getElem?_eq_some_iff.1 e).1
  have le : l ≤ 2 ^ 20 := Nat.le_trans (Nat.le_of_lt this) size
  refine ⟨_,dite_eq_left le,?_⟩
  simp [Word32.classify,target]; omega

-- Five captures are the first case where four-byte fields plus sixteen
-- spare bytes underestimate the actual closure allocation.
example (f : Name) (xs : Array V) (len : xs.size = 5) :
    objectBytes (.closure f 5 xs) = 72 := by
  rw [objectBytes_closure f 5 xs (Array.replicate 5 .erased) (by simp [len])]
  rfl

theorem size_le (h : Spec.Heap .bits32) : h.size ≤ heapBytes h := by
  have grow (xs : List (Spec.HeapCell .bits32)) : ∀ n, n + xs.length ≤ xs.foldl (fun n c => n + objectBytes c.object) n := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      intro n
      have : 1 ≤ objectBytes c.object := by
        cases c.object <;> simp only [objectBytes, align8, headerBytes, captureSlotBytes] <;> omega
      have := ih (n + objectBytes c.object)
      simp only [List.length_cons,List.foldl_cons]; omega
  have := grow h.toList 0
  simpa [heapBytes] using this

/-- A model of a target that always goes wrong. It satisfies every law, so the
laws have a model, and `Correct` still rejects it (`wrong_target_rejected`). -/
def wrongTarget (backend : TargetBackend .bits32) : TargetModel backend where
  HeapRel _ h _ am := h.size ≤ 2 ^ 20 ∧ am = slot
  AbiMatches _ _ _ := True
  Runs _ _ _ _ b := b = .goesWrong #[]
  ValidCut _ _ _ _ _ _ _ := False
  FitsHeadroom _ _ _ _ _ _ _ := True
  imports _ := []
  slots _ := []
  closures _ := []
  mapped := by rintro _ h _ _ l ⟨size,rfl⟩ live; exact slot_mapped size live
  represents _ le _ := ⟨{},slot,Nat.le_trans (size_le _) le,rfl⟩
  abi _ _ := trivial
  total _ _ _ _ := ⟨_,rfl⟩
  deterministic a b := a.trans b.symm
  slotted _ run := nomatch run
  HostRel _ h _ am := h.size ≤ 2 ^ 20 ∧ am = slot
  roomy := by
    intro _ _ _ art _ _ _ _ _ _ ok _
    obtain ⟨init,rel⟩ := relatedStart_exists (H := fun h _ am => h.size ≤ 2 ^ 20 ∧ am = slot)
      (by rintro h _ _ l ⟨size,rfl⟩ live; exact slot_mapped size live) art _ ok
    exact ⟨init,rel,trivial⟩

theorem wrong_target_rejected (acc : Accepted constMod `zero) {entries} (mem : `zero ∈ entries)
    (art : CompiledArtifact backend constMod.program entries `zero) :
    ¬ Correct (wrongTarget backend) refuse := by
  intro ok
  obtain ⟨_,_,run,_⟩ := correct_zero _ ok acc mem art
  change Behavior.terminates _ _ _ = Behavior.goesWrong _ at run; cases run

/-! ## Binary artifact bytes-only execution invariance -/

/-- Any `TargetModel` for `binaryBackend` whose `Runs` relation factors through
`BinaryArtifact.bytes` satisfies `BytesOnlyRuns`: execution cannot depend on
the companion `linked` module or encoding proof. -/
theorem bytesOnlyRuns_of_factor {Export Abi : Type}
    {lookup : ByteArray → Name → Option (Export × Abi)}
    (T : TargetModel (binaryBackend lookup))
    (rawRuns : TargetOracle → ByteArray → Export → TargetInit → RawTargetBehavior → Prop)
    (hFactor : ∀ tgt art exp init beh,
      T.Runs tgt art exp init beh ↔ rawRuns tgt art.bytes exp init beh) :
    BytesOnlyRuns T := by
  intro tgt a b exp init beh hBytes _
  rw [hFactor tgt a exp init beh, hFactor tgt b exp init beh, hBytes]

theorem wrongTarget_binary_bytesOnly {Export Abi : Type}
    (lookup : ByteArray → Name → Option (Export × Abi)) :
    BytesOnlyRuns (wrongTarget (binaryBackend lookup)) :=
  bytesOnlyRuns_of_factor _ (fun _ _ _ _ b => b = .goesWrong #[]) (fun _ _ _ _ _ => Iff.rfl)

end Fir.Compiler.ContractProbes
