import FirBlueprint.Targets.TaggedCalls
import FirBlueprint.Targets.NatFragmentBodyReplay

/-! The same generated imports see all unsigned 32-bit payloads.
For signed operands, decode the high half as negative. -/

open private validationExternals from Fir.Validation.LCNF
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.TaggedCalls

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}
  {rt : RuntimeState} {env : Env} {impl : ExternalImpl} {a b : Nat}

def input (n : Nat) : Value := .object (.tagged (UInt64.ofNat n))

def inputs (a b : Nat) : Env := bind (bind [] x (input a)) y (input b)

def request (test : Test) (a b : Nat) :=
  declarationExternalRequest (foreign test) (operands test (input a) (input b))

def result (test : Test) (a b : Nat) : PureExternalResultShape :=
  match test with
  | .plus => .natural (a+b)
  | .cast => Rooted.signedShape (.ofNat a)
  | .neg => Rooted.signedShape (-Signed.signed a)
  | .add => Rooted.signedShape (Signed.signed a + Signed.signed b)
  | .sub => Rooted.signedShape (Signed.signed a - Signed.signed b)

def implementation (test : Test) : ExternalImpl :=
  match test with
  | .plus => NatFragment.Provider.addOnly
  | _ => Signed.source

def handler (test : Test) : ConcreteExternalImpl :=
  match test with
  | .plus => NatFragment.Provider.handler
  | _ => Signed.provider

theorem operands32 (rt : RuntimeState) (bound : a ≤ 4294967295) :
    NatArgument rt (input a) a ∧ Signed.Argument rt (input a) (Signed.signed a) := by
  have eq : (UInt64.ofNat a).toNat = a := by simp; omega
  have tag := NatArgument.tagged (before := rt) (UInt64.ofNat a)
  have int := Signed.Argument.tag (rt := rt) (UInt64.ofNat a) (by rwa [eq])
  rw [eq] at tag int
  exact ⟨tag, int⟩

theorem response (test : Test) (rt : RuntimeState) (left : a ≤ 4294967295)
    (right : b ≤ 4294967295) :
    let r := request test a b
    let shape := result test a b
    shape.resultKind = .tobject ∧
    (implementation test).call r rt = .ok (shape.response rt) ∧
    validationExternals.call r rt = .ok (shape.response rt) := by
  obtain ⟨n, i⟩ := operands32 rt left
  obtain ⟨m, j⟩ := operands32 rt right
  have signed {t : Test} {op : Signed.Op} {z : Int}
      (impl : implementation t = Signed.source) (name : (request t a b).name = op.name)
      (shape : result t a b = Rooted.signedShape z)
      (input : Signed.Inputs rt op (request t a b).args.toList z) :
      let r := request t a b
      let shape := result t a b
      shape.resultKind = .tobject ∧
      (implementation t).call r rt = .ok (shape.response rt) ∧
      validationExternals.call r rt = .ok (shape.response rt) := by
    obtain ⟨kind, repr, _⟩ := Rooted.signedShape_eq z rt
    simp only [impl, shape, kind, repr, true_and]
    exact ⟨Signed.source_iff.mpr ⟨op,name,z,input,rfl⟩,
      (Signed.validation_iff name).mpr ⟨z,input,rfl⟩⟩
  cases test with
  | plus =>
    have h : NatAddInputs (request .plus a b) rt a b := ⟨rfl,_,_,rfl,n,m⟩
    exact ⟨rfl, NatFragment.Provider.addition h, (validation_natAdd h).1⟩
  | cast => exact signed (t := .cast) (op := .ofNat) rfl rfl rfl (.ofNat n)
  | neg => exact signed (t := .neg) (op := .neg) rfl rfl rfl (.neg i)
  | add => exact signed (t := .add) (op := .add) rfl rfl rfl (.add i j)
  | sub => exact signed (t := .sub) (op := .sub) rfl rfl rfl (.sub i j)

def final (test : Test) (a b : Nat) (rt : RuntimeState) :=
  semanticExternalRuntimeAfter (request test a b) rt ((result test a b).response rt)

theorem site (programEq : ctx.program = program test) (localEq : ctx.localKinds = bindings)
    (kind : (result test a b).resultKind = .tobject)
    (called : impl.call (request test a b) rt = .ok ((result test a b).response rt)) :
    ∃ call : ExternalCallShape ctx impl rt (inputs a b) (binder test) (final test a b rt)
      ((result test a b).response rt).value,
      call.resultKind = (result test a b).resultKind ∧
      call.response = (result test a b).response rt ∧ call.parameterKinds ≠ call.argumentKinds := by
  obtain ⟨raw, compiled, written⟩ := compiledArgs programEq localEq
  obtain ⟨refines, ne, sig⟩ := strict test
  have found : ctx.program.findDecl? (symbol test) = some (foreign test) := by
    rw [programEq]
    cases test <;> rfl
  have values : evalArgs (inputs a b) (args test) = .ok (operands test (input a) (input b)) := by
    cases test <;> cbv
  exact ⟨⟨symbol test, args test, gets test, gets test, kinds test .tagged, kinds test .tobject,
    refines, _, foreign test, .tobject, _, rfl, by cases test <;> rfl, found, ⟨_,rfl⟩,
    (signature test).2.2.2, raw, compiled, values, sig, written, called, rfl, rfl⟩, kind.symm, rfl, ne⟩

/-! Exact arithmetic answer and physical result price for every
pair of 32-bit input payloads. -/

def answer (test : Test) (a b : Nat) : Int :=
  match test with
  | .plus => ↑(a + b)
  | .cast => ↑a
  | .neg => -Signed.signed a
  | .add => Signed.signed a + Signed.signed b
  | .sub => Signed.signed a - Signed.signed b

def price (z : Int) := if 0 ≤ z ∧ z ≤ 2147483647 then 0 else 40

theorem range (ha : a ≤ 4294967295) :
    -2147483648 ≤ Signed.signed a ∧ Signed.signed a ≤ 2147483647 := by
  unfold Signed.signed
  split
  · rw [show Int.ofNat a = (a:Int) from rfl]; omega
  · omega

theorem oneLimb (test : Test) (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    integerAllocationBytes (answer test a b) = 40 := by
  have x := range ha
  have y := range hb
  have size : integerMagnitude (answer test a b) < UInt64.size := by
    have le : -4294967296 ≤ answer test a b ∧ answer test a b ≤ 8589934590 := by
      cases test <;> simp [answer] <;> omega
    generalize answer test a b = z at *
    cases z with
    | ofNat n =>
      rw [show Int.ofNat n = (n:Int) from rfl] at le
      simp [integerMagnitude, UInt64.size]; omega
    | negSucc n => simp [integerMagnitude, UInt64.size]; omega
  rw [integerAllocationBytes, naturalLimbs, dite_eq_left size, List.length_cons, List.length_nil]
  rfl

theorem charge (test : Test) (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    (result test a b).cost = price (answer test a b) := by
  by_cases plus : test = .plus
  · subst test
    have tagged : a + b ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
    change naturalAllocationBytes (a + b) = price (↑(a+b))
    rw [naturalAllocationBytes, ite_eq_left tagged, price]
    unfold maxImmediatePayload
    by_cases small : a + b ≤ 2147483647
    · rw [ite_eq_left small, ite_eq_left (by omega)]
    · rw [ite_eq_right small, ite_eq_right (by omega)]
      rfl
  · have eq : result test a b = Rooted.signedShape (answer test a b) := by
      cases test <;> first | rfl | contradiction
    rw [eq, (Rooted.signedShape_eq _ {}).2.2, Signed.price, oneLimb test ha hb, price, ite_self]

theorem enough (test : Test) (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    heapBase + (naturalAllocationBytes a + naturalAllocationBytes b + price (answer test a b)) ≤
      wordModulus := by
  have small {n : Nat} (h : n ≤ 4294967295) : naturalAllocationBytes n ≤ 40 := by
    have le : n ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
    rw [naturalAllocationBytes, ite_eq_left le]
    split <;> decide
  have := small ha
  have := small hb
  unfold heapBase wordModulus price
  split <;> omega

/-! Strict argument refinement separates the paid path from the existing admission rule. -/

def output (test : Test) (a b : Nat) (rt : RuntimeState) :=
  ((result test a b).response rt).value

def expected (test : Test) (a b : Nat) (rt : RuntimeState) :=
  ReturnedObservation (final test a b rt) (output test a b rt)

theorem path (p : ctx.program = program test) (localEq : ctx.localKinds = bindings)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (called : impl.call (request test a b) rt = .ok ((result test a b).response rt)) :
    Rooted.PaidBody ctx impl .tobject rt (inputs a b) (code test)
      (final test a b rt) (output test a b rt) 4 (price (answer test a b)) ∧
    ∀ tail after val cost, ¬ PureExternalSupported ctx impl rt (inputs a b)
      (binder test) tail after val cost := by
  have kind := (response test rt ha hb).1
  obtain ⟨call,resultKind,resp,strict⟩ := site p localEq kind called
  refine ⟨?_, fun _ _ _ _ accepted => strict (Rooted.rows call accepted)⟩
  rw [← charge test ha hb]
  exact .call call (result test a b) resultKind resp
    (.ret (by simp [lookup, Fir.LeanIR.Impure.bind,binder]) call.resultCompiled
      (by rw [resultKind,kind]; rfl) (Rooted.object rt kind))

theorem included (test : Test) : ExternalReplay.Included (implementation test) validationExternals := by
  have signed : ExternalReplay.Included Signed.source validationExternals := by
    intro req rt resp called
    obtain ⟨op,name,z,input,res⟩ := Signed.source_iff.mp called
    exact (Signed.validation_iff name).mpr ⟨z,input,res⟩
  cases test with
  | plus => exact NatFragment.Body.included NatFragment.Provider.implements
  | _ => exact signed

theorem named (p : ctx.program = program test)
    (runs : ∀ fuel obs, run fuel (implementation test)
      (sourceCodeState ctx rt (inputs a b) (code test)) = .done obs ↔
      5 ≤ fuel ∧ obs = expected test a b rt) (fuel : Nat) (obs : Observation) :
    runProgram fuel validationExternals (program test) name #[input a,input b] rt = .done obs ↔
      6 ≤ fuel ∧ obs = expected test a b rt := by
  have start : executeStep validationExternals
      (initialState (program test) name #[input a,input b] rt) =
      .next (sourceCodeState ctx rt (inputs a b) (code test)) := by
    simp only [sourceCodeState,p]
    rfl
  have ok := run_done_sound _ _ _ _ ((runs 5 _).mpr ⟨le_rfl,rfl⟩)
  cases fuel with
  | zero => simp [runProgram,run]
  | succ n =>
    have same := ((included test).replay ok
      (show (expected test a b rt).outcome = .returned (output test a b rt) from rfl) localCharge? n).1
    simp only [runProgram, run, start, ← same, runs, Nat.succ_le_succ_iff]

end FirBlueprint.Targets.TaggedCalls
