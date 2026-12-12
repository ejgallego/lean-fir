import FirBlueprint.Targets.MixedArithmetic

/-! Retain a decoded signed argument across later heap allocations and trace extensions. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.MixedArithmetic

variable {a b : Nat} {rt : RuntimeState}

def issue (rt : RuntimeState) (test : Test) (args : Array Value) (shape : PureExternalResultShape) :
    NumericBody.Result :=
  let response := shape.response rt
  ⟨semanticExternalRuntimeAfter (declarationExternalRequest (foreign test) args) rt response,
    response.value,shape.cost⟩

def issueInt (rt : RuntimeState) (test : Test) (args : Array Value) (z : Int) :=
  issue rt test args (Rooted.signedShape z)

variable {op : Test} {vs : Array Value}

theorem int_eq (rt : RuntimeState) (op : Test) (vs : Array Value) (z : Int) :
    issueInt rt op vs z =
      ⟨semanticExternalRuntimeAfter (declarationExternalRequest (foreign op) vs)
        rt (Signed.response rt z), (Signed.response rt z).value, Signed.bytes z⟩ := by
  simp only [issueInt,issue,(Rooted.signedShape_eq z rt).2.1,(Rooted.signedShape_eq z rt).2.2]

theorem readable (rt : RuntimeState) (op : Test) (vs : Array Value) (z : Int) :
    Signed.Argument (issueInt rt op vs z).runtime (issueInt rt op vs z).value z := by
  rw [int_eq]
  exact Signed.reusable _ _ _

theorem survives (below : NatFragment.Below rt) (op : Test) (vs : Array Value) (z : Int) :
    NatFragment.Below (issueInt rt op vs z).runtime ∧
    ∀ {v i}, Signed.Argument rt v i → Signed.Argument (issueInt rt op vs z).runtime v i := by
  rw [int_eq]
  cases h : Signed.tag? z with
  | some n =>
    rw [Signed.tagged rt h]
    refine ⟨below,?_⟩
    intro v i arg
    cases arg with
    | tag tag small => exact .tag tag small
    | heap loc cell i live obj => exact .heap loc cell i live obj
  | none =>
    rw [Signed.response,h]
    constructor
    · intro l cell found
      change findCell? ((rt.nextLocation,semanticIntegerCell z)::rt.heap) l = _ at found
      change l < rt.nextLocation + 1
      by_cases eq : rt.nextLocation = l
      · rw [← eq]; exact Nat.lt_succ_self _
      · have old : findCell? rt.heap l = some cell := by simp_all [findCell?]
        exact Nat.lt_succ_of_lt (below _ _ old)
    · intro v i arg
      cases arg with
      | tag tag small => exact .tag tag small
      | heap loc cell i live obj =>
        have found : findCell? rt.heap loc = some cell := by
          cases lookup : findCell? rt.heap loc with
          | none => simp [getLiveCell,lookup] at live
          | some c =>
            cases e : c.live <;> simp [getLiveCell,lookup,e] at live
            subst c
            rfl
        have prior := below _ _ found
        refine .heap loc cell i ?_ obj
        simpa [getLiveCell,semanticExternalRuntimeAfter,semanticIntegerExternalResponse,
          semanticIntegerResult,findCell?,show rt.nextLocation ≠ loc from Ne.symm (Nat.ne_of_lt prior)] using live

/-! Calculate the predictor without reducing the generated module or unfolding live heaps. -/

variable {id u v : FVarId} {env : Env} {ans : Answer}

theorem computed
    (args : evalArgs env (operands op (.fvar u) (.fvar v)) = .ok vs)
    (h : compute? rt (declarationExternalRequest (foreign op) vs) = some ans) :
    one? prog rt env (step id op u v) = some (issue rt op vs ans.shape) := by
  have found : prog.findDecl? (symbol op) = some (foreign op) := by cases op <;> rfl
  simp [one?,step,found,args,h,Except.toOption,issue]

theorem uncons {tail : LCNF.Code .impure} {first rest : NumericBody.Result}
    (made : one? prog rt env (step id op u v) = some first)
    (later : predict? prog first.runtime (bind env id first.value) tail = some rest) :
    predict? prog rt env (.let (step id op u v) tail) = some (rest.pay first.bytes) := by
  simp [predict?,made,step] at *
  simp [later]

def s1 (a b : Nat) := issue {} .plus #[input a,input b] (.natural (a+b))
def s2 (a b : Nat) := issueInt (s1 a b).runtime .cast #[(s1 a b).value] (↑(a+b))
def s3 (a b : Nat) := issueInt (s2 a b).runtime .neg #[(s2 a b).value] (-↑(a+b))
def s4 (a b : Nat) := issueInt (s3 a b).runtime .sub #[(s3 a b).value,(s2 a b).value]
    (-↑(a+b) - ↑(a+b))
def s5 (a b : Nat) := issueInt (s4 a b).runtime .add #[(s4 a b).value,(s2 a b).value]
    (-↑(a+b))

def e1 (a b : Nat) := bind (inputs a b) total (s1 a b).value
def e2 (a b : Nat) := bind (e1 a b) pos (s2 a b).value
def e3 (a b : Nat) := bind (e2 a b) neg (s3 a b).value
def e4 (a b : Nat) := bind (e3 a b) twice (s4 a b).value

theorem keep (a b : Nat) :
    Signed.Argument (s3 a b).runtime (s2 a b).value ↑(a+b) ∧
    Signed.Argument (s4 a b).runtime (s2 a b).value ↑(a+b) := by
  have empty : NatFragment.Below {} := by intro l c h; contradiction
  have old : NatFragment.Below (s1 a b).runtime := empty.after (a+b)
  have next : NatFragment.Below (s2 a b).runtime := (survives old _ _ _).1
  have r : Signed.Argument (s2 a b).runtime (s2 a b).value ↑(a+b) := readable _ _ _ _
  have ext := survives next .neg #[(s2 a b).value] (-↑(a+b))
  exact ⟨ext.2 r,(survives ext.1 _ _ _).2 (ext.2 r)⟩

theorem readBack (env : Env) (p n d : Value) :
    evalArgs (bind (bind env pos p) neg n) (operands .sub (.fvar neg) (.fvar pos)) = .ok #[n,p] ∧
    evalArgs (bind (bind (bind env pos p) neg n) twice d)
      (operands .add (.fvar twice) (.fvar pos)) = .ok #[d,p] := by cbv

theorem readOne (env : Env) (v : Value) :
    evalArgs (bind env total v) (operands .cast (.fvar total) (.fvar total)) = .ok #[v] ∧
    evalArgs (bind env pos v) (operands .neg (.fvar pos) (.fvar pos)) = .ok #[v] := by cbv

theorem calls (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    one? prog {} (inputs a b) (step total .plus x y) = some (s1 a b) ∧
    one? prog (s1 a b).runtime (e1 a b) (step pos .cast total total) = some (s2 a b) ∧
    one? prog (s2 a b).runtime (e2 a b) (step neg .neg pos pos) = some (s3 a b) ∧
    one? prog (s3 a b).runtime (e3 a b) (step twice .sub neg pos) = some (s4 a b) ∧
    one? prog (s4 a b).runtime (e4 a b) (step out .add twice pos) = some (s5 a b) := by
  have nat : NatArgument (s1 a b).runtime (s1 a b).value (a+b) :=
    NatFragment.NatArgument.transportHeap (NatFragment.literalNatArgument {} (a+b)) rfl
  obtain ⟨left,right⟩ := keep a b
  have pair := readBack (e1 a b) (s2 a b).value (s3 a b).value (s4 a b).value
  have init : evalArgs (inputs a b) (operands .plus (.fvar x) (.fvar y)) =
      .ok #[input a,input b] := by cbv
  refine ⟨computed (ans := .natural (a+b)) init ?_,
    computed (ans := .integer ↑(a+b)) (readOne (inputs a b) (s1 a b).value).1 ?_,
    computed (ans := .integer (-↑(a+b))) (readOne (e1 a b) (s2 a b).value).2 ?_,
    computed (ans := .integer (-↑(a+b)-↑(a+b))) pair.1 ?_,
    computed (ans := .integer (-↑(a+b))) pair.2 ?_⟩
  · exact ExternalSite.add ⟨rfl,_,_,rfl,(operands32 _ ha).1,(operands32 _ hb).1⟩
  · exact signed (op := .ofNat) rfl (.ofNat nat)
  · exact signed (op := .neg) rfl (.neg (readable _ _ _ _))
  · exact signed (op := .sub) rfl (.sub (readable _ _ _ _) left)
  · have last : Signed.Argument (s4 a b).runtime (s4 a b).value (-↑(a+b)-↑(a+b)) :=
      readable _ _ _ _
    have sum := Signed.Inputs.add last right
    rw [sub_add_cancel] at sum
    exact signed (op := .add) rfl sum

/-! Count transient results as well as the final one. The two positive terms promote together. -/

def cost (z : Nat) := if z = 0 then 0 else if z ≤ 2147483647 then 120 else 200

theorem bounded {i : Int} (lo : -17179869180 ≤ i) (hi : i ≤ 8589934590) :
    Signed.bytes i = price i := by
  have size : integerMagnitude i < UInt64.size := by
    cases i with
    | ofNat n =>
      rw [show Int.ofNat n = (n:Int) from rfl] at hi
      simp [integerMagnitude, UInt64.size]; omega
    | negSucc n => simp [integerMagnitude, UInt64.size]; omega
  rw [Signed.price, integerAllocationBytes, naturalLimbs, dite_eq_left size,
    List.length_cons, List.length_nil, price]
  split_ifs <;> rfl

theorem totalCost (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    (s1 a b).bytes + ((s2 a b).bytes + ((s3 a b).bytes + ((s4 a b).bytes + (s5 a b).bytes))) =
    cost (a+b) := by
  have first : (s1 a b).bytes = price (↑(a+b)) := charge .plus ha hb
  have atInt (rt : RuntimeState) (test : Test) (args : Array Value) (z : Int) :
      (issueInt rt test args z).bytes = Signed.bytes z := by rw [int_eq]
  rw [first,s2,atInt,s3,atInt,s4,atInt,s5,atInt,bounded (by omega) (by omega),
    bounded (by omega) (by omega),bounded (by omega) (by omega)]
  unfold price cost
  split_ifs <;> omega

def prediction (a b : Nat) : NumericBody.Result :=
  ⟨(s5 a b).runtime,(s5 a b).value,cost (a+b)⟩

theorem calculated (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    predict? prog {} (inputs a b) body = some (prediction a b) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := calls ha hb
  have finish : predict? prog (s5 a b).runtime (bind (e4 a b) out (s5 a b).value) (.return out) =
      some ⟨(s5 a b).runtime,(s5 a b).value,0⟩ := by
    simp [predict?,lookup,Fir.LeanIR.Impure.bind]
  have result := uncons h1 (uncons h2 (uncons h3 (uncons h4 (uncons h5 finish))))
  simpa only [body,a2,a3,a4,a5,prediction,NumericBody.Result.pay,Nat.add_zero,
    totalCost ha hb] using result

theorem value (a b : Nat) :
    Signed.Argument (prediction a b).runtime (prediction a b).value (-↑(a+b)) :=
  readable _ _ _ _

/-! Every recorded value remains readable in the final heap, including both negative intermediates. -/

theorem retained (a b : Nat) :
    Signed.Argument (prediction a b).runtime (s2 a b).value ↑(a+b) ∧
    Signed.Argument (prediction a b).runtime (s3 a b).value (-↑(a+b)) ∧
    Signed.Argument (prediction a b).runtime (s4 a b).value (-↑(a+b) - ↑(a+b)) ∧
    Signed.Argument (prediction a b).runtime (s5 a b).value (-↑(a+b)) := by
  have empty : NatFragment.Below {} := by intro l c h; contradiction
  have old : NatFragment.Below (s1 a b).runtime := empty.after (a+b)
  have next : NatFragment.Below (s2 a b).runtime := (survives old _ _ _).1
  have mid : NatFragment.Below (s3 a b).runtime := (survives next _ _ _).1
  have diff := survives mid .sub #[(s3 a b).value,(s2 a b).value] (-↑(a+b)-↑(a+b))
  have last := survives diff.1 .add #[(s4 a b).value,(s2 a b).value] (-↑(a+b))
  exact ⟨last.2 (keep a b).2, last.2 (diff.2 (readable _ _ _ _)),
    last.2 (readable _ _ _ _),value a b⟩

def events (a b : Nat) : Array ExternalEvent :=
  #[⟨``Nat.add,#[input a,input b],(s1 a b).value⟩,
    ⟨``Int.ofNat,#[(s1 a b).value],(s2 a b).value⟩,
    ⟨``Int.neg,#[(s2 a b).value],(s3 a b).value⟩,
    ⟨``Int.sub,#[(s3 a b).value,(s2 a b).value],(s4 a b).value⟩,
    ⟨``Int.add,#[(s4 a b).value,(s2 a b).value],(s5 a b).value⟩]

theorem trace (a b : Nat) : (prediction a b).runtime.trace = events a b := rfl

def count (z : Nat) : Nat :=
  if z ≤ 1073741824 then 0 else if z ≤ 2147483647 then 1 else if z = 2147483648 then 2 else 4

theorem cursor (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    (prediction a b).runtime.nextLocation = count (a+b) := by
  have nat : (s1 a b).runtime.nextLocation = 0 := by
    have le : a+b ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
    change (literal {} (.nat (a+b))).1.nextLocation = 0
    rw [literal,ite_eq_left le]
  have step (rt : RuntimeState) (test : Test) (args : Array Value) (z : Int) :
      (issueInt rt test args z).runtime.nextLocation = rt.nextLocation +
        (if -2147483648 ≤ z ∧ z ≤ 2147483647 then 0 else 1) := by
    rw [int_eq]
    cases h : Signed.tag? z with
    | none =>
      have bad := Signed.none_iff.mp h
      unfold Signed.small at bad
      rw [ite_eq_right bad,Signed.response,h]
      rfl
    | some n =>
      have ok : Signed.small z := by
        by_contra bad
        rw [Signed.none_iff.mpr bad] at h; contradiction
      unfold Signed.small at ok
      rw [Signed.tagged rt h,ite_eq_left ok]
      rfl
  change (s5 a b).runtime.nextLocation = _
  rw [s5,step,s4,step,s3,step,s2,step,nat]
  unfold count
  split_ifs <;> first | rfl | omega

end FirBlueprint.Targets.MixedArithmetic
