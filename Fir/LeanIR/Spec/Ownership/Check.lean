module

public import Fir.LeanIR.Spec.Ownership.Body
public import Fir.LeanIR.Spec.Ownership.Report
import Fir.LeanIR.CoreBodies

/-! Total, proof-producing ownership checker for Final Impure LCNF.
The structural module check and the ownership analysis are separate
obligations. Every successful path constructs a proof. Compilation erases
the proof fields. Failure names the first unsupported or unsafe operation. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler

-- Lean 4.37-rc2 requires the legacy do elaborator for these dependent binds.
set_option backward.do.legacy true

local instance : DecidableEq FVarId := fun x y => decidable_of_iff (x == y) beq_iff_eq

/-- The declaration of the panic report: `panicCore`, or an import of the same C function. -/
def checkReport (a : WordSize) (m : Module) (f : Name) (d : Decl) (attr : ExternAttrData) (t : ImpureType)
    (found : m.program.findDecl? f = some d) (kind : d.value = .extern attr)
    (result : ImpureType.ofExpr? d.type = some t) : CheckResult (Report a m f d attr t) := do
  let panics ← require (isPanicCore f attr = true) "import"
  let regular ← require ((m.metaOf f).initClass = .regular) "panicCore initializer"
  let mode ← require ((m.metaOf f).resultMode = .owned) "panicCore result"
  let free ← require (unconditioned a f (m.metaOf f).publicIO = true) "panicCore condition"
  let word ← require (isWord t = true) "panicCore type"
  let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
  match ps : d.params with
  | ⟨[p,i,x]⟩ =>
    let ⟨u,ty₂⟩ ← get (ImpureType.ofExpr? x.type) "panicCore message"
    let ty₀ ← require (ImpureType.ofExpr? p.type = some .erased) "panicCore type argument"
    let ty₁ ← require (ImpureType.ofExpr? i.type = some t) "panicCore default"
    let wm ← require (isWord u = true) "panicCore message"
    let lent ← require (i.borrow = true) "panicCore default"
    let own ← require (x.borrow = false) "panicCore message"
    return ⟨⟨found,kind,panics.down,regular.down,mode.down,free.down,result,word.down,unique.down,
      p,i,x,u,ps,ty₀.down,ty₁.down,ty₂,wm.down,lent.down,own.down⟩⟩
  | _ => throw "panicCore parameters"

/-- Check a body for a certificate with closures. The wider rules are tried
first without the representation of case scrutinees and then with it. A narrower
type can reject a body, so the first attempt keeps what it accepted. The last
attempt also binds constants with spare shares. -/
def runClosures (app wide lax : Bool) (a : WordSize) (m : Module) (names : List Name)
    (result : ImpureType) (Γ : Context) (k : Code) (Φ : Facts := []) :
    CheckResult (Checked (mode := ⟨true,app,wide,lax,false,false⟩) true a m names result [] none Φ Γ k) :=
  match runCodeCheck (mode := ⟨true,app,wide,lax,false,false⟩) true a m names result Γ k Φ with
  | .ok proof => .ok proof
  | .error why =>
    if wide then
      match runCodeCheck (mode := ⟨true,app,wide,lax,true,false⟩) true a m names result Γ k Φ with
      | .ok proof => .ok ⟨proof.down⟩
      | .error _ =>
        match runCodeCheck (mode := ⟨true,app,wide,lax,true,true⟩) true a m names result Γ k Φ with
        | .ok proof => .ok ⟨proof.down⟩
        | .error why => .error why
    else .error why

/-- A declaration body or import, assuming only the listed signatures. -/
def Good (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name) : Prop :=
  ∀ d t, m.program.findDecl? f = some d → ImpureType.ofExpr? d.type = some t →
    (d.params.isEmpty = true → ConstantBody m f) ∧
    ∀ R : Assumptions a tier, CallRules R m names → Enters R m f d.params t

def checkDecl (tier : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name) :
    CheckResult (Good tier a m names f) := do
  let ⟨d,found⟩ ← get (m.program.findDecl? f) "unknown callee"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "callee type"
  if empty : d.params.isEmpty then
    let soft ← require (tier = true) "nullary or initializer"
    let init ← require ((m.metaOf f).initClass = .simpleGround ∨
      (m.metaOf f).initClass = .closedLazy ∧ (m.metaOf f).eager = false) "initializer"
    match kind : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let proof ← runCodeCheck tier a m names t [] k
      return ⟨by
        intro d' t' found' ty'
        rw [found] at found'; cases found'
        rw [ty] at ty'; cases ty'
        refine ⟨fun _ => ⟨d,k,found,kind,init.down⟩,?_⟩
        intro R calls
        exact enterConstant soft.down found (by simpa [Array.isEmpty] using empty) ty kind
          (proof.down R calls) init.down⟩
  let reg ← require ((m.metaOf f).initClass = .regular) "nullary or initializer"
  let ne ← require (d.params.isEmpty = false) "nullary call"
  match kind : d.value with
  | .code k =>
    let proof ← runCodeCheck tier a m names t (parameters d.params.toList) k (paramFacts d.params.toList)
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R calls
      exact regular found reg.down ne.down ty kind (proof.down R calls)⟩
  | .extern attr =>
    if panics : isPanicCore f attr = true then
      let soft ← require (tier = true) "panicCore"
      let ok ← checkReport a m f d attr t found kind ty
      return ⟨by
        intro d' t' found' ty'
        rw [found] at found'; cases found'
        rw [ty] at ty'; cases ty'
        exact ⟨fun e => by rw [ne.down] at e; contradiction,fun R _ => reports soft.down ok.down⟩⟩
    else
    let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
    let value ← require ((t == .erased || t == .void) = false) "void import"
    let mode ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
    let free ← require ((tier || unconditioned a f (m.metaOf f).publicIO) = true) "typed primitive"
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R _
      exact foreign found reg.down ne.down ty kind unique.down (Bool.eq_false_iff.mpr panics) value.down mode.down free.down⟩

def checkAll (tier : Bool) (a : WordSize) (m : Module) (names : List Name) :
    (fs : List Name) → CheckResult (∀ f ∈ fs, Good tier a m names f)
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let here ← checkDecl tier a m names f
    let rest ← checkAll tier a m names fs
    return ⟨by
      intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact rest.down g mem⟩

/-! Finding the callees is not trusted: a missing name rejects the entry. -/
mutual
def callees : Code → List Name
  | .let d k => match d.value with
    | .fap f _ => f :: callees k
    | _ => callees k
  | .jp d k => callees d.value ++ callees k
  | .cases cs => armCallees cs.alts.toList
  | .inc (k:=k) .. | .dec (k:=k) .. | .oset (k:=k) .. | .uset (k:=k) .. |
    .sset (k:=k) .. | .setTag (k:=k) .. | .del (k:=k) .. => callees k
  | _ => []
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [Fir.LeanIR.CoreBodies.funDecl_value_mk] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega

def armCallees : List (LCNF.Alt .impure) → List Name
  | [] => []
  | alt :: rest => callees alt.getCode ++ armCallees rest
termination_by xs => sizeOf xs
decreasing_by all_goals first
  | omega
  | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; simp; omega)
end

def bodyCallees (m : Module) (f : Name) : List Name :=
  match m.program.findDecl? f with
  | some {value := .code k, ..} => callees k
  | _ => []

def reach (m : Module) : Nat → (todo seen : List Name) → List Name
  | 0, _, seen => seen
  | fuel+1, todo, seen =>
    let next := (todo.flatMap (bodyCallees m)).eraseDups.filter (!seen.contains ·)
    if next.isEmpty then seen else reach m fuel next (next ++ seen)

theorem callRules_of_good {tier : Bool} {names : List Name} {R : Assumptions a tier}
    (good : ∀ f ∈ names, Good tier a m names f)
    (calls : ∀ f d t, Listed m names f d t → Callable R m f d.params t) :
    CallRules R m names :=
  ⟨fun f d t p => ⟨calls f d t p,(good f p.1 d t p.2.1 p.2.2).1⟩,nofun⟩

theorem listed_rules {tier : Bool} {names : List Name} (good : ∀ f ∈ names, Good tier a m names f) {base : List Location} :
    Rules tier m (Ready (a := a) (Pending (tier := tier) (clo := false) (lax := false) (Listed m names) m) m base) base :=
  pending_rules fun f d t p => (good f p.1 d t p.2.1 p.2.2).2 _
    (callRules_of_good good fun _ _ _ => assumed)

/-- One invariant for the selected entry and everything it calls. -/
structure Certified (tier : Bool) (a : WordSize) (m : Module) (entry : Name) : Prop where
  init : m.initOrder = []
  target : ∃ d, ∃ R : Assumptions a tier,
    m.program.findDecl? entry = some d ∧ Target R m entry d.params ∧
    ∀ base, Rules tier m (Ready R m base) base

def certify (tier : Bool) (a : WordSize) (m : Module) (entry : Name) : CheckResult (Certified tier a m entry) := do
  let init ← require (m.initOrder = []) "initialization"
  let ⟨d,found⟩ ← get (m.program.findDecl? entry) "unknown entry"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "entry type"
  let size := m.program.decls.size + 1
  if empty : d.params.isEmpty then
    let kind ← require ((m.metaOf entry).initClass = .simpleGround ∨
      (m.metaOf entry).initClass = .closedLazy ∧ (m.metaOf entry).eager = false) "initializer"
    match body : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let first := (callees k).eraseDups
      let names := reach m size first first
      let good ← checkAll tier a m names names
      let proof ← runCodeCheck tier a m names t [] k
      return ⟨⟨init.down,d,_,found,
        constant found (by simpa [Array.isEmpty] using empty) ty body
          (proof.down _ (callRules_of_good good.down fun _ _ _ => assumed)) kind.down,fun _ => listed_rules good.down⟩⟩
  else
    let names := reach m size [entry] [entry]
    let good ← checkAll tier a m names names
    let here ← require (entry ∈ names) "entry"
    return ⟨⟨init.down,d,_,found,
      Enters.target ((good.down entry here.down d t found ty).2 _
        (callRules_of_good good.down fun _ _ _ => assumed)),
      fun _ => listed_rules good.down⟩⟩

/-! ## Certificates with closures

The declaration checker above stays as it is. This one checks bodies with
the closure rules, enters a closure target from any binding of its
parameters, and closes the recursion over calls and applications. -/

mutual
/-- What a body names: `some f` for a call or capture of `f`, `none` for an
application of a local value. Not trusted: the body checker asks for every
callee in the list and for the license to apply. -/
def uses : Code → List (Option Name)
  | .let d k => match d.value with
    | .fap f _ | .pap f _ => some f :: uses k
    | .fvar .. => none :: uses k
    | _ => uses k
  | .jp d k => uses d.value ++ uses k
  | .cases cs => armUses cs.alts.toList
  | .inc (k:=k) .. | .dec (k:=k) .. | .oset (k:=k) .. | .uset (k:=k) .. |
    .sset (k:=k) .. | .setTag (k:=k) .. | .del (k:=k) .. => uses k
  | _ => []
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_all [Fir.LeanIR.CoreBodies.funDecl_value_mk] <;> omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega

def armUses : List (LCNF.Alt .impure) → List (Option Name)
  | [] => []
  | alt :: rest => uses alt.getCode ++ armUses rest
termination_by xs => sizeOf xs
decreasing_by all_goals first
  | omega
  | (have := Fir.LeanIR.CoreBodies.alt_getCode_size alt; simp; omega)
end

def bodyUses (m : Module) (f : Name) : List (Option Name) :=
  match m.program.findDecl? f with
  | some {value := .code k, ..} => uses k
  | _ => []

/-- As `reach`, also through captured functions. -/
def reachClosures (m : Module) : Nat → (todo seen : List Name) → List Name
  | 0, _, seen => seen
  | fuel+1, todo, seen =>
    let next := ((todo.flatMap (bodyUses m)).filterMap id).eraseDups.filter (!seen.contains ·)
    if next.isEmpty then seen else reachClosures m fuel next (next ++ seen)

/-- Does one of the bodies apply a local value? -/
def applies (m : Module) (names : List Name) : Bool :=
  names.any fun f => (bodyUses m f).contains none

/-- Every declaration that a well-formed closure can name. -/
def capable (m : Module) : List Name :=
  (m.program.decls.toList.filter fun d => boxedABI d && (m.metaOf d.name).boxedABI).map (·.name)

/-- The declarations to check from the seeds. When a reached body applies a
value, or `first` says that the entry body does, these include every closure
target and what it reaches. -/
def closureNames (m : Module) (first : Bool) (seeds : List Name) : Bool × List Name :=
  let size := m.program.decls.size + 1
  let direct := reachClosures m size seeds seeds
  if first || applies m direct then
    let all := (direct ++ capable m).eraseDups
    (true,reachClosures m size all all)
  else (false,direct)

/-- A declaration body or import for a certificate with closures. When values
are applied, a closure target is also entered from any binding of its
parameters. Without applications nothing enters it that way. -/
def GoodClosures (app : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name)
    (lax : Bool := false) : Prop :=
  ∀ d t, m.program.findDecl? f = some d → ImpureType.ofExpr? d.type = some t →
    (d.params.isEmpty = true → ConstantBody m f) ∧
    ∀ R : Assumptions a true true lax, CallRules R m names app →
      Enters R m f d.params t ∧
      (app = true → boxedABI d = true → (m.metaOf f).boxedABI = true →
        EntersBoxed R m f d.params t)

private theorem boxed_nonempty {d : Decl} (abi : boxedABI d = true) : d.params.isEmpty = false := by
  simp only [boxedABI,Bool.and_eq_true] at abi
  simpa using abi.1.1.1.1

/-- An import is no closure target. -/
private theorem import_plain {d : Decl} {attr : ExternAttrData} (kind : d.value = .extern attr) :
    boxedABI d = false := by
  simp [boxedABI,kind]

def checkDeclClosures (wide app : Bool) (a : WordSize) (m : Module) (names : List Name) (f : Name)
    (lax : Bool := false) : CheckResult (GoodClosures app a m names f lax) := do
  let ⟨d,found⟩ ← get (m.program.findDecl? f) "unknown callee"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "callee type"
  if empty : d.params.isEmpty then
    let init ← require ((m.metaOf f).initClass = .simpleGround ∨
      (m.metaOf f).initClass = .closedLazy ∧ (m.metaOf f).eager = false) "initializer"
    match kind : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let proof ← runClosures app wide lax a m names t [] k
      return ⟨by
        intro d' t' found' ty'
        rw [found] at found'; cases found'
        rw [ty] at ty'; cases ty'
        refine ⟨fun _ => ⟨d,k,found,kind,init.down⟩,?_⟩
        intro R calls
        refine ⟨enterConstant rfl found (by simpa [Array.isEmpty] using empty) ty kind
          (proof.down R calls) init.down,fun _ abi => ?_⟩
        rw [boxed_nonempty abi] at empty; contradiction⟩
  let reg ← require ((m.metaOf f).initClass = .regular) "nullary or initializer"
  let ne ← require (d.params.isEmpty = false) "nullary call"
  match kind : d.value with
  | .code k =>
    let proof ← runClosures app wide lax a m names t (parameters d.params.toList) k (paramFacts d.params.toList)
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R calls
      exact ⟨regular found reg.down ne.down ty kind (proof.down R calls),fun _ abi _ =>
        regularBoxed found reg.down ne.down ty kind (boxedABI_owned abi) (proof.down R calls)⟩⟩
  | .extern attr =>
    if panics : isPanicCore f attr = true then
      let ok ← checkReport a m f d attr t found kind ty
      return ⟨by
        intro d' t' found' ty'
        rw [found] at found'; cases found'
        rw [ty] at ty'; cases ty'
        exact ⟨fun e => by rw [ne.down] at e; contradiction,fun R _ => ⟨reports rfl ok.down,
          fun _ abi => by rw [import_plain kind] at abi; contradiction⟩⟩⟩
    else
    let unique ← require (d.params.toList.map (·.fvarId)).Nodup "duplicate parameter"
    let value ← require ((t == .erased || t == .void) = false) "void import"
    let mode ← require ((m.metaOf f).resultMode = .owned) "borrowed import result"
    let free ← require ((true || unconditioned a f (m.metaOf f).publicIO) = true) "typed primitive"
    return ⟨by
      intro d' t' found' ty'
      rw [found] at found'; cases found'
      rw [ty] at ty'; cases ty'
      refine ⟨fun e => by rw [ne.down] at e; contradiction,?_⟩
      intro R _
      exact ⟨foreign found reg.down ne.down ty kind unique.down (Bool.eq_false_iff.mpr panics) value.down mode.down free.down,
        fun _ abi => by rw [import_plain kind] at abi; contradiction⟩⟩

def checkAllClosures (wide app : Bool) (a : WordSize) (m : Module) (names : List Name)
    (lax : Bool := false) :
    (fs : List Name) → CheckResult (∀ f ∈ fs, GoodClosures app a m names f lax)
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let here ← checkDeclClosures wide app a m names f lax
    let rest ← checkAllClosures wide app a m names lax fs
    return ⟨by
      intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here.down
      · exact rest.down g mem⟩

/-- The closure targets are among the checked declarations. -/
def Covered (m : Module) (names : List Name) : Prop :=
  ∀ f ∈ capable m, f ∈ names

instance {m : Module} {names : List Name} : Decidable (Covered m names) := by
  unfold Covered; infer_instance

private theorem covered_listed {names : List Name} (cover : Covered m names) {f : Name} {d : Decl}
    (found : m.program.findDecl? f = some d) (abi : boxedABI d = true)
    (flag : (m.metaOf f).boxedABI = true) : f ∈ names := by
  apply cover
  have name : d.name = f := by
    have h := Array.find?_some found
    simpa using h
  have mem : d ∈ m.program.decls := Array.mem_of_find?_eq_some found
  simp only [capable,List.mem_map,List.mem_filter,Array.mem_toList_iff,Bool.and_eq_true]
  exact ⟨d,⟨mem,abi,name ▸ flag⟩,name⟩

/-- The invariant of a certificate with closures. Without applications the
calls to listed declarations suffice. With them every closure target is
listed, and the pending applications join the recursion. -/
theorem closure_certificate {app lax : Bool} {names : List Name}
    (good : ∀ f ∈ names, GoodClosures app a m names f lax) (cover : app = true → Covered m names) :
    ∃ R : Assumptions a true true lax, CallRules R m names app ∧
      ∀ base, Rules true m (Ready R m base) base := by
  cases app with
  | false =>
    have calls : CallRules (Pending (a := a) (tier := true) (clo := true) (lax := lax) (Listed m names) m)
        m names false :=
      ⟨fun f d t p => ⟨assumed p,(good f p.1 d t p.2.1 p.2.2).1⟩,nofun⟩
    exact ⟨_,calls,fun _ => pending_rules fun f d t p => ((good f p.1 d t p.2.1 p.2.2).2 _ calls).1⟩
  | true =>
    have calls : CallRules (PendingClosures (a := a) (tier := true) (lax := lax) (Listed m names) m)
        m names true :=
      ⟨fun f d t p => ⟨assumedCall p,(good f p.1 d t p.2.1 p.2.2).1⟩,fun _ _ _ _ => assumedApplied⟩
    refine ⟨_,calls,fun _ => closure_rules rfl
      (fun f d t p => ((good f p.1 d t p.2.1 p.2.2).2 _ calls).1) ?_⟩
    intro f d found abi flag
    have typed : (ImpureType.ofExpr? d.type).any (·.isObjectField) = true := by
      simp only [boxedABI,Bool.and_eq_true] at abi
      exact abi.2
    cases ty : ImpureType.ofExpr? d.type with
    | none => simp [ty] at typed
    | some t =>
      exact ⟨t,rfl,((good f (covered_listed (cover rfl) found abi flag) d t found ty).2 _ calls).2
        rfl abi flag⟩

/-- One invariant for the selected entry, everything it calls or captures,
and every closure target when something is applied. -/
structure CertifiedClosures (a : WordSize) (m : Module) (entry : Name) (lax : Bool := false) :
    Prop where
  init : m.initOrder = []
  target : ∃ d, ∃ R : Assumptions a true true lax,
    m.program.findDecl? entry = some d ∧ Target R m entry d.params ∧
    ∀ base, Rules true m (Ready R m base) base

/-- The reached declarations that a body may call by the ordinary rules, and the
imports with a borrowed result, which the wider rules only read through. Without
the wider rules every reached declaration must have an owned result. -/
def splitLending (wide : Bool) (m : Module) (names : List Name) : List Name × List Name :=
  if wide then names.partition fun f => !((m.metaOf f).resultMode == .borrowed) else (names,[])

def checkAllLending (m : Module) : (fs : List Name) →
    CheckResult (∀ f ∈ fs, ∃ d attr t, Lending m f d attr t)
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let ⟨_,here⟩ ← checkLending m f
    let rest ← checkAllLending m fs
    return ⟨by
      intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,_,_,here⟩
      · exact rest.down g mem⟩

def certifyClosures (wide : Bool) (a : WordSize) (m : Module) (entry : Name) (lax : Bool := false) :
    CheckResult (CertifiedClosures a m entry lax) := do
  let init ← require (m.initOrder = []) "initialization"
  let ⟨d,found⟩ ← get (m.program.findDecl? entry) "unknown entry"
  let ⟨t,ty⟩ ← get (ImpureType.ofExpr? d.type) "entry type"
  if empty : d.params.isEmpty then
    let kind ← require ((m.metaOf entry).initClass = .simpleGround ∨
      (m.metaOf entry).initClass = .closedLazy ∧ (m.metaOf entry).eager = false) "initializer"
    match body : d.value with
    | .extern _ => throw "nullary import"
    | .code k =>
      let (app,reached) := closureNames m ((uses k).contains none) ((uses k).filterMap id).eraseDups
      let (names,lent) := splitLending wide m reached
      let _ ← checkAllLending m lent
      let good ← checkAllClosures wide app a m names lax names
      let cover ← require (app = true → Covered m names) "closure target"
      let proof ← runClosures app wide lax a m names t [] k
      return ⟨by
        obtain ⟨R,calls,rules⟩ := closure_certificate good.down cover.down
        exact ⟨init.down,d,R,found,
          constant found (by simpa [Array.isEmpty] using empty) ty body (proof.down R calls)
            kind.down,rules⟩⟩
  else
    let (app,reached) := closureNames m false [entry]
    let (names,lent) := splitLending wide m reached
    let _ ← checkAllLending m lent
    let good ← checkAllClosures wide app a m names lax names
    let cover ← require (app = true → Covered m names) "closure target"
    let here ← require (entry ∈ names)
      (if entry ∈ lent then "borrowed import result" else "entry")
    return ⟨by
      obtain ⟨R,calls,rules⟩ := closure_certificate good.down cover.down
      exact ⟨init.down,d,R,found,
        Enters.target ((good.down entry here.down d t found ty).2 R calls).1,rules⟩⟩

end Fir.LeanIR.Spec.RC

namespace Fir.LeanIR.Spec
open Lean

/-- Check an entry and its direct callees. An unsupported instruction in a
reachable body rejects the entry. Other declarations still need Module.WF. -/
def checkWith (tier : Bool) (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  if !checkModule a m then .error "module"
  else
    match RC.certify tier a m entry with
    | .ok _ => .ok ()
    | .error why => .error why

abbrev checkOwnership := checkWith false

/-- The erased program may fault on a data guard. Continuing steps must
still preserve the full source ownership judgment. -/
abbrev checkTier1Ownership := checkWith true

variable {a : WordSize} {m : Module} {entry : Name} {xs : Array (Value a)}
  {base : List Location} {rt : Runtime a} {o : ExternalOracle a}

/-- The host may retain additional shares or lend the same share multiple
times. Each borrowed pointer must be among the retained shares. -/
structure EntryArgs (m : Module) (entry : Name) (xs : Array (Value a))
    (base : List Location) : Prop where
  params : ∃ d, m.program.findDecl? entry = some d ∧ RC.Inputs d.params.toList xs.toList
  held : ∀ i ∈ (Roots.arguments {owned := base} m entry xs).borrowed, i ∈ base

theorem certified_ready {tier : Bool} (checked : checkWith tier a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ ∃ R : RC.Assumptions a tier, RC.Rules tier m (RC.Ready R m base) base ∧
      RC.Ready R m base (start m entry xs rt) (RC.cut []) := by
  unfold checkWith at checked
  split at checked
  · contradiction
  next passed =>
    have wf := checkModule_sound (show checkModule a m from by simpa using passed)
    cases h : RC.certify tier a m entry with
    | error => simp [h] at checked
    | ok proof =>
      obtain ⟨init,d,R,found,call,rules⟩ := proof.down
      obtain ⟨d',e,inputs⟩ := args.params
      rw [found] at e; cases e
      refine ⟨wf,R,rules base,?_⟩
      rw [start,init]
      apply RC.ready
      intro _ p
      refine ⟨RC.cut [],.control (.entry ⟨rfl,.refl _,fun _ mem => .inl mem⟩),?_⟩
      intro oracle _ next stepEq
      change Sum.inr (α := Outcome a) (State.mk (.call entry xs) [] rt) = Sum.inr next at stepEq
      cases stepEq
      refine call xs rt inputs ?_
      have h := args.held
      rw [RC.actual_roots found] at h
      exact h

theorem certified_sound {tier : Bool} (checked : checkWith tier a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ ∃ inv : State a → Cut a → Prop, RC.Rules tier m inv base ∧
      inv (start m entry xs rt) (RC.cut []) := by
  obtain ⟨wf,R,rules,here⟩ := certified_ready checked args rt
  exact ⟨wf,RC.Ready R m base,rules,here⟩

theorem checkOwnership_sound (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base) (rt : Runtime a) :
    m.WF a ∧ ∃ inv : State a → Cut a → Prop, WellOwned m inv base ∧
      inv (start m entry xs rt) (RC.cut []) := by
  obtain ⟨wf,inv,rules,here⟩ := certified_sound (tier := false) checked args rt
  exact ⟨wf,inv,rules.strict,here⟩

/-- Source preservation for checked output. The checker supplies the
invariant, all instruction rules and a single guide for every reached cut. -/
theorem source_preservation (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ g : Nat → Cut a, Guided m p o (start m entry xs rt) g base ∧
      ∀ n s, atTime m p o (start m entry xs rt) n = .inr s →
        Owned m s (g n).vars (g n).slots base ∧
        ∀ next, step m p o s = .inr next →
          StepUse m s next (g n).slots (g (n+1)).slots
            (locals (g n).vars base) (locals (g (n+1)).vars base) := by
  obtain ⟨wf,_,rules,beginAt⟩ := checkOwnership_sound checked args rt
  obtain ⟨g,_,guide⟩ := rules.guided wf adm beginAt init p
  exact ⟨g,guide,fun _ _ atN =>
    ⟨guide.owned wf adm atN,fun _ stepEq => guide.stepUse wf adm atN stepEq⟩⟩

theorem checked_executes (checked : checkOwnership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (empty : rt.trace = #[]) (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ b, Executes m p o entry xs rt b ∧ Fir.Compiler.Behavior.isSafe b ∧
      ∀ c, Executes m p o entry xs rt c → b = c := by
  obtain ⟨wf,_,rules,beginAt⟩ := checkOwnership_sound checked args rt
  obtain ⟨b,run,unique⟩ := executes_unique m p o entry xs rt empty
  exact ⟨b,run,rules.safe wf adm beginAt init run,unique⟩

/-- A single sequence of cuts over the concrete run. At each time the
same invariant witnesses both the current cut and every continuing step.
The last implication identifies the only possible source of UB. With `clo`
the binding facts are those of a certificate with closures. With `lax` the
argument of a call at an erased or void parameter is only known to be an object
word; the machine replaces it by the erased value. -/
structure Preserved (m : Module) (p : ExclusivityPolicy a) (o : ExternalOracle a)
    (startState : State a) (base : List Location) (g : Nat → Cut a) (clo : Bool := false)
    (lax : Bool := false) :
    Prop where
  initial : g 0 = RC.cut []
  represented : ∀ n s, atTime m p o startState n = .inr s → RC.Represented m s clo lax
  owned : ∀ n s, atTime m p o startState n = .inr s →
    Owned m s (g n).vars (g n).slots base
  stepUse : ∀ n s, atTime m p o startState n = .inr s → ∀ next, step m p o s = .inr next →
    StepUse m s next (g n).slots (g (n+1)).slots
      (locals (g n).vars base) (locals (g (n+1)).vars base)
  guard : ∀ n s, atTime m p o startState n = .inr s → ∀ tr,
    step m p o s = .inl (.goesWrong tr) → ShapeGuard m s
  boundary : ∀ n s, atTime m p o startState n = .inr s → Boundary m s (g n).slots (locals (g n).vars base)

/-- At every external call of the run, the caller owns or borrows the arguments
and no object that they reach has an open field. Other objects may have some. No
loan depends only on a share that the call consumes. -/
theorem Preserved.externalCall {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a} {clo lax : Bool}
    (ok : Preserved m p o startState base g clo lax)
    {n : Nat} {q : Request a} {fr : List (Frame a)} {rt : Runtime a}
    (at_ : atTime m p o startState n = .inr ⟨.call q.name q.args,fr,rt⟩) (rule : HostRule m q) :
    CallState m rt (codeRoots m fr (g n).vars base) q (g n).slots := by
  obtain ⟨closed,backed⟩ := (ok.boundary n _ at_).call q rfl rule
  refine ⟨?_,closed,backed⟩
  obtain ⟨_,d,find,_,ps,_⟩ := rule.dispatch
  have args : State.roots ⟨.call q.name q.args,fr,rt⟩ m (locals (g n).vars base) =
      requestRoots (codeRoots m fr (g n).vars base) q := by
    simp only [State.roots,Roots.arguments,find,requestRoots,ps]
  exact args ▸ (ok.owned n _ at_).heap

/-- When the entry returns, the result and the shares of the host pay for the
whole heap, and no field is open. -/
theorem Preserved.finalReturn {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a} {clo lax : Bool}
    (ok : Preserved m p o startState base g clo lax)
    {n : Nat} {v : Value a} {mode : ResultMode} {fr : List (Frame a)} {rt : Runtime a}
    (at_ : atTime m p o startState n = .inr ⟨.ret v mode,fr,rt⟩) (final : Final fr) :
    Owned m ⟨.ret v mode,fr,rt⟩ [] noSlots base := by
  have own := ok.owned n _ at_
  have shut : (g n).slots = noSlots := (ok.boundary n _ at_).returned v mode rfl final
  have bare : (g n).vars = [] := by
    have al := own.aligned
    unfold Aligned at al
    rcases final with rfl | ⟨_,rfl⟩ <;> simpa [bindings] using al
  rwa [shut,bare] at own

/-- Any certificate of the erased tier gives one guide for the whole run,
whether or not its assumptions allow closures. -/
theorem ready_preservation {clo lax : Bool} {R : RC.Assumptions a true clo lax} (wf : m.WF a)
    (rules : RC.Rules true m (RC.Ready R m base) base)
    (here : RC.Ready R m base (start m entry xs rt) (RC.cut []))
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g clo lax ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  let inv := RC.Ready R m base
  let initial : Cut a := RC.cut []
  let atN := atTime m p o (start m entry xs rt)
  let valid := fun n (c : Cut a) => ∀ s, atN n = .inr s → inv s c ∧ Owned m s c.vars c.slots base
  have zero : valid 0 initial := by
    intro s e; change Sum.inr (α := Outcome a) _ = _ at e
    cases e; exact ⟨here,init⟩
  have extend (n) (c : {c // valid n c}) :
      ∃ d : {d // valid (n+1) d}, ∀ s, atN n = .inr s →
        (∀ next, step m p o s = .inr next →
          StepUse m s next c.val.slots d.val.slots (locals c.val.vars base) (locals d.val.vars base)) ∧
        (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard m s) ∧ Boundary m s c.val.slots (locals c.val.vars base) := by
    cases now : atN n with
    | inl =>
      refine ⟨⟨initial,?_⟩,by intros; contradiction⟩
      intro s e; unfold atN at now e; rw [atTime,now] at e; contradiction
    | inr s =>
      obtain ⟨mem,own⟩ := c.property s now
      obtain ⟨dst,rule,closed⟩ := rules s _ mem own p
      have use : (∀ next, step m p o s = .inr next →
          Aligned dst.vars next.control next.frames ∧ StepUse m s next c.val.slots dst.slots
            (locals c.val.vars base) (locals dst.vars base)) ∧
          (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard m s) ∧ Boundary m s c.val.slots (locals c.val.vars base) := by
        rcases rule with plain | ⟨_,shut,soft⟩
        · have run := plain.progress (policy := p) wf adm own
          refine ⟨?_,fun tr bad => (run.safe tr bad).elim,plain.boundary own⟩
          intro t e
          cases run with
          | done act => rw [act] at e; contradiction
          | more act paid post => rw [act] at e; cases e; exact ⟨post.aligned,paid⟩
        · exact ⟨(soft o adm wf).1,(soft o adm wf).2,shut⟩
      refine ⟨⟨dst,?_⟩,fun t e => by cases e; exact ⟨fun u h => (use.1 u h).2,use.2⟩⟩
      intro t e
      unfold atN at now e; rw [atTime,now] at e
      change step m p o s = .inr t at e
      obtain ⟨al,paid⟩ := use.1 t e
      exact ⟨closed o adm t e,al,step_ownership wf adm own.heap paid e⟩
  let seq : ∀ n, {c // valid n c} := Nat.rec (motive := fun n => {c // valid n c})
    ⟨initial,zero⟩ (fun n c => (extend n c).choose)
  exact ⟨inv,rules,fun n => (seq n).val,
    ⟨rfl,fun n s e => ((seq n).property s e).1.represented,
     fun n s e => ((seq n).property s e).2,
     fun n s e => ((extend n (seq n)).choose_spec s e).1,
     fun n s e => ((extend n (seq n)).choose_spec s e).2.1,
     fun n s e => ((extend n (seq n)).choose_spec s e).2.2⟩,
    fun n s e => ((seq n).property s e).1⟩

theorem tier1_preservation (checked : checkTier1Ownership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  obtain ⟨wf,_,rules,here⟩ := certified_ready (tier := true) checked args rt
  exact ready_preservation wf rules here init adm p

/-- The extra premise only concerns the representation guards left to
the typed producer. It is unused by tier1_preservation. -/
theorem tier1_safe (checked : checkTier1Ownership a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a)
    (shape : ∀ n s, atTime m p o (start m entry xs rt) n = .inr s →
      ¬ ShapeGuard m s)
    {b : Outcome a} (run : Executes m p o entry xs rt b) : Fir.Compiler.Behavior.isSafe b := by
  obtain ⟨_,_,_,proof,_⟩ := tier1_preservation checked args init adm p
  obtain ⟨_,raw,path,rfl⟩ := run
  apply public_safe
  cases path with
  | reactive | silent => trivial
  | @finite n b stop =>
    induction n with
    | zero => rw [atTime] at stop; contradiction
    | succ n ih =>
      rw [atTime] at stop
      cases e : atTime m p o (start m entry xs rt) n with
      | inl => rw [e] at stop; cases stop; exact ih e
      | inr s =>
        rw [e] at stop
        cases raw <;> try trivial
        exact shape _ _ e (proof.guard _ _ e _ stop)

/-! ## The check with closures -/

/-- As `checkTier1Ownership`, and when that rejects the entry, the check with
the closure rules: partial applications and applications of local values in
the reached bodies, and every closure target when one of them applies a
value. -/
def checkTier1Closures (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  match checkTier1Ownership a m entry with
  | .ok _ => .ok ()
  | .error _ =>
    if !checkModule a m then .error "module"
    else
      match RC.certifyClosures false a m entry with
      | .ok _ => .ok ()
      | .error why => .error why

/-- What the check without closures accepts, the check with closures accepts. -/
theorem checkTier1Closures_of_ownership (checked : checkTier1Ownership a m entry = .ok ()) :
    checkTier1Closures a m entry = .ok () := by
  simp [checkTier1Closures,checked]

/-- The binding facts without closures are among those with closures. -/
theorem represented_closures {s : State a} (h : RC.Represented m s) : RC.Represented m s true := by
  obtain ⟨c,fr,rt⟩ := s
  unfold RC.Represented at h ⊢
  cases c with
  | code sc k =>
    cases k with
    | «let» d k =>
      simp only [RC.bindingCheck,Option.getD_some,RC.KeptProducer] at h ⊢
      cases e : d.value <;> simp only [e] at h ⊢ <;> first | exact h | exact h.elim
    | _ => exact h
  | _ => exact h

theorem Preserved.closures {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a}
    (ok : Preserved m p o startState base g) : Preserved m p o startState base g true :=
  ⟨ok.initial,fun n s e => represented_closures (ok.represented n s e),ok.owned,ok.stepUse,
    ok.guard,ok.boundary⟩

/-- A certificate with closures guides the whole run. -/
theorem certified_closures_preservation {lax : Bool} (wf : m.WF a)
    (proof : RC.CertifiedClosures a m entry lax)
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true lax ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  obtain ⟨start0,d,R,found,call,rules⟩ := proof
  obtain ⟨d',e,inputs⟩ := args.params
  rw [found] at e; cases e
  refine ready_preservation wf (rules base) ?_ init adm p
  rw [start,start0]
  apply RC.ready
  intro _ p
  refine ⟨RC.cut [],.control (.entry ⟨rfl,.refl _,fun _ mem => .inl mem⟩),?_⟩
  intro oracle _ next stepEq
  change Sum.inr (α := Outcome a) (State.mk (.call entry xs) [] rt) = Sum.inr next at stepEq
  cases stepEq
  refine call xs rt inputs ?_
  have h := args.held
  rw [RC.actual_roots found] at h
  exact h


/-- Every state that the run of a checked entry reaches has its guide, also
when the reached bodies build and apply closures. -/
theorem closures_preservation (checked : checkTier1Closures a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  unfold checkTier1Closures at checked
  split at checked
  next plain =>
    obtain ⟨inv,rules,g,ok,guide⟩ := tier1_preservation (xs := xs) (base := base) (rt := rt) (o := o)
      (by cases h : checkTier1Ownership a m entry <;> simp_all) args init adm p
    exact ⟨inv,rules,g,ok.closures,guide⟩
  next =>
    split at checked
    · contradiction
    next passed =>
      have wf := checkModule_sound (show checkModule a m from by simpa using passed)
      cases h : RC.certifyClosures false a m entry with
      | error => simp [h] at checked
      | ok proof => exact certified_closures_preservation wf proof.down args init adm p

/-! ## The check with the wider rules -/

/-- As `checkTier1Closures`, and when that rejects the entry, the same check
with the wider rules for an erased value bound at type `tagged`, for a
constant that is retained later and for the arms of a case distinction. The first error is the one reported. -/
def checkTier1Wide (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  match checkTier1Closures a m entry with
  | .ok _ => .ok ()
  | .error why =>
    if !checkModule a m then .error why
    else
      match RC.certifyClosures true a m entry with
      | .ok _ => .ok ()
      | .error _ => .error why

/-- What the check with closures accepts, the check with the wider rules accepts. -/
theorem checkTier1Wide_of_closures (checked : checkTier1Closures a m entry = .ok ()) :
    checkTier1Wide a m entry = .ok () := by
  simp [checkTier1Wide,checked]

theorem wide_preservation (checked : checkTier1Wide a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  unfold checkTier1Wide at checked
  split at checked
  next plain =>
    exact closures_preservation (by cases h : checkTier1Closures a m entry <;> simp_all)
      args init adm p
  next =>
    split at checked
    · contradiction
    next passed =>
      have wf := checkModule_sound (show checkModule a m from by simpa using passed)
      cases h : RC.certifyClosures true a m entry with
      | error => simp [h] at checked
      | ok proof => exact certified_closures_preservation wf proof.down args init adm p

/-! ## The check with local values at erased parameters -/

/-- As `checkTier1Wide`, and when that rejects the entry, the same check with
the rule that a call or a capture may pass a local object word at an erased or
void parameter of a declaration with a body. Lean's boxed wrappers do so. The
argument is spent. The first error is the one reported. -/
def checkTier1Erased (a : WordSize) (m : Module) (entry : Name) : Except String Unit :=
  match checkTier1Wide a m entry with
  | .ok _ => .ok ()
  | .error why =>
    if !checkModule a m then .error why
    else
      match RC.certifyClosures true a m entry (lax := true) with
      | .ok _ => .ok ()
      | .error _ => .error why

/-- What the check with the wider rules accepts, this check accepts. -/
theorem checkTier1Erased_of_wide (checked : checkTier1Wide a m entry = .ok ()) :
    checkTier1Erased a m entry = .ok () := by
  simp [checkTier1Erased,checked]

/-- The binding facts without the rule for erased parameters are among those with it. -/
theorem represented_lax {s : State a} (h : RC.Represented m s true) :
    RC.Represented m s true true := by
  obtain ⟨c,fr,rt⟩ := s
  unfold RC.Represented at h ⊢
  cases c with
  | code sc k =>
    cases k with
    | «let» d k =>
      simp only [RC.bindingCheck,Option.getD_some,RC.KeptProducer] at h ⊢
      cases e : d.value <;> simp only [e] at h ⊢ <;> try exact h
      case fap =>
        obtain ⟨⟨decl,vs,used,tier,found,mapped,pass⟩,rest⟩ := h
        exact ⟨⟨decl,vs,used,tier,found,mapped,pass.lax⟩,rest⟩
      case pap =>
        obtain ⟨⟨decl,vs,used,tier,found,abi,flag,under,mapped,pass⟩,rest⟩ := h
        exact ⟨⟨decl,vs,used,tier,found,abi,flag,under,mapped,RC.Passed.lax pass⟩,rest⟩
    | _ => exact h
  | _ => exact h

theorem Preserved.relaxed {m : Module} {p : ExclusivityPolicy a} {o : ExternalOracle a}
    {startState : State a} {base : List Location} {g : Nat → Cut a}
    (ok : Preserved m p o startState base g true) : Preserved m p o startState base g true true :=
  ⟨ok.initial,fun n s e => represented_lax (ok.represented n s e),ok.owned,ok.stepUse,
    ok.guard,ok.boundary⟩

/-- As `wide_preservation`. Only the binding facts differ: at a call they do
not say that the argument of an erased parameter is the erased value, since it
may be a small number. If it is a heap reference the run goes wrong at the
call, by the guard `ShapeGuard.argument`. -/
theorem erased_preservation (checked : checkTier1Erased a m entry = .ok ())
    (args : EntryArgs m entry xs base)
    (init : Owned m (start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) (p : ExclusivityPolicy a) :
    ∃ inv : State a → Cut a → Prop, RC.Rules true m inv base ∧
      ∃ g : Nat → Cut a, Preserved m p o (start m entry xs rt) base g true true ∧
        ∀ n s, atTime m p o (start m entry xs rt) n = .inr s → inv s (g n) := by
  unfold checkTier1Erased at checked
  split at checked
  next plain =>
    obtain ⟨inv,rules,g,ok,guide⟩ := wide_preservation (xs := xs) (base := base) (rt := rt) (o := o)
      (by cases h : checkTier1Wide a m entry <;> simp_all) args init adm p
    exact ⟨inv,rules,g,ok.relaxed,guide⟩
  next =>
    split at checked
    · contradiction
    next passed =>
      have wf := checkModule_sound (show checkModule a m from by simpa using passed)
      cases h : RC.certifyClosures true a m entry (lax := true) with
      | error => simp [h] at checked
      | ok proof => exact certified_closures_preservation wf proof.down args init adm p

end Fir.LeanIR.Spec
