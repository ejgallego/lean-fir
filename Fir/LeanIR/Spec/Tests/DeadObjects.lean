import Fir.LeanIR.Spec.Execution
import Fir.LeanIR.Spec.Ownership.Check

/-!
# Released objects do not leave the machine

A run goes wrong when an external call, the result of the entry or the value of a
constant reaches a released object or a cycle, and when a call takes over more
references than there are.

* bugs/FIR-BUG-impure-none-external-call-dead-arguments.md
* bugs/FIR-BUG-impure-none-external-call-too-few-references.md
-/

namespace Fir.LeanIR.Spec.Tests.DeadObjects
open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec
open LCNF.ImpureType (tobject object uint8)

abbrev V := Value .bits32

def ref (l : Location) : V := .object (.heap l)
def small (n : Nat) (h : n ≤ WordSize.maxTaggedPayload .bits32 := by decide) : V := .object (.tagged n h)
def cell (o : HeapObject .bits32) (rc := 1) (live := true) : HeapCell .bits32 :=
  { object := o, rc := if live then rc else 0, live }

/-- A host that would answer everything. -/
def answers : ExternalOracle .bits32 := fun _ h w => .ok (small 0) h w

/-! ## External calls -/

def request (f : Name) (args : Array V) (params : Array Param := #[]) : Request .bits32 :=
  ⟨f, params, .tobject, args, false, ⟨[]⟩, .owned⟩

def wrong (q : Request .bits32) (h : Heap .bits32) : Bool :=
  external answers q { heap := h } matches .error .invalid

def pop := request `Array.pop #[.erased, ref 0]

#guard !wrong pop #[cell (.array #[ref 1]), cell (.string "a")]
#guard wrong pop #[cell (.array #[ref 1]), cell (.string "a") (live := false)]
-- Two arrays that hold each other.
#guard wrong pop #[cell (.array #[ref 1]), cell (.array #[ref 0])]
#guard wrong (request `f #[ref 0]) #[cell (.closure `g 2 #[ref 1]), cell (.string "a") (live := false)]
#guard wrong (request ``String.decEq #[ref 0, ref 1]) #[cell (.string "a"), cell (.string "a") (live := false)]

/-- `f x y` where the call takes over an argument unless it is lent. -/
def two (f : Name) (x y : V) (lendX lendY := false) : Request .bits32 :=
  let p (n : Name) (b : Bool) : Param := ⟨⟨n⟩, n, tobject, b⟩
  request f #[x, y] #[p `x lendX, p `y lendY]

def big (rc : Nat) := cell (.natural (2 ^ 40)) rc

-- One number, taken over twice.
#guard wrong (two ``Nat.add (ref 0) (ref 0)) #[big 1]
#guard !wrong (two ``Nat.add (ref 0) (ref 0)) #[big 2]
#guard !wrong (two ``Nat.add (ref 0) (ref 1)) #[big 1, big 1]
#guard !wrong (two ``Nat.add (small 3) (small 3)) #[]
-- Lent and taken over at once: the callee may release the lent object.
#guard wrong (two ``Nat.add (ref 0) (ref 0) (lendX := true)) #[big 1]
#guard wrong (two ``Nat.add (ref 0) (ref 0) (lendY := true)) #[big 1]
#guard !wrong (two ``Nat.add (ref 0) (ref 0) (lendX := true)) #[big 2]
#guard !wrong (two ``Nat.add (ref 0) (ref 0) (lendX := true) (lendY := true)) #[big 1]
-- The lent string lives only in the array that the call takes over.
#guard wrong (two `f (ref 0) (ref 1) (lendY := true)) #[cell (.array #[ref 1]), cell (.string "a")]
#guard !wrong (two `f (ref 0) (ref 1) (lendY := true)) #[cell (.array #[ref 1]), cell (.string "a") 2]
-- Constants are never released.
#guard !wrong (two ``Nat.add (ref 0) (ref 0)) #[{ big 0 with persistent := true }]
-- Below the arguments: both arrays hold the string, but it counts one reference.
#guard wrong (two `f (ref 0) (ref 1)) #[cell (.array #[ref 2]), cell (.array #[ref 2]), cell (.string "a")]
#guard !wrong (two `f (ref 0) (ref 1)) #[cell (.array #[ref 2]), cell (.array #[ref 2]), cell (.string "a") 2]

/-! ## Whole programs -/

def v (n : Name) : FVarId := ⟨n⟩
def arg (n : Name) : Arg := .fvar (v n)
def bind (n : Name) (e : LCNF.LetValue .impure) (k : Code) (t := tobject) : Code := .let ⟨v n, n, t, e⟩ k
def decl (n : Name) (ps : Array (Name × Expr × Bool)) (b : Code) (t := tobject) : Decl :=
  { name := n, inlineAttr? := none, levelParams := [], type := t, value := .code b
    params := ps.map fun (x, s, b) => ⟨v x, x, s, b⟩ }
def host (n : Name) (ps : Array (Name × Expr × Bool)) : Decl :=
  { decl n ps (.unreach tobject) with value := .extern ⟨[]⟩ }

def modOf (ds : Array Decl) : Module := .ofProgram ⟨ds⟩ fun f =>
  { initClass := if ds.any fun d => d.name == f && d.params.isEmpty then .closedLazy else .regular }

inductive End | ok | wrong | other
  deriving BEq

def run (ds : Array Decl) : End :=
  match atTime (modOf ds) (stickyRcPolicy .bits32) answers (Spec.start (modOf ds) `entry #[.scalar (.uint8 0)] {}) 40 with
  | .inl (.terminates ..) => .ok
  | .inl (.goesWrong _) => .wrong
  | _ => .other

/-- Each program is well formed. The ownership check rejects those that go wrong. -/
def goesWrong (ds : Array Decl) : Bool :=
  checkModule .bits32 (modOf ds) && run ds == .wrong && !(checkTier1Wide .bits32 (modOf ds) `entry matches .ok _)
def terminates (ds : Array Decl) : Bool := checkModule .bits32 (modOf ds) && run ds == .ok

/-- The entry has a parameter. Without one it would be a constant, whose value is cached. -/
def entry (b : Code) (t := tobject) : Decl := decl `entry #[(`u, uint8, false)] b t

def str := bind `s (.lit (.str "abc")) (t := object)
def drop (n : Name) (k : Code) : Code := .dec (v n) 1 true false none k
def keep (n : Name) (k : Code) : Code := .inc (v n) 1 true false k

-- The call gets one object, whose count is 1, as a lent and as an owned argument.
def lend := host `lend #[(`x, tobject, true), (`y, tobject, false)]
def aliased (k : Code → Code) := #[lend, entry (str (k (bind `r (.fap `lend #[arg `s, arg `s]) (.return (v `r)))))]
#guard goesWrong (aliased id)
#guard run (aliased (keep `s)) == .ok

-- The entry returns a closure whose capture was released.
def pair := decl `pair #[(`x, tobject, false), (`y, tobject, false)] (drop `y (.return (v `x)))
def capture (k : Code → Code) :=
  #[pair, entry (str (bind `f (.pap `pair #[arg `s]) (k (.return (v `f))) (t := object))) (t := object)]
#guard goesWrong (capture (drop `s))
#guard terminates (capture id)

-- An object that holds itself, under a closure that the entry returns.
def node := bind `x (.ctor ⟨`N, 0, 1, 0, 0⟩ #[.erased]) (t := object)
def tie (k : Code) := node (.oset (v `x) 0 (arg `x) k)
def around := bind `f (.pap `pair #[arg `x]) (.return (v `f)) (t := object)
#guard goesWrong #[pair, entry (tie around) (t := object)]
#guard terminates #[pair, entry (node around) (t := object)]

-- The same object as the value of a constant. The string makes the heap large enough
-- that marking the constant persistent does not already fail.
def loop (b : Code) := decl `loop #[] (str b) (t := object)
def useLoop := entry (bind `c (.fap `loop #[]) (bind `n (.lit (.uint8 1)) (.return (v `n)) (t := uint8)) (t := object)) (t := uint8)
#guard goesWrong #[loop (tie (.return (v `x))), useLoop]
#guard terminates #[loop (node (.return (v `x))), useLoop]

end Fir.LeanIR.Spec.Tests.DeadObjects
