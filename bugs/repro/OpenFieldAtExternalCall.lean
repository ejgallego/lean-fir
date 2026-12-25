import Fir.Wasm.Emit.Source
import Fir.Compiler.LiveBoundary

/-!
A pair is updated in place across two external calls. At the second call the
live pair still points to the released first component, and no address map
relates that heap to a memory state.
See `bugs/FIR-BUG-contract-open-field-at-external-call.md`.
-/

open Lean Fir.Wasm Fir.Wasm.Emit Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-- The same stale field violates the exact source hypothesis used by the
external-call simulation, even if the argument graph itself is closed. -/
theorem stale_field {h : Spec.Heap .bits32} {l k : Spec.Location}
    {c : Spec.HeapCell .bits32} {o : Spec.Constructor .bits32} {i : Nat}
    (at_ : h[l]? = some c) (live : c.live = true) (ctor : c.object = .ctor o)
    (field : o.objectFields[i]? = some (.object (.heap k))) (dead : ¬ Spec.LiveAt h k) :
    ¬ Fir.Compiler.Primitives.LiveFields h := by
  intro fields
  apply dead
  apply fields (i := i) (value := .object (.heap k)) at_ live _ rfl
  rw [ctor]
  exact field

/-- A live constructor that points to a released object rules out every map of live objects. -/
theorem no_live_map {tables : ClosureTables} {h : Spec.Heap .bits32} {l k : Spec.Location} {c : Spec.HeapCell .bits32}
    {o : Spec.Constructor .bits32} {i : Nat} (at_ : h[l]? = some c) (live : c.live = true) (ctor : c.object = .ctor o)
    (field : o.objectFields[i]? = some (.object (.heap k))) (dead : ¬ Spec.LiveAt h k) :
    ¬ ∃ mem am, Fir.Compiler.Primitives.LiveMappedHeapRel tables h mem am := by
  rintro ⟨mem, am, rel, all⟩
  obtain ⟨addr, _, _, cell⟩ := rel.live l c at_ live
  obtain ⟨hdr, _, _, _, obj⟩ := cell
  simp only [ObjectRel, ctor] at obj
  obtain ⟨w, _, value⟩ := obj.objectFields i _ field
  cases value with
  | heap _ _ map _ => exact dead (all k w map)

@[extern "host_f"] opaque f : String → String
@[extern "host_g"] opaque g : String → String
def both (p : String × String) : String × String := (g (f p.1), p.2)

/-- A host that uses up its argument and returns a new string. -/
def host : Spec.ExternalOracle .bits32 := fun q h w =>
  match q.args[0]? with
  | some v => match Spec.release h v with
    | .ok h' => let new := Spec.alloc h' (.string (toString q.name)); .ok new.2 new.1 w none
    | .error _ => .refuse "release"
  | none => .refuse "arity"

def showHeap (h : Spec.Heap .bits32) : String := Id.run do
  let mut out := ""
  let mut i := 0
  for c in h do
    let what := match c.object with
      | .ctor o => "pair " ++ toString (o.objectFields.toList.map fun (v : Spec.Value .bits32) => match v with | .object (.heap l) => s!"@{l}" | _ => "other")
      | .string s => s!"string {s}"
      | _ => "other"
    i := i + 1
    out := out ++ s!" [{i-1}: {if c.live then "live" else "RELEASED"} rc {c.rc} {what}]"
  return out

partial def run (m : Spec.Module) (n : Nat) (s : Spec.State .bits32) : IO Unit := do
  if n = 0 then return
  if let .call q _ := s.control then IO.println s!"call {q}:{showHeap s.rt.heap}"
  match Spec.step m (Spec.stickyRcPolicy _) host s with
  | .inr s => run m (n-1) s
  | .inl (.terminates ..) => IO.println "terminates"
  | .inl _ => IO.println "other end"

def look : CoreM Unit := do
  let art ← Source.compileEntryInternalized ``both
  let m := Spec.Module.ofProgram art.program fun n => if n == ``f || n == ``g then { publicIO := true } else {}
  IO.println (match Spec.checkTier1Ownership .bits32 m ``both with | .ok _ => "accepted" | .error e => "refused: " ++ e)
  let a := Spec.alloc (a := .bits32) #[] (.string "a")
  let c := Spec.alloc a.1 (.string "b")
  let p := Spec.alloc c.1 (.ctor { tag := 0, objectFields := #[a.2, c.2], usizeFields := #[], scalarBytes := #[] })
  run m 60 (Spec.start m ``both #[p.2] { heap := p.1, globals := [], world := 0, trace := #[] })

/--
info: accepted
call both: [0: live rc 1 string a] [1: live rc 1 string b] [2: live rc 1 pair [@0, @1]]
call f: [0: live rc 1 string a] [1: live rc 1 string b] [2: live rc 1 pair [@0, @1]]
call g: [0: RELEASED rc 0 string a] [1: live rc 1 string b] [2: live rc 1 pair [@0, @1]] [3: live rc 1 string f]
terminates
-/
#guard_msgs in
#eval look

/-- info: 'no_live_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_live_map
