module

public import FirTalos.Binary.Outside.ProbeFlow
import all Fir.Wasm.Emit.ResidentCallSite
import all FirTalos.HostedBackend

/-!
# Declaration blocks in the linker's planning function

A resident installer may rewrite a direct call, rename another one
and add helper functions. Record what happens at each block index.
The tracks of settled helpers already supply stability of earlier
inline bodies, even when a later installer changes adjacent blocks.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)

open private rewriteInstruction rewriteInstructions from Fir.Wasm.Emit.ResidentCallSite
open Fir.Wasm.Emit.ResidentCallSite (rewriteFunction)

variable {a b c : Array FwFunction} {f g h : FwFunction}

def BlockStep (f g : FwFunction) : Prop :=
  Cells f → Cells g ∧ ∀ (j : Nat) l p, f.body[j]? = some (.block l p) → Ready p →
    ∃ q, g.body[j]? = some (.block l q) ∧ Ready q

def Moves (a b : Array FwFunction) : Prop :=
  ∀ (i : Nat) f, a[i]? = some f → ∃ g, b[i]? = some g ∧ BlockStep f g

theorem BlockStep.trans (x : BlockStep f g) (y : BlockStep g h) : BlockStep f h := by
  intro cells
  obtain ⟨mid, step⟩ := x cells
  obtain ⟨last, after⟩ := y mid
  refine ⟨last, fun j l p at_ ok => ?_⟩
  obtain ⟨q, there, good⟩ := step j l p at_ ok
  exact after j l q there good

theorem BlockStep.of_link (link : Link (fun _ => False) f g)
    (one : Cells f → ∀ (j : Nat) l n, f.body[j]? = some (.block l [.call (.declaration n)]) →
      ∃ q, g.body[j]? = some (.block l q) ∧ Ready q) : BlockStep f g := by
  intro cells
  have move := link.cells cells
  refine ⟨move.cells, fun j l p at_ ready => ?_⟩
  rcases ready with ⟨n, rfl⟩ | ok
  · exact one cells j l n at_
  · exact ⟨_, move.stays j l p at_ (frozen ok), .inr ok⟩

theorem BlockStep.rename {φ : Instruction → Instruction}
    (link : Link (fun _ => False) f {f with body := f.body.map φ})
    (block : ∀ l p, φ (.block l p) = .block l (p.map φ))
    (rename : ∀ n, ∃ t, φ (.call (.declaration n)) = .call (.declaration t)) :
    BlockStep f {f with body := f.body.map φ} := by
  refine .of_link link (fun cells j l n at_ => ?_)
  obtain ⟨t, same⟩ := rename n
  exact ⟨_, ((Slot.map block same f cells).2 j l at_), .inl ⟨_, rfl⟩⟩

theorem BlockStep.mapCalls {rename : Name → Name} {resolve : RuntimeOp → Option Name}
    (link : Link (fun _ => False) f {f with body := f.body.map (Instruction.mapCalls rename resolve)}) :
    BlockStep f {f with body := f.body.map (Instruction.mapCalls rename resolve)} :=
  .rename link (Rewriter.mapCalls _ _).block fun n => ⟨rename n, by rw [Instruction.mapCalls]⟩

theorem Moves.refl (a : Array FwFunction) : Moves a a :=
  fun _ f at_ => ⟨f, at_, fun cells => ⟨cells, fun _ _ _ orig ok => ⟨_, orig, ok⟩⟩⟩

theorem Moves.trans (x : Moves a b) (y : Moves b c) : Moves a c := by
  intro i f at_
  obtain ⟨g, there, one⟩ := x i f at_
  obtain ⟨h, here, two⟩ := y i g there
  exact ⟨h, here, one.trans two⟩

theorem Moves.append (extra : Array FwFunction) (x : Moves a b) : Moves a (b ++ extra) := by
  intro i f at_
  obtain ⟨g, there, step⟩ := x i f at_
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp there).1]; exact there, step⟩

theorem Moves.push (f : FwFunction) (x : Moves a b) : Moves a (b.push f) := by
  rw [Array.push_eq_append]
  exact x.append _

theorem Moves.map {φ : FwFunction → FwFunction} (each : ∀ f, BlockStep f (φ f)) : Moves a (a.map φ) :=
  fun i f at_ => ⟨_, by simp [Array.getElem?_map, at_], each f⟩

open private list_mapM_getElem? from FirTalos.HostedBackend in
theorem Moves.mapM {ε : Type} {φ : FwFunction → Except ε FwFunction}
    (each : ∀ f g, φ f = .ok g → BlockStep f g) (ok : a.mapM φ = .ok b) :
    Moves a b := by
  intro i f at_
  obtain ⟨g, found, eq⟩ := list_mapM_getElem? (CompiledAbi.mapM_at ok)
    (index := i) (x := f) (by simpa using at_)
  exact ⟨g, by simpa using found, each f g eq⟩

theorem Moves.of_slots (track : Track (fun _ => False) a b)
    (slots : ∀ n, ∃ t, Slots n t a b) : Moves a b := by
  intro i f at_
  obtain ⟨g, there, link⟩ := track i f at_
  refine ⟨g, there, .of_link link (fun cells j l n orig => ?_)⟩
  obtain ⟨t, all⟩ := slots n
  obtain ⟨g', there', row⟩ := all i f at_
  cases Option.some.inj (there.symm.trans there')
  exact ⟨_, (row cells).2 j l orig, .inl ⟨_, rfl⟩⟩

theorem rewrite_block {r : Array ResidentCallSite.Rewrite} (out : Outside r)
    (all : ∀ x ∈ r, valid x.body = true) (h : rewriteFunction r f = .ok g) :
    BlockStep f g := by
  refine .of_link (callSite_rewrites out (fun _ _ _ h => False.elim h) f g h) ?_
  intro cells j l n at_
  unfold rewriteFunction at h
  obtain ⟨x, res, h⟩ := Linker.bind_ok h
  cases h
  have same := Linker.reserveLocals_keeps res
  have orig : x.body = f.body := by rw [same.body, Linker.subst_keep, (refine_same r f).body]
  change ∃ q, (rewriteInstructions r x.body)[j]? = some (.block l q) ∧ Ready q
  rw [orig]
  have block : ∀ xs : List Ins, (∀ i ∈ xs, ∃ l k, i = .block l k) → ∀ (j : Nat) k,
      xs[j]? = some (.block l k) → (rewriteInstructions r xs)[j]? = some (.block l (rewriteInstructions r k)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro all j k orig
      obtain ⟨label, body, rfl⟩ := all i (by simp)
      rw [rewriteInstructions, List.flatMap_cons, rewriteInstruction, List.singleton_append,
        ← rewriteInstructions]
      cases j with
      | zero => simp at orig; rw [orig.1, orig.2]; rfl
      | succ j => exact ih (fun i mem => all i (by simp [mem])) j k orig
  refine ⟨_, block _ cells.blocks _ _ at_, ?_⟩
  rw [rewriteInstructions, List.flatMap_cons, rewriteInstruction, List.flatMap_nil, List.append_nil]
  cases found : r.find? (·.target == .declaration n) with
  | none => exact .inl ⟨n, rfl⟩
  | some x => exact .inr (all x (Array.mem_of_find?_eq_some found))

theorem rewrite_moves {r : Array ResidentCallSite.Rewrite} (out : Outside r)
    (all : ∀ x ∈ r, valid x.body = true) {m : FwModule}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok b) : Moves m.functions b := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, run⟩ := Linker.bind_ok ok
  exact Moves.mapM (fun _ _ => rewrite_block out all) run

end FirTalos.Linking.Joint.ProbeFlow
