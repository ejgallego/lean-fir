module

public import Fir.Compiler.EmptyStart
public import FirTalos.HostedCacheProgress
public import FirTalos.HostedScalarNullary
import all FirTalos.HostedScalarNullary

/-!
# Source behavior and result relation for one cached scalar export

The source cache is authoritative on both first evaluation and later calls.
This module records the corresponding source termination and represents its
cache contents in the order used by the hosted instance projection.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace Fir.Compiler.Primitives
open private nullary_start owned_nullary_return_frame finish_nullary persist_immediate
  from FirTalos.HostedScalarNullary
open Fir.Compiler (concreteOfScalar)

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {decl : Spec.Decl}
  {t : ScalarType} {input : SourceInput} {init : TargetInit} {tables : ClosureTables}
  {oracle : Spec.ExternalOracle .bits32}

private theorem lookup_cache_rel
    {am : AddrMap} {globals : List (Name × Spec.Value .bits32)}
    {caches : List (Name × ConcreteValue)} {name : Name} {v : Spec.Value .bits32}
    (rel : CachesRel am globals caches) (hit : globals.lookup name = some v) :
    ∃ c, caches.lookup name = some c ∧ SpecValueRel am c v := by
  induction globals generalizing caches with
  | nil => simp at hit
  | cons g gs ih =>
      cases caches with
      | nil =>
          have impossible := rel.1
          simp at impossible
      | cons c cs =>
          have headRel : c.1 = g.1 ∧ SpecValueRel am c.2 g.2 := by
            have h := rel.2 0 (by simp) (by simp)
            change c.1 = g.1 ∧ SpecValueRel am c.2 g.2 at h
            exact h
          have tailRel : CachesRel am gs cs := by
            refine ⟨by simpa using Nat.succ.inj rel.1, ?_⟩
            intro i h₁ h₂
            have h₁' : i + 1 < (g :: gs).length := by simp [h₁]
            have h₂' : i + 1 < (c :: cs).length := by simp [h₂]
            simpa using rel.2 (i + 1) h₁' h₂'
          by_cases key : g.1 = name
          · have test : (name == g.1) = true := Name.beq_iff_eq.mpr key.symm
            have valueEq : g.2 = v := by
              rw [List.lookup_cons, test] at hit
              exact Option.some.inj hit
            subst v
            have targetKey : (name == c.1) = true := by
              exact Name.beq_iff_eq.mpr (key.symm.trans headRel.1.symm)
            exact ⟨c.2, by rw [List.lookup_cons, targetKey], headRel.2⟩
          · have test : (name == g.1) = false := by
              apply Bool.eq_false_iff.mpr
              intro equal
              have nameEq : name = g.1 :=
                (Name.beq_iff_eq (m := name) (n := g.1)).mp equal
              exact key nameEq.symm
            have tailHit : gs.lookup name = some v := by
              rw [List.lookup_cons, test] at hit
              exact hit
            obtain ⟨cv, hc, hv⟩ := ih tailRel tailHit
            have targetTest : (name == c.1) = false := by
              apply Bool.eq_false_iff.mpr
              intro equal
              have nameEq : name = c.1 :=
                (Name.beq_iff_eq (m := name) (n := c.1)).mp equal
              have gEq : name = g.1 := nameEq.trans headRel.1
              exact key gEq.symm
            exact ⟨cv, by rw [List.lookup_cons, targetTest]; exact hc, hv⟩

private theorem lookup_none_cache_rel
    {am : AddrMap} {globals : List (Name × Spec.Value .bits32)}
    {caches : List (Name × ConcreteValue)} {name : Name}
    (rel : CachesRel am globals caches) (miss : globals.lookup name = none) :
    caches.lookup name = none := by
  induction globals generalizing caches with
  | nil =>
      cases caches with
      | nil => rfl
      | cons c cs =>
          have impossible := rel.1
          simp at impossible
  | cons g gs ih =>
      cases caches with
      | nil =>
          have impossible := rel.1
          simp at impossible
      | cons c cs =>
          have heads : c.1 = g.1 ∧ SpecValueRel am c.2 g.2 := by
            have h := rel.2 0 (by simp) (by simp)
            change c.1 = g.1 ∧ SpecValueRel am c.2 g.2 at h
            exact h
          have tails : CachesRel am gs cs := by
            refine ⟨by simpa using Nat.succ.inj rel.1, ?_⟩
            intro i h₁ h₂
            have h₁' : i + 1 < (g :: gs).length := by simp [h₁]
            have h₂' : i + 1 < (c :: cs).length := by simp [h₂]
            simpa using rel.2 (i + 1) h₁' h₂'
          have test : (name == g.1) = false := by
            cases h : (name == g.1) with
            | false => rfl
            | true =>
                rw [List.lookup_cons, h] at miss
                cases miss
          have targetTest : (name == c.1) = false := by
            apply Bool.eq_false_iff.mpr
            intro equal
            have nameEq : name = c.1 :=
              (Name.beq_iff_eq (m := name) (n := c.1)).mp equal
            have gEq : name = g.1 := nameEq.trans heads.1
            have testTrue : (name == g.1) = true := Name.beq_iff_eq.mpr gEq
            rw [testTrue] at test
            cases test
          have tailMiss : gs.lookup name = none := by
            rw [List.lookup_cons, test] at miss
            exact miss
          rw [List.lookup_cons, targetTest]
          exact ih tails tailMiss

end FirTalos.HostedSteps
