import FirBlueprint.Targets.ScalarRouting.Visible

/-!
# Scalar routing as a specialization of visible execution

A routing body never dispatches an import. Every reachable pair therefore
retains the original runtime and store. Project the cuts of the same
execution to recover the stronger invariants used for exact readback and
stack growth.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.SourceFuel
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.Scalar

variable {p : ImpureProgram} {e : Name} {xs : Array Value}
    {provider : ConcreteExternalImpl} {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {root : AbiKind} {w : RefinementWitness}
    {s : MachineState} {t : StructuredWasmState Host}

/-- The external policy is immaterial when every call has an internal body. -/
private theorem Body.checked {code} (b : Body p code) (allow : LCNF.Decl .impure → Bool) :
    checkBody p [] code allow = true := by
  induction b with
  | ret => simp [checkBody]
  | call site pos found defn arity _ ih =>
    simp [checkBody, checkSite, site, found, defn, pos, arity, ih]
  | branch _ ih =>
    rw [checkBody]
    refine Bool.and_eq_true_iff.mpr ⟨rfl, Array.all_eq_true'.mpr ?_⟩
    intro alt _
    exact ih alt.val (Array.mem_toList_iff.mpr alt.property)

private theorem Active.noImport (active : Active p s) :
    ¬ Nonempty (PendingImport p sym target hosts rejectExternals root w s t) := by
  rintro ⟨q⟩
  have ready := active.ready
  rw [q.invoke, Ready] at ready
  obtain ⟨_, _, found, code, _⟩ := ready
  have eq := q.rows.found
  rw [q.spec.contextProgram, found] at eq
  cases Option.some.inj eq
  obtain ⟨_, ext⟩ := q.ext.1
  rw [ext] at code
  contradiction

/-- Every cut of a routing run is an internal cut at the original store. -/
theorem Visible.Linked.routing (link : Visible.Linked p e xs rejectExternals provider
    sym target hosts root w s t) (fragment : Fragment p) (init : Active p (initialState p e xs)) :
    LinkedAt p sym target hosts rejectExternals root w {}
      (initialStore sym target.wasmModule provider) s t := by
  obtain ⟨_, steps⟩ := link.reached
  obtain ⟨active, same⟩ := init.after fragment steps
  exact ⟨active, (link.paired.resolve_right active.noImport).2, same,
    link.beforeReply (by rw [same]; rfl)⟩

/-- Select the export once. Both finite and infinite executions come from
the visible simulation, for arbitrary installed providers. -/
theorem Fragment.preserves {c : UnifiedCompilation} {d : LCNF.Decl .impure} {body}
    (fragment : Fragment p) (flow : closureFlowSafeProgram p = true)
    (result : effectiveDeclarationResultKind? d ≠ none)
    (checked : checkUnifiedCompilation p = .ok c)
    (found : p.findDecl? e = some d) (code : d.value = .code body) (pos : 0 < d.params.size) :
    ∃ ks index fn root,
      declarationParameterKinds? p d = some ks ∧ effectiveDeclarationResultKind? d = some root ∧
      Export c e index fn ∧
      ∀ provider xs inputs, freshInputs? p d xs = some inputs →
        Preserves p e c (initialStore c.symbolic c.target.wasmModule provider) index fn root xs inputs := by
  have ok : Visible.Supported p :=
    ⟨fragment.scalar, fun origin => Origin.checked
      (fun found body => (fragment.closed found body).checked _) origin, flow⟩
  obtain ⟨ks, i, fn, root, kinds, abi, row, single, use⟩ :=
    Visible.start ok checked found code pos result
  refine ⟨ks, i, fn, root, kinds, abi, row, ?_⟩
  intro host xs inputs encoded
  have typed := ((freshInputs?_domain kinds).mp ⟨_, encoded⟩).1
  have init := Active.initial found code pos kinds typed
  have law : Visible.Answers p e xs rejectExternals host (witness c) := by
    intro _ _ _ _ _ _ _ _ _ _ called
    cases called
  obtain ⟨arity, s, first, atBody, empty, link⟩ := use xs inputs encoded host rejectExternals
  have step := executeStep_of_coreStep_next rejectExternals first
  have fresh := link.routing fragment init
  refine ⟨fragment, row, ⟨_, found, encoded⟩, init, ⟨_, step, fresh⟩, arity, ?_, ?_, ?_⟩
  · intro u n seen
    unfold runProgram at seen
    rw [Fir.LeanIR.Impure.run, step] at seen
    obtain ⟨k, t, path, live, obs⟩ := link.cut ok law (exhausted_iff.mp seen)
    exact ⟨k, t, path, live.routing fragment init, obs⟩
  · intro fuel obs v done answer
    unfold runProgram at done
    cases fuel with
    | zero => cases done
    | succ fuel =>
      rw [Fir.LeanIR.Impure.run, step] at done
      obtain ⟨last, final, live, same, readback⟩ :=
        Visible.returned checked row single arity ok law link (run_done_sound _ _ fuel _ done) answer
      have cut := live.routing fragment init
      rw [cut.runtime] at same readback
      rw [cut.store] at readback
      exact ⟨same, readback⟩
  · intro src initial
    have start : (afterEntry src).state 0 = s := by
      have h := src.step_next 0
      change executeStep rejectExternals (src.state 0) = .next (src.state 1) at h
      rw [initial] at h
      exact ExecResult.next.inj (h.symm.trans step)
    obtain ⟨dst, entry, k, zero, mono, large, strict, cuts⟩ :=
      link.forever ok law (afterEntry src) start
    have run : Tracks p c.symbolic c.target c.hosts rejectExternals root (witness c)
        (afterEntry src) dst k := by
      refine ⟨fragment, zero, mono, large, ?_, strict, ?_⟩
      · intro j
        rw [start, fresh.runtime, entry]
        exact (cuts j).1.routing fragment init
      · intro j
        exact (cuts j).2.2.resolve_left fun bad =>
          ((cuts j).1.routing fragment init).active.noImport bad.2
    have descent := run.descent (afterEntry src) (code := body)
      (start.symm ▸ atBody) (start.symm ▸ empty)
    exact ⟨dst, entry, ⟨k, run, descent⟩, dst.run_exhausts entry
      (adapterAdapt_hasZeroLoopParams (compilationEquations checked).2.2.1)
      row.internal row.selected⟩

end Fir.Scalar
