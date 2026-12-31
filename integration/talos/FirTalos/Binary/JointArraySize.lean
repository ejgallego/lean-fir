import FirTalos.Binary.ExternalArraySize
import FirTalos.Binary.JointFixedWidth
import FirTalos.Binary.LinkerNatArith
import FirTalos.Binary.StringReadContract

/-!
# `Array.size` as an entry

An example of a primitive that reads the heap. `served` uses the heap relation:
an array that memory represents has fewer than 2^31 elements.

One fact is open: what a step of the linker installs. It is the argument
`installs` of `ArraySize.entry`, and it is about the linker only.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ArraySize

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalWords
open FirTalos.ResidentArrayReads
open private applyStep isTailCallStep from Fir.Wasm.Emit.ResidentLinker

open private still_of_isNoGlobalList from FirTalos.Binary.LinkerFixedWidth

open private residentNumeric_extName_eq from FirTalos.Binary.LinkerNatArith
open private boundsFunctions_names_list from FirTalos.Binary.BinaryPureBridge

theorem sizer_free : Linker.Free sizer.name := by
  have here : sizer.name = `fir_ext_Array_size := residentNumeric_extName_eq "Array" "size" "Array_size"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have one : ResidentArray.externalName `Array.get!InternalBorrowed = .mkSimple "fir_ext_Array_get!InternalBorrowed" :=
    residentNumeric_extName_eq "Array" "get!InternalBorrowed" "Array_get!InternalBorrowed"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have two : ResidentArray.externalName `Array.get!Internal = .mkSimple "fir_ext_Array_get!Internal" :=
    residentNumeric_extName_eq "Array" "get!Internal" "Array_get!Internal"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have three : ResidentArray.externalName `Array.set! = .mkSimple "fir_ext_Array_set!" :=
    residentNumeric_extName_eq "Array" "set!" "Array_set!"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [here]
  refine ⟨by decide +kernel, by decide +kernel, fun f mem eq => ?_⟩
  have names : f.name ∈ (ResidentArray.boundsFunctions none).toList.map (·.name) :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr mem)
  rw [boundsFunctions_names_list, one, two, three, eq] at names
  revert names
  decide

/-- The declaration of `Array.size` in the source. -/
def Typed (m : Spec.Module) (n : Name) : Prop :=
  n = `Array.size ∧ ∃ d attr a p, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧ d.params = #[a, p] ∧ ImpureType.ofExpr? a.type = some .erased ∧
    p.borrow = true ∧ ImpureType.ofExpr? d.type = some .tagged

theorem answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry) {tables : ClosureTables}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    (t : Typed m q.name) (wf : q.wellFormed m) (typed : q.typed h = true) (live : LiveArgs h q.args)
    (mem : MemRel true tables h s am) :
    ∃ n p, ∀ w, tablePrimitives.meaning q h w = .ok (.object (.tagged n p)) h w none := by
  obtain ⟨name, d, attr, a, p, found, ext, quiet, ps, erased, lent, ret⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have pub : q.publicIO = false := io.symm.trans (prog.priv _ d found _ ext quiet)
  have owned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found, name]; rfl
  have res : q.result = .tagged := Option.some.inj (result.symm.trans ret)
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  rw [params, ps] at size each
  obtain ⟨x, y, args⟩ : ∃ x y, q.args = #[x, y] := by
    rcases eq : q.args with ⟨l⟩
    rw [eq] at size
    match l, size with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  have xs := each (a, x) (by simp [args])
  obtain ⟨ty, v, ety, chk⟩ := xs
  cases Option.some.inj (erased.symm.trans ety)
  have xnone : x.loc?.isNone = true := by
    cases x with
    | object r => cases r <;> simp [Spec.checkedValue, Spec.ensure, Spec.Value.loc?] at chk ⊢; cases chk
    | _ => rfl
  have admitted : Spec.ArgType.admits h y .array = true := by
    simp only [Spec.Request.typed, pub, name, Spec.argTypes, args, Bool.false_or, Bool.and_eq_true] at typed
    simpa [Spec.ArgType.admits] using typed.1.1
  obtain ⟨l, c, zs, rfl, at_, obj⟩ : ∃ l c zs, y = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .array zs := by
    unfold Spec.ArgType.admits Spec.ArgType.admits.kind at admitted
    cases y with
    | object r =>
      cases r with
      | heap l =>
        cases at_ : h[l]? with
        | none => simp [at_] at admitted
        | some c =>
          cases obj : c.object with
          | array zs => exact ⟨l, c, zs, rfl, at_, obj⟩
          | _ => simp [at_, obj] at admitted
      | _ => simp at admitted
    | _ => simp at admitted
  have alive : c.live = true := by
    obtain ⟨c', at', live'⟩ := live l (.root (v := .object (.heap l)) (by simp [args]) rfl)
    cases at_.symm.trans at'
    exact live'
  have fits : zs.size ≤ WordSize.bits32.maxTaggedPayload := by
    obtain ⟨addr, _, _, hdr, _, _, _, rel⟩ := mem.heap.live l c at_ alive
    unfold ObjectRel at rel
    rw [obj] at rel
    obtain ⟨_, _, _, le, _, bytes, _⟩ := rel
    have lt := hdr.allocationBytes.toNat_lt
    have most : WordSize.bits32.maxTaggedPayload = 2147483647 := by decide
    have slot : target.semanticSlotBytes = 4 ∨ target.semanticSlotBytes = 8 := by decide
    rw [bytes] at lt
    unfold residentArrayAllocationBytes align8 at lt
    rw [most]
    rcases slot with e | e <;> rw [e] at lt <;> omega
  have found : arrayAt h (.object (.heap l)) = some zs := by
    obtain ⟨_, _, _, _⟩ := c
    simp only at alive obj
    subst alive obj
    simp only [arrayAt, at_]
  refine ⟨zs.size, fits, fun w => ?_⟩
  have xn : x.loc? = none := by simpa using xnone
  simp only [tablePrimitives, Contract.Primitives.select, name, show isArrayRead `Array.size = true from rfl, ↓reduceIte]
  show arrayMeaning q h w = _
  simp [arrayMeaning, allLent, params, ps, args, xn, lent, name, readOp, find, sourceReader, found, admits, owned,
    res, finish, counted]
  have fits' : zs.size ≤ maxImmediatePayload := fits
  simp [fits']

/-- Why `Served.total` asks for a represented heap: Lean's type admits this
array, and the table refuses its size. -/
theorem too_large : admits .owned .tagged (.count (α := Unit) (2 ^ 31) false) = false := by decide

theorem host_keeps {m : Spec.Module} {args : Array ConcreteValue} {s t : MemoryState} {w z : Nat} {x : ConcreteValue}
    {e : Option Observed} (ok : arrayHost m `Array.size args s w = .ok x t z e) : t = s := by
  unfold arrayHost at ok
  split at ok
  · cases ok
  split at ok
  case isFalse => cases ok
  split at ok
  · cases ok
  next r eq =>
  split at ok
  case isFalse => cases ok
  have count : ∃ n b, r = .count n b := by
    simp only [readOp, Option.bind_some] at eq
    unfold find at eq
    split at eq
    all_goals first
      | cases eq
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq; exact ⟨_, _, rfl⟩)
      | contradiction
  obtain ⟨n, b, rfl⟩ := count
  cases b <;> simp only [arrayAnswer] at ok
  all_goals first
    | (split at ok <;> cases ok; rfl)
    | (cases ok; rfl)

theorem served : Served tablePrimitives tableHost Typed where
  total w prog t wf typed live _ mem := let ⟨_, _, eq⟩ := answers prog t wf typed live mem; ⟨_, _, eq w⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live _ mem vals ok := by
    have eq' : tablePrimitives.meaning q h w = arrayMeaning q h w := by
      simp only [tablePrimitives, Contract.Primitives.select, t.1, show isArrayRead `Array.size = true from rfl, ↓reduceIte]
      rfl
    have host : tableHost m q.name args s w = arrayHost m q.name args s w := by
      simp only [tableHost, t.1, show isArrayRead `Array.size = true from rfl, ↓reduceIte]
    rcases arrayHost_agrees m w wf live mem.heap vals with ⟨r, src, _⟩ | ⟨v', k, r, x, t', src, tgt, _, _, val, _⟩
    · rw [← eq', ok] at src; cases src
    · obtain ⟨n, le, known⟩ := answers prog t wf typed live mem
      have ok' := (known w).symm.trans ok
      cases ok'
      rw [← eq', ok] at src
      cases src
      have same := host_keeps (t.1 ▸ tgt)
      subst same
      exact .inr ⟨x, t', am, host.trans tgt, Nat.le_refl _, .refl _, mem, val, Nat.le_refl _, Nat.le_add_right _ _⟩

/-- Both forms of the helper that the linker can install. -/
def Helper (n : Name) (f : Fir.Wasm.Function) : Prop := n = `Array.size ∧ (f = sizer ∨ f = trustedSizer)

/-- **The entry of `Array.size`.** One fact is missing in FirTalos: what a step
of the linker installs. It is the premise, and it is about the linker only. -/
noncomputable def entry
    (installs : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → Installs Helper `Array.size s) :
    HelperEntry tablePrimitives tableHost :=
  .plain (· = `Array.size) Typed Helper
    (own := fun t => t.1)
    (names := by rintro n rfl ⟨s, eq⟩; cases eq)
    (ordinary := by
      rintro m n d attr ⟨_, d', attr', _, _, found', ext', ok, _⟩ found ext
      cases Option.some.inj (found'.symm.trans found)
      cases ext'.symm.trans ext
      exact ok)
    (free := by rintro n f _ ⟨_, rfl | rfl⟩ <;> exact sizer_free)
    (still := by rintro n f _ ⟨_, rfl | rfl⟩ <;> exact still_of_isNoGlobalList 8 _ (by decide +kernel))
    (installs := by rintro n rfl s nc light; exact installs s nc light)
    served
    (fun m tables => liveTarget m tables (arrayHost m))
    (agrees := by
      rintro m entry tables n p ⟨rfl, _⟩ args s w
      by_cases here : TypedCall m tables `Array.size args s
      · left
        obtain ⟨q, h, am, eq, wf, _, live, _, mem, vals⟩ := id here
        have there : LiveCall m tables `Array.size args s := ⟨q, h, am, eq, wf, live, mem, vals⟩
        simp only [typedTarget, here, liveTarget, there, ↓reduceIte, tableHost, show isArrayRead `Array.size = true from rfl]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩)
    (operation := by
      rintro mod entry entries art hosted before n f l p ok imports ⟨rfl, d, attr, a, q, found, ext, core, _, _, _, ret⟩ ⟨_, row⟩
      refine size_helper_operation row ?_
      show hosted.symbolic.imports.all sizeImport = true
      rw [imports.same]
      refine sizeImport_of_source p.accepted ok fun d' attr' found' ext' => ?_
      cases Option.some.inj (found.symm.trans found')
      cases ext.symm.trans ext'
      exact ⟨core, ret⟩)

/-- Two families in one table. -/
noncomputable def both
    (installs : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → Installs Helper `Array.size s) :
    HelperEntry tablePrimitives tableHost :=
  Fixed.entry.union (entry installs) (by
    rintro _ ⟨n, rfl, supp⟩ ⟨_, eq, size⟩
    cases eq
    subst size
    exact absurd (Fixed.not_read supp.1) (by decide))

end FirTalos.Linking.Joint.ArraySize
