import FirTalos.Binary.NatDivWrapper

/-! # Recover the worker and its actual callees from a closed decoded binary -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric
open Lean Wasm Fir.LeanIR Fir.Compiler.Contract Fir.Wasm.Emit
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.NatDecisionContract
open FirTalos.Linking FirTalos.Linking.NatDecision FirTalos.Linking.Joint.NatBitwise
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.NatDivLinked
open private bitwiseCoreInstalled_of_mem kept_decode_same callee_mem_of_valid
  from FirTalos.Binary.JointNatBitwise
open private compareCoreInstalled_of_compare callee_trans helperEntry_of_adapt
  exact_of_same_validate from FirTalos.Binary.NatDecisionContract

variable {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat} {q : Bool}

private theorem core (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (frontier : Linker.HeapStart art.linked g)
    (vn : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName)
    (cmp : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.compareName)
    (mn : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName)
    (ba : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName) :
    Nonempty (Core art.linked (translated art.linked rows) g) := by
  have kept := compiled_natDecision_ships compiled
  have vc : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_trans d kept ResidentBigNumeric.validateNaturalFunction
      (by simp [decisionHelpers, decisionInternalHelpers]) vn (by decide +kernel)
  obtain ⟨read⟩ := compareCoreInstalled_of_compare d kept vc cmp
  obtain ⟨_,mVC,sVC⟩ := kept ResidentBigNumeric.validateCommonFunction
    (by simp [decisionHelpers, decisionInternalHelpers]) vc
  obtain ⟨_,mVN,sVN⟩ := kept ResidentBigNumeric.validateNaturalFunction
    (by simp [decisionHelpers, decisionInternalHelpers]) vn
  obtain ⟨idx,fn,atVN,ad,localVN,installedVN⟩ :=
    helperEntry_of_adapt d mVN sVN
      (by rw [exact_of_same_validate d.valid d.closed mVN sVN mVC sVC (Or.inl rfl)]; exact fun _ h => h)
  let validate : NatDecisionCoreInstalled art.linked (translated art.linked rows) :=
    ⟨read,idx,fn,atVN,ad,localVN,installedVN⟩
  have there {name : Name} {i : Nat}
      (call : callIndex? art.linked (.declaration name) = some i) :
      ∃ h ∈ art.linked.functions, h.name = name := by
    obtain ⟨k,_,_,mem,eq,_⟩ := decoded_func_of_callIndex d call
    exact ⟨k,mem,eq⟩
  obtain ⟨B⟩ := bitwiseCoreInstalled_of_mem compiled d frontier vn
    (there read.naturalCountAt) (there read.naturalLowAt) (there read.naturalHighAt) mn ba
  let L := B.base
  have closed := L.closed
  let A : Allocators art.linked (translated art.linked rows) g :=
    ⟨L.memory32,L.allocIdx,L.allocFn,L.allocCall,L.allocAdapted,by simp [closed],
      by simpa [closed] using L.allocFound,
      B.bigAllocIdx,B.bigAllocFn,B.bigAllocCall,B.bigAllocAdapted,by simp [closed],
      by simpa [closed] using B.bigAllocFound⟩
  let M : Makers art.linked (translated art.linked rows) g :=
    ⟨A,L.oneLimbIdx,L.oneLimbFn,L.oneLimbCall,L.oneLimbAdapted,by simp [closed],
      by simpa [closed] using L.oneLimbFound,
      L.core.makeNaturalIdx,L.makeNatFn,L.core.makeNaturalFound,L.makeNatAdapted,by simp [closed],
      by simpa [closed] using L.makeNatFound⟩
  exact ⟨⟨M,validate⟩⟩

set_option maxHeartbeats 900000 in
private theorem calls (q : Bool) :
    let cs := FirTalos.Renaming.callees (worker q).body
    .declaration ResidentBigNumeric.validateNaturalName ∈ cs ∧
    .declaration ResidentBigNumeric.compareName ∈ cs ∧
    .declaration ResidentNumeric.makeNaturalName ∈ cs ∧
    .declaration ResidentBigNumeric.allocateName ∈ cs := by
  cases q <;> decide +kernel

theorem installed {actual : Fir.Wasm.Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (frontier : Linker.HeapStart art.linked g)
    (kept : Kept art.linked.functions [worker q])
    (mem : actual ∈ art.linked.functions) (same : Same (publicFn q) actual) :
    Nonempty (Installed art.linked (translated art.linked rows) g q) := by
  have there : ∃ f ∈ art.linked.functions, f.name = (worker q).name := by
    apply callee_mem_of_valid d.valid d.closed mem
    rw [same.body]
    cases q <;> decide +kernel
  obtain ⟨i,k,fn,km,ks,call,ad,atFn⟩ :=
    kept_decode_same d kept (u := worker q) (by simp) there
  have has {name : Name}
      (h : .declaration name ∈ FirTalos.Renaming.callees (worker q).body) :
      ∃ f ∈ art.linked.functions, f.name = name :=
    callee_mem_of_valid d.valid d.closed km (by rwa [ks.body])
  obtain ⟨vn,cmp,mn,ba⟩ := calls q
  obtain ⟨C⟩ := core compiled d frontier (has vn) (has cmp) (has mn) (has ba)
  have closed : (translated art.linked rows).imports = [] := by simp [translated,d.closed]
  exact ⟨⟨C,i,fn,k,call,ks,ad,by simp [closed],by simpa [closed] using atFn⟩⟩

end FirTalos.Binary.NatDivGeneric
