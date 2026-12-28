import Fir.Compiler.NatBankPlan
import FirTalos.Binary.NatBankFrame

/-!
# Framing a retained helper in a shared arithmetic layout

Each finalized plan supplies the marker and the report bounds. A division
footprint also fits a module that retains power. The frame only concerns
the public store. It does not permit overwriting another live temporary.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Headroom

open Wasm Fir.Compiler.NatBanks Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Resident.Reuse FirTalos.Concrete FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode

theorem BankWrites.widen {small large : Area} {before after : Wasm.Mem}
    (writes : BankWrites small before after) (fits : small.limit ≤ large.limit) :
    BankWrites large before after := by
  refine ⟨writes.pages, fun i h => writes.frame i ?_⟩
  exact h.imp_right (Nat.le_trans fits)

variable {plan : Plan} {bytes : ByteArray} {rows : List Wasm.Function} {n : Wasm.Module}
  {T : Table} {g world0 : Nat} {dispatch : ClosureDispatchTable}
  {descriptors : ClosureDescriptorTable} {a : Store Host} {b : Store Unit}
  {mem : Wasm.Mem} {f : Fir.Wasm.Function}

theorem planned_report (decoded : Decoded plan.linked bytes rows n) :
    (reportDescriptor n).start = plan.descriptor.start ∧
    (reportDescriptor n).finish = plan.descriptor.finish := by
  obtain ⟨lo, hi⟩ := reportDescriptor_eq_linked decoded
  rw [lo, hi, ResidentPanicReport.Descriptor.finish, plan.start, plan.size,
    linkedReportFinish, linkedReportStart, plan.marked]
  cases plan.area with
  | none => decide
  | some area => cases area <;> decide

open ResidentNatArithmetic

theorem division_preserves_room (row : f ∈ plan.linked.functions)
    (name : f.name = divGenericName ∨ f.name = modGenericName)
    (decoded : Decoded plan.linked bytes rows n)
    (room : RoomStore n T (linkedReportFinish plan.linked) g world0 dispatch descriptors a b)
    (writes : BankWrites .division b.mem mem) :
    RoomStore n T (linkedReportFinish plan.linked) g world0 dispatch descriptors a {b with mem} := by
  obtain ⟨area, selected, fits⟩ := plan.division row name
  exact decoded_roomStore_after_banks (plan.marked.trans (congrArg segments selected))
    decoded room (writes.widen fits)

theorem power_preserves_room (row : f ∈ plan.linked.functions)
    (name : f.name = powFunction.name)
    (decoded : Decoded plan.linked bytes rows n)
    (room : RoomStore n T (linkedReportFinish plan.linked) g world0 dispatch descriptors a b)
    (writes : BankWrites .power b.mem mem) :
    RoomStore n T (linkedReportFinish plan.linked) g world0 dispatch descriptors a {b with mem} :=
  decoded_roomStore_after_banks (plan.marked.trans (congrArg segments (plan.power row name)))
    decoded room writes

end FirTalos.Linking.Headroom
