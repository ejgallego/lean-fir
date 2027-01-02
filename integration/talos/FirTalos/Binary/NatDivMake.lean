import FirTalos.Binary.NatDivReturns

/-! # Exact one-limb returns via the installed makeNatural helper -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLinked
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Linking.FixedWidthNat
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open private limbPairValue_of_u64 writeOneLimbNaturalBytes_eq_writeNaturalBytes
  from FirTalos.Binary.LinkerNatMulDiv

structure Makers (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat)
    extends Allocators sm n g where
  one : Nat
  oneFn : Wasm.Function
  oneAt : callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some one
  oneAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneFn
  oneLocal : n.imports[one]? = none
  oneInstalled : n.funcs[one - n.imports.length]? = some oneFn
  make : Nat
  makeFn : Wasm.Function
  makeAt : callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some make
  makeAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeFn
  makeLocal : n.imports[make]? = none
  makeInstalled : n.funcs[make - n.imports.length]? = some makeFn

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
  {host : Store Host} {st next : Store Unit} {a b : Word32}
  {x y z : Nat} {Q P : Assertion Unit} {rest : Program} {ls : Locals}

theorem Outcome.weaken {H : Allocators sm n g} (h : Outcome H host st a b x y z Q)
    (ret : ∀ t v, Q (.Return t [.i32 v]) → P (.Return t [.i32 v]))
    (trap : ∀ t msg, Q (.Trap t msg) → P (.Trap t msg)) :
    Outcome H host st a b x y z P := by
  unfold Outcome at *
  split at h
  next small => rw [ite_eq_left small]; exact ret _ _ h
  next big =>
    rw [ite_eq_right big]
    rcases h with ⟨t,out,r,l,m,nz,bound,cap,run,k⟩ | ⟨miss,room,k⟩
    · exact .inl ⟨t,out,r,l,m,nz,bound,cap,run,ret _ _ k⟩
    · exact .inr ⟨miss,room,trap _ _ k⟩

def retype : Program := [.extendUI32, .wrapI64, .ret]

theorem retype_wp {v : UInt32} (vals : ls.values = [.i32 v]) (k : Q (.Return st [.i32 v])) :
    wp n (retype ++ rest) Q st ls {} := by
  have eq : UInt32.ofNat ((UInt64.ofNat v.toNat).toNat % 2^32) = v := by
    apply UInt32.toNat_inj.mp
    have := v.toNat_lt
    change v.toNat % 2^64 % 2^32 % 2^32 = v.toNat
    omega
  simp only [retype, List.cons_append, List.nil_append, wp_extendUI32_cons, vals,
    wp_wrapI64_cons, eq, wp_ret_cons]
  exact k

theorem make_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    {low high : UInt32} (values : ls.values = [.i32 high, .i32 low])
    (pair : limbPairValue low high = z)
    (k : Outcome H.toAllocators host st a b x y z Q) :
    wp n (.call H.make :: (retype ++ rest)) Q st ls {} := by
  subst z
  have count : limbs (limbPairValue low high) = 1 := by
    rw [limbs, naturalLimbs, dite_eq_left (limbPairValue_lt_uint64 low high)]
    rfl
  unfold Outcome at k
  split at k
  next small =>
    have h : low.toNat < 2147483648 ∧ high.toNat = 0 := by
      unfold limbPairValue UInt32.size at small
      omega
    have eq : high = 0 := UInt32.toNat_inj.mp h.2
    subst high
    have run := makeNatural_immediate (tail := []) (b := st) H.makeAdapted H.oneAt
      H.makeLocal H.makeInstalled h.1
    rw [List.append_nil, ← values] at run
    apply wp_call_tw run
    rintro _ _ ⟨rfl,rfl⟩
    apply retype_wp rfl
    simpa only [Word32.encodeImmediate, limbPairValue, UInt32.toNat_zero, Nat.mul_zero,
      Nat.add_zero, Nat.mul_comm 2] using k
  next big =>
    have large : maxImmediatePayload < limbPairValue low high := by
      unfold maxImmediatePayload; omega
    rw [count] at k
    rcases k with ⟨t,out,_,_,_,_,bound,cap,run,ok⟩ | ⟨miss,room,accept⟩
    · have h40 : out.toNat + 40 ≤ UInt32.size := by omega
      have one := terminatesWith_allocateOneLimb_of_alloc (tail := []) (low := low) (high := high)
        H.oneAdapted H.rawAt H.oneLocal H.oneInstalled run (by unfold wasmPageBytes; omega) h40
      have make := makeNatural_large_of_oneLimb (tail := []) H.makeAdapted H.oneAt H.makeLocal
        H.makeInstalled large one
      rw [List.append_nil, ← values] at make
      apply wp_call_tw make
      rintro _ _ ⟨rfl,rfl⟩
      apply retype_wp rfl
      rwa [writeOneLimbNaturalBytes_eq_writeNaturalBytes _ _ _ _ h40]
    · have raw := allocBlock_storeView_oom (bytes := 40) sv base H.rawAdapted H.rawLocal
        H.rawInstalled H.memory32 miss (by decide) (by decide) (by decide) room
      have one := allocateOneLimb_oom (low := low) (high := high) (tail := []) H.oneAdapted
        H.rawAt H.oneLocal H.oneInstalled raw
      have make := makeNatural_large_oom (tail := []) H.makeAdapted H.oneAt H.makeLocal
        H.makeInstalled large one
      rw [List.append_nil, ← values] at make
      exact wp_call_trap make accept

def return64 (i make : Nat) : Program :=
  [.localGet i, .wrapI64, .localGet i, .constI64 32, .shrUI64, .wrapI64, .call make] ++ retype

theorem return64_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    {i : Nat} {d : UInt64} (read : ls.get i = some (.i64 d)) (empty : ls.values = [])
    (eq : d.toNat = z) (k : Outcome H.toAllocators host st a b x y z Q) :
    wp n (return64 i H.make ++ rest) Q st ls {} := by
  have read' : (Locals.mk ls.params ls.locals [.i32 (UInt32.ofNat (d.toNat % 2^32))]).get i =
      some (.i64 d) := read
  simp only [return64, List.cons_append, List.nil_append,
    wp_localGet_cons, read, empty, wp_wrapI64_cons, read', wp_constI64_cons, wp_shrUI64_cons]
  exact make_wp H sv base rfl ((limbPairValue_of_u64 d).trans eq) k

end FirTalos.Binary.NatDivLinked
