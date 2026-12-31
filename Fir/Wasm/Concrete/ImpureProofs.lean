module

public import Fir.Wasm.Concrete.Layout
public import Fir.Wasm.Concrete.Refinement
public import Fir.Wasm.Concrete.Memory
public import Fir.Wasm.Concrete.HeaderCorrectness
public import Fir.Wasm.Concrete.AllocationCorrectness
public import Fir.Wasm.Concrete.FrontierCorrectness
public import Fir.Wasm.Concrete.Runtime
public import Fir.Wasm.Concrete.ClosureRuntime
public import Fir.Wasm.Concrete.ClosureCorrectness
public import Fir.Wasm.Concrete.ClosureHeapCorrectness
public import Fir.Wasm.Concrete.ClosureAllocationCorrectness
public import Fir.Wasm.Concrete.ClosureProjectionCorrectness
public import Fir.Wasm.Concrete.ObjectFieldsCorrectness
public import Fir.Wasm.Concrete.FreshAllocationCorrectness
public import Fir.Wasm.Concrete.HeapRefinement
public import Fir.Wasm.Concrete.ArrayAllocationCorrectness
public import Fir.Wasm.Concrete.ArrayHeapCorrectness
public import Fir.Wasm.Concrete.ArrayMutationCorrectness
public import Fir.Wasm.Concrete.ArrayCopyCorrectness
public import Fir.Wasm.Concrete.ArrayAdmissionCorrectness
public import Fir.Wasm.Concrete.NaturalAllocationCorrectness
public import Fir.Wasm.Concrete.IntegerAllocationCorrectness
public import Fir.Wasm.Concrete.ImmediateTagCorrectness
public import Fir.Wasm.Concrete.NaturalDispatchCorrectness
public import Fir.Wasm.Concrete.ConstructorAllocationCorrectness
public import Fir.Wasm.Concrete.ConstructorHeapCorrectness
public import Fir.Wasm.Concrete.ProjectionCorrectness
public import Fir.Wasm.Concrete.TagMutationCorrectness
public import Fir.Wasm.Concrete.FieldMutationCorrectness
public import Fir.Wasm.Concrete.ScalarMutationCorrectness
public import Fir.Wasm.Concrete.BoxingCorrectness
public import Fir.Wasm.Concrete.SharingCorrectness
public import Fir.Wasm.Concrete.ReferenceCountCorrectness
public import Fir.Wasm.Concrete.ReleasedBlockReuseCorrectness
public import Fir.Wasm.Concrete.ClosureOwnershipCorrectness
public import Fir.Wasm.Concrete.OwnershipFrameCorrectness
public import Fir.Wasm.Concrete.ClosureApplicationCorrectness
public import Fir.Wasm.Concrete.MutationHeapCorrectness
public import Fir.Wasm.Concrete.ObjectMutationCorrectness
public import Fir.Wasm.Concrete.ReuseMemoryCorrectness
public import Fir.Wasm.Concrete.ResetReuseCorrectness
public import Fir.Wasm.Concrete.GlobalCorrectness
public import Fir.Wasm.Concrete.PersistenceCorrectness
public import Fir.Wasm.Concrete.ExternalCorrectness
public import Fir.Wasm.Concrete.FaultCorrectness

/-!
The concrete runtime proofs for the Impure interpreter. Import this subset
when the Wasm32 specification heap and its compiler proofs are unnecessary.
-/

@[expose] public section
