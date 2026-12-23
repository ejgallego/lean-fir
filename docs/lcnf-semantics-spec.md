# Final Impure LCNF Semantics Specification (FIR v2 Draft)

- **Status:** Phase 1 draft for review by Astra, Claude, maintainer, and FRO colleagues (`Lean → Final Impure LCNF`).
- **Compiler Baseline:** Pinned Lean `v4.37.0-rc2` (`97c12b4b3a30da846df0acb6ea9bedffa21428ea`), specifically `Lean/Compiler/LCNF/Basic.lean` and `Lean/Compiler/LCNF/EmitC.lean`.
- **Purpose:** Define a single, word-size-parametric, sound operational semantics and structural well-formedness contract for Final Impure LCNF (`LCNF.Phase.impure`) that serves simultaneously as:
  1. The **target semantics** for FRO's `Lean → Final Impure LCNF` correctness proof; and
  2. The **source semantics** for FIR's `Final Impure LCNF → Talos Wasm → Emitted/Linked Wasm` correctness proof.

---

## 1. Summary of Defects in the Current FIR Semantics (`Fir/LeanIR/`)

Auditing `Fir/LeanIR/{Phase,Hygiene,Interpreter,PassCorrectness,Runtime/*}.lean` against Lean `v4.37.0-rc2`'s `EmitC.lean` and all 41 `FIR-BUG-impure-*` / `FIR-BUG-wasm-*` cards identified **14 concrete semantic defects** (7 P0 blockers, 7 P1 gaps):

| Pri | Area | Current FIR Defect | Evidence / Impact |
|---|---|---|---|
| **P0** | **`box` / `unbox` typing** | `unbox` on `.heap` (`Runtime/Execution.lean:289-292`) ignores both stored and requested type; `box` (`Execution.lean:263-281`) never checks that `value` matches `type` or that `type` is scalar. | `UnboxRefutation` disproves `P_success` for every `ExternalSpec`; `UnboxSupported` is uninhabited (`FIR-BUG-wasm-none-unbox-static-admission`). |
| **P0** | **Word-size hardcoding** | `maxTaggedPayload := 2^63 - 1`, `Value.usize : UInt64`, and tagged `box UInt32` hardcode 64-bit Lean. On 32-bit targets (wasm32), `LEAN_MAX_SMALL_NAT = 2^31 - 1`, `size_t` is 32-bit, and `lean_box_uint32` allocates on the heap. | Word size leaks into observable `isShared` / `reset`; forces promoted-tag hacks (`FIR-BUG-wasm-none-usize-target-width-contract`, `promoted-tag-aliasing`). |
| **P0** | **`sproj` / `sset` coordinates & byte model** | First `Nat` argument is misnamed `width` throughout FIR; in Lean `EmitC.lean:518-525,621-623,853-855`, it is **`i` = fixed word-slot index (`sizeof(void*)*i + offset`)**, while width/type comes from `decl.type` / `ty`. Furthermore, FIR stores scalars in an unordered `(width, offset)` alist, omits `info.ssize`, and ignores `decl.type`/`ty`. | Overlapping writes retain stale values; `sproj` returns wrong scalar type; uninitialized reads diverge (`FIR-BUG-wasm-none-scalar-slot-layout-contract`, `uninitialized-scalar-projection`). |
| **P0** | **`reset` / `reuse` & mutation exclusivity** | `reuse` never checks old-vs-new layout capacity, never checks exclusivity (`!persistent ∧ rc == 1`), allows double-reuse, zeroes `usizeFields`/clears `scalarFields` (whereas `EmitC.lean:601-611` preserves them), and returns `.heap` for nullary `info`. `oset`/`uset`/`sset`/`setTag`/`del` also omit exclusivity checks. | Forced ad-hoc `ReuseCapacityFacts`; allows mutating shared/persistent cells (`FIR-BUG-wasm-none-reuse-capacity-semantic-gap`, `reuse-retained-token-ordinary`, `reset-cleared-object-protocol`). |
| **P0** | **`jp` / `jmp` lexical scoping** | `Interpreter.lean:255-268` executes `jmp` in jump-site `env` and jump-site `joins` instead of defining `(env, joins)`, permitting dynamic capture and self-recursive `jp` (contradicting `Hygiene.lean:96` and Wasm `.block` in `Lower.lean:2457`, while `WellFormed.lean:472` accidentally permits self-recursive `jp`). | Unsound scope/alpha properties; invalid Wasm emission on self-recursive joins. |
| **P0** | **Checked `inc`/`dec` on `.erased`** | `incValue` and `decValueOnce` (`Runtime/Heap.lean:126,167`) fault with `.expectedObject` on `.erased` even when `check = true`, whereas Lean C emits `lean_box(0)` (no-op under `lean_inc`/`lean_dec`) and concrete Wasm treats sentinel `0` as no-op. | Source faults on valid polymorphic container projections (`FIR-BUG-wasm-none-erased-projection-checked-dec`). |
| **P0** | **`ExternalSpec` & trace aliasing** | `ExternalResponse` replaces entire `heap`/`nextLocation`/`world` with no framing, monotonicity, or address parametricity; `ExternalSpec` omits failures (causing relational `Step` to get stuck while `executeStep` faults); `ExternalRequest` drops `param.borrow`; `ExternalEvent` stores mutable `Location`s inspected post-mortem. | Makes dead-allocation elimination false (`FIR-BUG-impure-none-external-spec-address-parametricity`); mutating an arg after an external call corrupts its recorded event; `Int` encoding disagrees (`external-int-response-contract`). |
| **P1** | **Nullary declaration caching** | `Interpreter.lean` caches all `args.isEmpty` calls lazily and marks them persistent, bypassing cache on over-application (`args.size > 0`), mismatching direct export entry (`FIR-BUG-wasm-none-export-entry-cache-mismatch`), and conflating Lean's three nullary classes (`EmitC.lean:625-636,988-1006`: simple ground, lazy `_closed_*`, eager module init). | Forced `UnifiedFragment` and `ScalarRouting` to ban all nullary entries. |
| **P1** | **`.fap` arity & `.closure.arity`** | `invokeDecl` allows `.fap` to under-apply (allocating a closure) or over-apply, whereas Lean Final Impure LCNF requires `.fap` saturated, `.pap` under-saturated, and `.fvar` (`args.size > 0`) for closure apply (`EmitC.lean:674-675`). `invokeClosure` ignores `HeapObject.closure.arity`. | Ambiguous calling convention boundary between `.fap`, `.pap`, and `.fvar`. |
| **P1** | **`void`/`erased` parameter discipline** | Source binds/captures live heap pointers at `void`/`erased` parameter slots (changing `isShared`), while `Lower.lean` erases them to `0`. | `FIR-BUG-wasm-none-observable-void-operand`. |
| **P1** | **`getTag` & `cases` normalization** | `getTag` accepts `Float32`/`Float64` raw bits as constructor tags; `chooseAlt` searches past `.default` and ignores duplicate `cidx`. | Diverges from Lean `EmitC.lean:865-891` and `WellFormed.lean:445`. |
| **P1** | **`inc`/`dec` `amount == 0` & `dec.objs?`** | `incValue` with `amount = 0` checks liveness; `decValue` with `amount = 0` is an unchecked no-op. `EmitC.lean:828` asserts `dec` has `n == 1`. | Asymmetric RC corner cases. |
| **P1** | **`Heap` WF & `array.capacity`** | `Heap := List (Location × HeapCell)` allows duplicate keys; `HeapObject.array` exposes unobservable `capacity` in `HeapObjectRel`; `markPersistent` silently skips dead children while `decLocation` faults. | Proof boilerplate around "first match" and dead-child recovery (`FIR-BUG-wasm-none-persistence-dead-child-refinement`). |
| **P1** | **`ObservationRel` & behavioral spec** | `SamePhaseCorrect` uses literal equality (not `ObservationRel`); `HeapObjectRel` compares `scalarFields` as ordered lists; `RuntimeFaultRel.same` breaks renaming coherence on location-bearing faults; no unified divergence/safe-source refinement contract. | Blocks clean composition with FRO pass proofs and whole-program refinement. |

---

## 2. Target Architecture Parameter (`WordSize`)

Lean's Final Impure LCNF AST is already word-size parametric (`CtorInfo.size`, `usize`, `ssize`, `uproj`/`uset`, `sproj`/`sset`). The operational semantics is parameterized by one discrete target word size:

```lean
inductive WordSize where
  | bits32
  | bits64
  deriving DecidableEq, Repr

def WordSize.bits : WordSize → Nat
  | .bits32 => 32
  | .bits64 => 64

def WordSize.wordBytes : WordSize → Nat
  | .bits32 => 4
  | .bits64 => 8

def WordSize.maxTaggedPayload : WordSize → Nat
  | .bits32 => 2^31 - 1
  | .bits64 => 2^63 - 1

def WordSize.smallIntMin : WordSize → Int
  | .bits32 => -(2^30)
  | .bits64 => -(2^31)

def WordSize.smallIntMax : WordSize → Int
  | .bits32 => 2^30 - 1
  | .bits64 => 2^31 - 1
```

**Architecture-dependent rules (all isolated here):**
1. **`USize` domain:** `USizeVal (arch : WordSize) := BitVec arch.bits` (32-bit on `bits32`, 64-bit on `bits64`).
2. **Small `Nat` representation:** `n ≤ arch.maxTaggedPayload` is immediate `.object (.tagged n)`; `n > arch.maxTaggedPayload` is heap `.natural n`.
3. **Scalar boxing representation (`boxIsTagged arch : ScalarType → Bool`):**
   - `uint8`, `uint16`: **always tagged** (`true` on both `bits32` and `bits64`).
   - `uint32`: **tagged on `bits64`, heap-allocated on `bits32`** (matching `lean_box_uint32` in Lean's `lean.h`).
   - `uint64`, `usize`, `float32`, `float`: **always heap-allocated** (`false` on both `bits32` and `bits64`).
4. **FRO & Multi-Target FIR Instantiation:** FRO proves `Lean → Final Impure LCNF` parametrically in `arch` (covering both `bits32` and `bits64`). FIR keeps its source semantics, `TypedImpureProgram`, and top-level behavioral refinement / simulation theorem infrastructure parametric in `arch` and backend target: it completes the first full backend proof at `arch = .bits32` (native Wasm32, eliminating promoted-tag workarounds), and preserves clean reuse of the exact same `arch = .bits64` semantics and theorem infrastructure for future **`arm64`** and **`x86_64`** backends (as well as 64-bit C / differential oracle checks).

---

## 3. Finite Types, Values, and Heap Model

### 3.1 Finite `ImpureType` and `ScalarType`

Dynamic semantics never calls `Expr.eqv` or `beqScalarType`. All type annotations in well-formed programs classify through a total function `ImpureType.ofExpr? : Expr → Option ImpureType`:

```lean
inductive ScalarType where
  | uint8 | uint16 | uint32 | uint64 | usize | float32 | float
  deriving DecidableEq, Repr

def ScalarType.byteWidth (arch : WordSize) : ScalarType → Nat
  | .uint8   => 1
  | .uint16  => 2
  | .uint32  => 4
  | .uint64  => 8
  | .usize   => arch.wordBytes
  | .float32 => 4
  | .float   => 8

inductive ImpureType where
  | object | tagged | tobject | erased | void
  | scalar (ty : ScalarType)
  deriving DecidableEq, Repr
```

### 3.2 Semantic Values

```lean
abbrev Location := Nat

inductive ObjectRef (arch : WordSize) where
  | tagged (payload : Nat) (bound : payload ≤ arch.maxTaggedPayload)
  | heap (location : Location)

inductive ScalarValue (arch : WordSize) where
  | uint8 (v : UInt8)
  | uint16 (v : UInt16)
  | uint32 (v : UInt32)
  | uint64 (v : UInt64)
  | usize (v : BitVec arch.bits)
  | float32 (bits : UInt32)
  | float64 (bits : UInt64)

def ScalarValue.type : ScalarValue arch → ScalarType
  | .uint8 _   => .uint8
  | .uint16 _  => .uint16
  | .uint32 _  => .uint32
  | .uint64 _  => .uint64
  | .usize _   => .usize
  | .float32 _ => .float32
  | .float64 _ => .float

inductive Value (arch : WordSize) where
  | object (ref : ObjectRef arch)
  | scalar (v : ScalarValue arch)
  | erased
  | reuseToken (loc? : Option Location)
```

*(Note: unifying `USize` into `ScalarValue.usize` removes the duplicate `.usize` vs `.scalar` branching across `box`, `unbox`, and `getTag`.)*

### 3.3 Heap Objects, Layout, and `HeapWF`

```lean
structure CtorLayout where
  numObjs : Nat
  numUSizes : Nat
  scalarBytes : Nat
  deriving DecidableEq, Repr

structure ConstructorObject (arch : WordSize) where
  tag : Nat
  objectFields : Array (Value arch)
  usizeFields : Array (Option (BitVec arch.bits))
  scalarBytes : Array (Option UInt8)

inductive HeapObject (arch : WordSize) where
  | ctor (obj : ConstructorObject arch)
  | resetSlot (oldTag : Nat) (layout : CtorLayout)
      (usizeFields : Array (Option (BitVec arch.bits)))
      (scalarBytes : Array (Option UInt8))
  | closure (fn : Name) (arity : Nat) (fixed : Array (Value arch))
  | boxed (value : ScalarValue arch)          -- stored type = value.type
  | string (value : String)
  | natural (value : Nat)                     -- invariant: value > arch.maxTaggedPayload
  | integer (value : Int)                     -- invariant: outside [smallIntMin, smallIntMax]
  | byteArray (value : ByteArray)
  | array (elements : Array (Value arch))     -- capacity omitted (allocator detail)
  | opaque (typeName : Name)

structure HeapCell (arch : WordSize) where
  object : HeapObject arch
  rc : Nat
  persistent : Bool
  live : Bool
```

**Maintained Heap Well-Formedness (`HeapWF arch rt`):**
1. **Unique keys & frontier:** Every `Location` appears at most once in `rt.heap` (finite map `Location → Option (HeapCell arch)` with domain `< rt.nextLocation`).
2. **RC / Persistence / Sticky-Freeze coherence (`lean.h:151-160,419-420,642-648,658-725`):** For every live cell, distinguish `persistent` (`rc = 0`, global/constant) and `frozen` (`rc` saturated past `INT_MAX = 2^31 - 1`, where `lean_is_persistent = 0` in C yet `lean_is_exclusive = 0` and the cell is never freed — under single-threaded `isShared`/`dec`/`reset`/`inc`, `frozen` and `persistent` behave identically, and multithreaded negative sticky thresholds stay out of scope). Under Lean's single-threaded sticky RC policy (`ObjectLayoutLimits.leanC`), any increment (including bulk `inc x n`) with `rc + n > 2^31 - 1` transitions the cell permanently to `frozen` on **both** source semantics and target runtimes, eliminating 32-bit RC overflow traps across Wasm32, `arm64`, and `x86_64`.
3. **Live-root closedness, existential ghost open-slot accounting (`ExpandResetReuse`), & borrow safety:**
   - **Ghost open-slot set `O` (Fable round-2 catch on `match p with | (a, b) => (a, bump b)`):** `ExpandResetReuse.mkFastPath` emits `unused := oproj i x; dec unused` while `x` stays live, AND when a field is kept unchanged Lean omits `oset x [0] := a` and returns `x` directly. Therefore `HeapObject.ctor` carries **no** runtime `movedOut` flag (operational rules never read open slots). Instead, `HeapWF` asserts the **existence of a ghost set `O` of open `(loc, fieldIdx)` slots** such that for every non-persistent live cell `l`, `cell.rc` equals the total number of live owned roots plus references from live heap slots **not in `O`**. Handing a local's share back closes a slot; recursive `dec` free requires no open slots on the freed cell; `del` requires all slots open; open slots may dangle and cannot be re-read or double-dropped while open.
   - **Owned vs. borrowed roots:** `HeapWF` tracks live owned roots and active borrowed roots across active continuations, join closures (restricted to free variables), and suspended callers. Every active borrow is backed by a live owning root, and mutation (`oset`/`uset`/`sset`/`setTag`/`reset`/`del`) requires **both** `!cell.persistent ∧ cell.rc == 1` **and** zero conflicting active borrows.
4. **Heap acyclicity:** The ownership graph over non-open live heap fields is acyclic (ensuring deep `ObservableValue` snapshots terminate cleanly).
5. **Global persistence:** Every cell reachable from `rt.globals` is live and has `persistent = true`.
6. **Canonical numeric & layout invariants:** Every live `.natural n` satisfies `n > arch.maxTaggedPayload`; every live `.integer i` satisfies `i < arch.smallIntMin ∨ i > arch.smallIntMax`; every `.ctor` and `.resetSlot` matches its layout array lengths (`usizeFields.size = layout.numUSizes ∧ scalarBytes.size = layout.scalarBytes`).
7. **Reset-slot exclusivity & closure boxed-ABI invariant:** Every live `.resetSlot` has `persistent = false ∧ rc = 1` and is referenced by at most one live `.reuseToken (some loc)`. Every live `.closure fn arity fixed` targets a boxed-ABI declaration `fn` in `program` with `arity = decl.params.size` and `fixed.size < arity` (CakeML `closLang`-style local invariant).

---

## 4. Exact Operational Rules (Fixing All 14 Defects)

### 4.1 Constructors, Projections, and Mutations

- **`allocCtor info args`**:
  - Requires `args.size == info.size`.
  - If `info.size == 0 ∧ info.usize == 0 ∧ info.ssize == 0`: requires `info.cidx ≤ arch.maxTaggedPayload` (immediate payload bound, distinct from the heap constructor tag bound `info.cidx ≤ 243` — see Q1) and returns `.object (.tagged info.cidx)`.
  - Otherwise requires heap constructor tag `info.cidx ≤ 243` (and for the C profile, `lean.h:118,133-134,864-865,893`: `info.size ≤ 255` and total scalar area `info.usize * arch.wordBytes + info.ssize ≤ 1023`), and allocates a fresh `.ctor` with `tag := info.cidx`, `objectFields := args`, `usizeFields := Array.replicate info.usize none`, `scalarBytes := Array.replicate info.ssize none`.
- **`oproj i x`**: requires live `.ctor obj`, `i < obj.objectFields.size`; returns `obj.objectFields[i]`.
- **`uproj slotIdx x`**: requires live `.ctor obj`, `obj.objectFields.size ≤ slotIdx`, `idx := slotIdx - obj.objectFields.size < obj.usizeFields.size`; reads `obj.usizeFields[idx]`, faulting with `.uninitializedField` if `none`, else returning `.scalar (.usize v)`.
- **`sproj slotIdx byteOffset x`** (with let declaration type `decl.type` classifying to `.scalar ty`, `ty ≠ .usize`):
  - Requires live `.ctor obj`, **`slotIdx == obj.objectFields.size + obj.usizeFields.size`** (matching `EmitC.lean:518-525` `sizeof(void*)*slotIdx + byteOffset`), and `byteOffset + ty.byteWidth arch ≤ obj.scalarBytes.size`.
  - Reads the `ty.byteWidth arch` bytes at `[byteOffset, byteOffset + width)`; faults with `.uninitializedField` if any byte is `none`; otherwise decodes little-endian bytes into `ScalarValue arch` of exact type `ty` (preserving raw IEEE-754 bits for `float32`/`float`).
- **`oset x i y` / `uset x slotIdx y` / `sset x slotIdx byteOffset y ty` / `setTag x tag`**:
  - All four require a live `.ctor obj` with **exclusivity (`!cell.persistent ∧ cell.rc == 1`)**.
  - `uset` checks `slotIdx` in bounds and writes `some v`.
  - `sset` classifies `ty` to `.scalar st` (`st ≠ .usize`), checks `y` is `.scalar v` with `v.type == st`, checks `slotIdx == obj.objectFields.size + obj.usizeFields.size` and `byteOffset + st.byteWidth arch ≤ obj.scalarBytes.size`, and writes little-endian `some b` bytes into `scalarBytes`.
- **`setTag x tag`**: requires exclusive non-borrowed live `.ctor`, `tag ≤ 243` (`ObjectLayoutLimits.leanC.maxHeapCtorTag`), and updates `obj.tag := tag`.
- **Endianness & alignment:** Source `sproj`/`sset` byte layouts use little-endian byte order (`Endianness.little`); heap alignment (`4`-byte on Wasm32 vs `8`-byte on `arm64`/`x86_64`) is owned by the backend layout proof.

### 4.2 Boxing & Unboxing

- **`box tyExpr x`**:
  - Classifies `tyExpr` to `.scalar st` via canonical `ImpureType.ofExpr?` (faulting `.malformed` otherwise) and requires `x = .scalar v` with **`v.type == st`** (faulting `.typeMismatch` otherwise).
  - If `boxIsTagged arch st`: encodes `v`'s bit payload `p ≤ arch.maxTaggedPayload` as `.object (.tagged p)`.
  - Otherwise allocates a fresh heap cell `.boxed v`.
- **`unbox x`** (with let declaration type `decl.type` classifying to `.scalar st`):
  - On `.object (.tagged p)`: succeeds iff `boxIsTagged arch st` and `p < 2 ^ (8 * st.byteWidth arch)`; decodes `p` at `st` (faulting `.typeMismatch` otherwise).
  - On `.object (.heap loc)`: requires live cell `.boxed v` with **`v.type == st`**; returns `.scalar v` (faulting `.typeMismatch` on mismatch).
  - On any other value: faults `.expectedObject`.

### 4.3 Reference Counting, `isShared`, `reset`, `reuse`, and `del`

- **`inc x n check persistent`**:
  - If `persistent = true`: no-op (matching `EmitC.lean:791-793`; validity justified by FRO's initializer-persistence invariant — see Section 6).
  - If `persistent = false`: requires `n > 0` (rejecting `n = 0` as malformed).
    - On `.object (.heap loc)`: requires live cell; if `cell.persistent` or `cell.frozen`, no-op; else if `cell.rc + n > 2^31 - 1` (under `ObjectLayoutLimits.leanC`'s single-threaded sticky RC policy, including bulk increments), transitions permanently to `frozen` (never freed, never exclusive again); else `rc := cell.rc + n`.
    - On `.object (.tagged _)` or **`.erased`**: if `check = true`, **no-op**; if `check = false`, fault `.expectedHeapReference`.
    - Otherwise: fault `.expectedObject`.
- **`dec x n check persistent objs?`**:
  - If `persistent = true`: no-op (`EmitC.lean:794-796`).
  - If `persistent = false`: requires `n = 1` (matching `EmitC.lean:828`).
    - **When `objs? = some k`:** `EmitC.lean:828-834` and `lean.h:876` emit `lean_dec_ref_known` even when `check = true`, which **requires a live `.ctor` heap operand** with `k == obj.objectFields.size` (faulting `.expectedHeapReference` on `.tagged`/`.erased` and `.expectedConstructor` on non-`.ctor` heap objects).
    - **When `objs? = none`:** on `.object (.tagged _)` or **`.erased`**, if `check = true`, **no-op**; if `check = false`, fault `.expectedHeapReference`.
    - On `.object (.heap loc)`: requires live cell; if `cell.persistent`, no-op; if `cell.rc > 1`, `rc := cell.rc - 1`; if `cell.rc = 1`, marks `live := false, rc := 0`, then recursively decrements each `.object (.heap child)` in `cell.object.ownedValues` (under `HeapWF`, recursive free requires no open slots on `loc`).
- **`isShared x`**:
  - Matches `EmitC.lean:693-695` (`!lean_is_exclusive`, `lean.h:783→642→384`, which dereferences the object header directly): **requires a live heap operand `.object (.heap loc)`** (faulting `.expectedHeapReference` on `.tagged`/`.erased` unless guarded upstream) and returns `0` iff `!cell.persistent ∧ cell.rc == 1`, else `1`.
- **`reset n x` and `reuse token info updateHeader args` (distinguishing raw reset/reuse from expanded `ExpandResetReuse` join/erased paths):**
  - **`reset n x`**:
    - On `.object (.tagged _)` or `.erased`: returns `(rt, .reuseToken none)`.
    - On `.object (.heap loc)`: requires live cell.
      - If `cell.persistent ∨ cell.rc ≠ 1`: decrements `loc` (`decLocation`) and returns `(rt', .reuseToken none)`.
      - If `!cell.persistent ∧ cell.rc = 1`: requires no conflicting active borrow, `cell.object = .ctor obj`, and `n == obj.objectFields.size`; transitions `loc` to `.resetSlot obj.tag obj.layout obj.usizeFields obj.scalarBytes` (preserving prior initialized `usizeFields` and `scalarBytes`, keeping `rc = 1, persistent = false, live = true`); then releases each field in `obj.objectFields` with checked decrement (treating `.erased`/`.tagged` as no-op); returns `(rt', .reuseToken (some loc))`.
  - **`reuse token info updateHeader args`**:
    - Requires `args.size == info.size`, `info.cidx ≤ 243`, and `!(info.size == 0 ∧ info.usize == 0 ∧ info.ssize == 0)` consistently across **both** the `none` (fresh allocation) and `some loc` (in-place reuse) paths so nullary representation cannot diverge.
    - On `.reuseToken none`: allocates fresh `.ctor` via `allocCtor rt info args` (with fresh `none` `usizeFields`/`scalarBytes`).
    - On `.reuseToken (some loc)`:
      - Requires live cell at `loc` with `!cell.persistent ∧ cell.rc == 1`, no conflicting active borrow, and `cell.object = .resetSlot oldTag oldLayout prevUSizes prevScalars`.
      - When `updateHeader = false`: requires `oldTag == info.cidx` (tag already matches).
      - **Layout capacity compatibility:** requires `info.size == oldLayout.numObjs ∧ info.usize == oldLayout.numUSizes ∧ info.ssize == oldLayout.scalarBytes` (architecture-independent, matching Lean's `ResetReuse.lean`; implies byte-size equality on every `arch`).
      - **Preserves initialized `usize`/`scalar` bytes on successful reuse** (`Passes.lean:144-158`, `ExpandResetReuse.lean:148-180,220-238,262-281` omit self `uset`/`sset` on the fast path). Consumes `.resetSlot` and writes `.ctor { tag := if updateHeader then info.cidx else oldTag, objectFields := args, usizeFields := prevUSizes, scalarBytes := prevScalars }`. Returns `.object (.heap loc)`.
- **`del x`**:
  - On `.erased` or `.reuseToken none`: no-op (consistent failed-reset sentinel across raw `reset`/`reuse` and expanded `ExpandResetReuse` join/erased paths).
  - On `.object (.heap loc)` or `.reuseToken (some loc)`: requires live cell with `!cell.persistent ∧ cell.rc == 1` and no conflicting active borrow (`.ctor` or `.resetSlot`); marks `live := false, rc := 0` without releasing children, consuming the token/cell.

### 4.4 Control Flow, Lexical Join Points, Calls, and Nullary Declarations

- **Lexical Join Points (`jp` / `jmp`):**
  ```lean
  structure JoinClosure (arch : WordSize) where
    decl : LCNF.FunDecl .impure
    env : Env arch
    joins : List (FVarId × JoinClosure arch)
  ```
  - `.jp decl k`: pushes `(decl.fvarId, ⟨decl, state.env, state.joins⟩)` onto `state.joins` and continues with `k`. Notice `decl.fvarId` is **not** in `decl`'s own captured `joins` (non-recursive DAG, matching `Hygiene.lean` and Wasm `.block`).
  - `.jmp j args`: looks up `jc` in `state.joins`, evaluates `args` in `state.env`, checks `args.size == jc.decl.params.size`, and transitions to `code := jc.decl.value`, `env := bindParamsOver jc.env jc.decl.params vals`, `joins := jc.joins`.
- **Strict Call Forms & Calling Convention:**
  - **Declaration class & initializer order:** Artifacts carry explicit declaration metadata (`simpleGround` | `closedLazy` | `moduleInit` | `regular`) and module initializer order (`EmitC.lean:625-663,988-1006`). Zero arguments alone does **not** imply lazy caching.
  - **Parameter erasure asymmetry:** Standard `@[extern]` calls drop **both** `.erased` and `.void` parameters, whereas ordinary Lean calls drop only `.void` (`EmitC.lean`).
  - `.fap name args`: requires `decl` found and **`args.size == decl.params.size`** (saturated only).
    - If `decl` is `closedLazy`: consults `rt.globals` first; on hit yields cached value; on miss pushes `.cache name` frame and evaluates `decl`, marking the returned graph persistent before storing in `rt.globals`.
    - Otherwise pushes `.bind` frame and enters `decl` (code or `.extern`).
  - `.pap name args`: requires `decl` found and `args.size < decl.params.size`; allocates `.closure name decl.params.size args`.
  - `.fvar x args`:
    - **At the final impure boundary (`EmitC.lean:675`), empty `.fvar x #[]` is rejected** (ordinary variable copies are lowered before final impure LCNF); every `.fvar x args` has `args.size > 0` and consumes a closure via `takeClosureApplication` (verifying `closure.arity == decl.params.size`), forming `allArgs := fixed ++ args`:
      - If `allArgs.size < arity`: allocates enlarged `.closure name arity allArgs`.
      - If `allArgs.size == arity`: enters `decl` directly.
  - **`.pap` / `.fvar` boxed-ABI & `takeClosureApplication` RC rules:** Every `.pap fn args` targets a boxed-ABI declaration (`all params/result` object/erased, no unboxed scalars). In `.fvar x args` (`args.size > 0`), `takeClosureApplication` releases an exclusive closure (`!persistent ∧ rc == 1`) without incrementing `fixed`, or decrements a shared/persistent closure while incrementing each live heap capture in `fixed`. Over-application preserves `extraArgs` as live owned roots on `.apply extraArgs`.
  - **Literals:** `.lit (.usize v)` wraps modulo `2 ^ arch.bits` on `arch`; `.lit (.nat n)` yields `.object (.tagged n)` when `n ≤ arch.maxTaggedPayload` and allocates `.natural n` otherwise.
  - **Module initialization:** `moduleInit` declarations execute in recorded module order prior to entry invocation (with any panic or side effect recorded before entry begins).
- **`cases` & Discriminator Coverage:**
  - `getTag` accepts only `.object (.tagged p)` (tag `p`), `.object (.heap loc)` pointing to live `.ctor obj` (tag `obj.tag`), and narrow unsigned integer scalars (`uint8`, `uint16`, `uint32`). Rejects `float32`, `float64`, `uint64`, `usize`, `.erased`, `.reuseToken`.
  - `WellFormedAt .impure` requires distinct `cidx` alternatives and at most one trailing `.default`.
  - **Coverage note (`EmitC.lean:857-883`, `SimpCase.lean:118`):** In Lean C emission, a 2-arm `cases` with arms `0, 1` and no `.default` executes the second arm on discriminator `2`, whereas FIR currently faults on missing arms. Either establish reachable discriminator coverage in `ImpureWellTyped` / FRO upstream invariants, or explicitly mark uncovered discriminators as source UB (`.goesWrong`) so both C and Wasm refine them cleanly.

---

## 5. External Oracle, Public I/O vs. Private Primitives, and CompCert/CakeML `Behavior` / `Refines`

### 5.1 External Interface (CakeML Deterministic Oracle + Leaf Scope Boundary)

- **Scope boundary (non-reentrant leaf externals):** External calls are atomic single-step leaf transitions. Hosts that call back into Lean closures, `Thunk.get`, `IO.asTask`, `mapTask`, `bindTask`, or multithreaded runtimes are explicitly out of scope for Tiers 1–3 (requiring CompCertO-style re-entrant interaction semantics).
- **Public I/O vs. Private Runtime Primitives:** Externals are partitioned into:
  1. **Private runtime primitives** (e.g., `Nat.add`, `Array.push`, `String.append`, float ops) whose behavior is pure/deterministic (with relational NaN payloads permitted for float arithmetic) and which Tier 3's resident linker can inline into zero-import Wasm;
  2. **Public I/O calls** that produce visible `ObservableEvent`s in the program's trace and advance `world`. Zero-import closed Wasm coverage applies only when public I/O is absent or supplied through an explicit visible channel.
- **Deterministic Oracle (`ExternalOracle arch`):** Following **CakeML** (JFP 2019), top-level backward refinement (`artifactRefines_of_forward_oracle` in `Fir/Compiler/Target.lean`) universally quantifies over one deterministic admissible external oracle pair `(srcOracle, tgtOracle)` outside the theorem, avoiding unsatisfiable cross-branch constraints under relational specs.
- **`ExternalRequest` metadata:** Retains `name`, `externAttr : Option LCNF.ExternAttrData` (for native C symbol resolution on `arm64`/`x86_64`), `paramTypes`, `paramBorrows`, `resultType`, and `args`.
- **Admissibility Laws (`ExternalOracle.Admissible`):**
  1. **Totality / Atomic Refusal:** Every reachable well-typed request returns either `.ok` or an explicit atomic `.definedFail (.externalRefusal ...)` (retaining pre-call world and trace).
  2. **Heap WF, Acyclicity, & Monotonicity:** Every `.ok` outcome preserves `HeapWF arch` (including acyclicity and moved-out field invariants), satisfies `before.nextLocation ≤ after.nextLocation`, preserves `globals` and persistence of all global-reachable cells, and returns a value well-typed at `request.resultType`.
  3. **Exact Framing, Borrow Immutability, & RC Conservation:** Every pre-existing location outside the reachable footprint is untouched; any pre-existing location with `callerHeldShares > 0 ∨ isBorrowed` (or `persistent`) retains its exact `object` and `live = true` (cannot be mutated in place even if `rc == 1`); for every non-persistent pre-existing location, `after.rc = callerHeldShares + refsFromResultAndFreshHeap`.
  4. **Address-Renaming Equivariance:** For any bijective `AddressRenaming ρ` relating `(req₁, rt₁)` and `(req₂, rt₂)` (including `rt₁.world = rt₂.world` and `rt₁.globals`/`rt₂.globals`), outcomes relate by an extension `ρ' ⊇ ρ` covering freshly allocated locations (for both `.ok` and `.definedFail`).

### 5.2 Snapshot Traces & CompCert-Style `Behavior` / `Refines` (Implemented in `Fir/Compiler/Target.lean`)

- **Before/After `ObservableValue` Snapshots:** Each public I/O event records an immutable deep snapshot (`ObservableValue`: constructors, scalars with canonical/NaN policy, strings, `Nat`, `Int`, byte arrays, arrays, `.erased`, opaque/closure tags — terminating by `HeapWF` acyclicity) of its arguments taken **before** the call, its result taken **after** the call, and its post-call `worldAfter`.
- **CompCert 5+1 Outcomes (`Fir.Compiler.Behavior Event Result Exhaust`):**
  - `.terminates trace world result`
  - `.definedFail trace world (.panic msg | .externalRefusal name msg)`
  - `.silentDiverges trace world` — exact trace/world equality (silent loops cannot refine reactive streams!)
  - `.reacts (stream : Nat → Event)` — pointwise stream equality
  - `.goesWrong trace` — CompCert `Goes_wrong t`, preserving the exact visible prefix prior to UB
  - `.exhausted trace world evidence` — separate target-only outcome carrying concrete `ValidCut` / `ExhaustionWitness` (`ResourceKind`: `heapMemory | callStack | tableOrCode`; **no** 32-bit RC trap under sticky RC), preserving exact world at the cut and paired with `NoExhaustionWithinHeadroom` (discharged via `SourceMeter`).
- **Heterogeneous Transitive `ArtifactRefines`:**
  - Formalized and proved reflexively and transitively (`Behavior.Refines.refl`, `Behavior.Refines.trans` across all 6×6×6 combinations) in `Fir/Compiler/Target.lean`, with permanent negative meta-checks in `Fir/Compiler/TargetProbes.lean` refuting stuck targets, unwitnessed OOM, silent-refines-reactive, dropped `goesWrong` prefixes, and hidden bad starts.
  - **Call-stack depth trust boundary:** Talos models unbounded call stacks while real Wasm/native engines bound stack depth; call-stack exhaustion is documented as an explicit trust limit for Tiers 1–2 and modeled via `ResourceKind.callStack` for Tier 3 / native targets.

---

## 6. Proposed Upstream/Downstream Contract Split (FRO ↔ FIR — Pending Henrik / FRO Agreement)

### What FRO's `Lean → Final Impure LCNF` Proof Establishes (Proposed)
1. **Module-Level Structural Well-Formedness (`TypedImpureProgram arch program`):**
   - `NamesUnique` and `ImpureHygienic` (non-recursive lexical `jp`), paired with a sound executable checker run on every captured program.
   - Canonical `ImpureType.ofExpr?` classification (`LCNF.ImpureType.*`, empty universe lists).
   - Saturated `.fap`, under-saturated boxed-ABI `.pap`, non-empty `.fvar`, exact `.jmp`/`.ctor`/`.reuse` arities, explicit `DeclInitClass` + init order.
   - Normalized `cases` (distinct `cidx`, optional trailing `.default`, valid discriminator type, reachable discriminator coverage or explicit `.goesWrong`).
   - Valid `ScalarType` annotations on `box`/`unbox`/`sproj`/`sset`, `dec` with `n == 1`, heap-only `isShared`, and constructor layout limits (`ObjectLayoutLimits.leanC`).
2. **Dynamic Invariants & RC Contract (Proposed for Henrik Sign-Off):**
   - **`ExpandResetReuse` moved-out slots & sentinel discipline:** Moved-out fields are never re-read or double-dropped; `.erased` sentinel only reaches `.del` or `.reuse`.
   - **Sticky RC agreement (`tests/verif/Verif/runtime/RC.lean`):** Confirm whether FRO already models `lean.h`'s sticky RC freezing so source and target share the exact same RC model with zero RC-overflow assumption.
   - **`persistent = true` RC erasure validity, `void`/`erased` parameter discipline, and RC-dependent observations** (clarifying which source observations FRO passes preserve when altering reference counts).
3. **Behavioral Preservation:** Every safe Lean source execution refines to a safe Final Impure LCNF execution (all permitted intermediate runs safe, backward inclusion on `Behavior.Refines`).

### What FIR's `Final Impure LCNF → Target` Proof Establishes
1. **Success Soundness (`ArtifactRefines` + `NoExhaustionWithinHeadroom`):** For any concrete compiled artifact returned by the actual compiler pipeline (`Lcnf.compileEntry` + init metadata/order at `arch = .bits32` for Wasm32; future `arm64`/`x86_64` at `arch = .bits64`), fixing artifact/export/ABI prior to inputs: every legal input has a related start, every related start is total, and every related start refines safe source runs under deterministic related oracles (with zero exhaustion whenever `SourceMeter` fits target headroom).
2. **Separate Coverage Theorems:** Concrete backend coverage (`TypedImpureProgram → backend.Supported → CompiledArtifact`) and ABI input coverage proved separately per backend, measured continuously against the real 439-entry validation corpus using `lcnf-c-wasm` as the `bits32` differential oracle.

---

## 7. Open Design Questions & Astra Review Resolutions (for FRO Sign-Off)

1. **Q1 — Constructor tag & C-profile layout bounds (Amended per Astra review):** Separate **heap constructor tag (`≤ 243`)** from **immediate nullary payload (`≤ arch.maxTaggedPayload`)**. For the C profile (`lean.h:118,133-134,864-865,893`), also record `objectFields ≤ 255` and total scalar area `usize * arch.wordBytes + ssize ≤ 1023`. Confirm with FRO whether `WellFormedAt .impure` enforces these bounds directly or via target-profile predicates.
2. **Q2 — `reuse` scalar/usize field state (Resolved per Astra review against Lean `v4.37.0-rc2`):** **Must preserve initialized `usize`/`scalar` bytes on successful reuse.** `Passes.lean:144-158` runs `ExpandResetReuse` before `saveImpure`, and `ExpandResetReuse.lean:148-180,220-238,262-281` explicitly omits self `uset`/`sset` on the fast path. Add a differential test with one projected scalar/usize field stored unchanged and another modified, across both shared and exclusive paths. Also confirm raw `reset`/`reuse` vs expanded join/erased separation and `dec` with `objs?` (`lean_dec_ref_known`).
3. **Q3 — Nullary declarations, calling convention, & `cases` coverage (Amended per Astra review):** Artifacts must carry declaration class (`simpleGround` | `closedLazy` | `moduleInit` | `regular`) and initializer order (`EmitC.lean:625-663,988-1006`) — zero args alone ≠ cached. Confirm with FRO: (a) standard extern calls drop `erased` + `void` while ordinary calls drop `void`; (b) empty `.fvar` is rejected at the final impure boundary (`EmitC.lean:675`); (c) reachable discriminator coverage for `cases` (since C 2-arm `cases` falls through to arm 1 on tag 2, `EmitC.lean:857-883`, `SimpCase.lean:118`).
4. **Q4 — `Int` representation across externals (Resolved per Astra review):** Keep signed `Int` semantic in `Fir/LeanIR/` and prove the canonical encoding at the boundary. `lean.h:1923-1968` confirms `[-2^30, 2^30 - 1]` on `bits32` (payload of `-1` is `2^31 - 1`) and `[-2^31, 2^31 - 1]` on `bits64` (payload of `-1` is `2^32 - 1`).
5. **Q5 — `Arch` instantiation & multi-target reuse (Resolved by maintainer, 2026-12-23):** FIR completes the **Pure Wasm32 (`arch = .bits32` / `wasm32-lean32`)** proof first (retiring `wasm32-lean64` and declining Wasm64 `memory64`), while designing the `Fir/LeanIR/` semantics, `TypedImpureProgram`, and top-level compiler simulation/refinement theorem infrastructure **parametrically in `arch : WordSize` (`bits32` | `bits64`)** so the same infrastructure and theorems can target **`arm64`** and **`x86_64`** 64-bit semantics later; see [wasm-model-32-vs-64-adr.md](wasm-model-32-vs-64-adr.md). Confirm with FRO that parametric `bits32` + `bits64` LCNF semantics is the shared upstream handshake.
