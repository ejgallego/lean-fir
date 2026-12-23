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
1. **Unique keys & frontier:** Every `Location` appears at most once in `rt.heap` (or `Heap` is a finite map `Location → Option (HeapCell arch)` with domain `< rt.nextLocation`).
2. **RC / Persistence coherence:** For every live cell, `cell.persistent = true ↔ cell.rc = 0`.
3. **Live-root closedness & ownership accounting (NOT stale-binding closure):** A last-use `dec` may leave a dead local binding in `env` or a suspended caller frame. Rather than requiring every syntactically bound variable in `env`/`joins`/`frames` to point to a live cell, `HeapWF` is indexed by **live owned & borrowed roots** across the active continuation and suspended callers (tracking ownership transfer and distinguishing active borrows from exclusive ownership: `rc = 1` alone does not rule out an active borrow!). Every live root and every `.object (.heap l)` inside a live cell's `ownedValues` or `rt.globals` maps to a live cell in `rt.heap`.
4. **Global persistence:** Every cell reachable from `rt.globals` is live and has `persistent = true`.
5. **Canonical numeric objects:** Every live `.natural n` satisfies `n > arch.maxTaggedPayload`; every live `.integer i` satisfies `i < arch.smallIntMin ∨ i > arch.smallIntMax`.
6. **Reset-slot exclusivity:** Every live `.resetSlot _ _` has `persistent = false ∧ rc = 1` and is uniquely referenced by at most one live `.reuseToken (some loc)` (consumed by `reuse` or `del`).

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
  - `setTag` updates `obj.tag := tag`.

### 4.2 Boxing & Unboxing

- **`box tyExpr x`**:
  - Classifies `tyExpr` to `.scalar st` (faulting `.malformed` otherwise) and requires `x = .scalar v` with **`v.type == st`** (faulting `.typeMismatch` otherwise).
  - If `boxIsTagged arch st`: encodes `v`'s bit payload `p ≤ arch.maxTaggedPayload` as `.object (.tagged p)`.
  - Otherwise allocates a fresh heap cell `.boxed v`.
- **`unbox x`** (with let declaration type `decl.type` classifying to `.scalar st`):
  - On `.object (.tagged p)`: succeeds iff `boxIsTagged arch st`; decodes `p` at `st` (faulting `.typeMismatch` otherwise).
  - On `.object (.heap loc)`: requires live cell `.boxed v` with **`v.type == st`**; returns `.scalar v` (faulting `.typeMismatch` on mismatch).
  - On any other value: faults `.expectedObject`.

### 4.3 Reference Counting, `reset`, `reuse`, and `del`

- **`inc x n check persistent`**:
  - If `persistent = true`: no-op (matching `EmitC.lean:791-793`; validity justified by FRO's initializer-persistence invariant — see Section 6).
  - If `persistent = false`: requires `n > 0` (or validates operand uniformly).
    - On `.object (.heap loc)`: requires live cell; if `cell.persistent`, no-op; else `rc := cell.rc + n`.
    - On `.object (.tagged _)` or **`.erased`**: if `check = true`, **no-op**; if `check = false`, fault `.expectedHeapReference`.
    - Otherwise: fault `.expectedObject`.
- **`dec x n check persistent objs?`**:
  - If `persistent = true`: no-op (`EmitC.lean:794-796`).
  - If `persistent = false`: `n` iterations (in Lean 4.37, `n = 1` always).
    - **When `objs? = some k`:** `EmitC.lean:828-834` and `lean.h:876` emit `lean_dec_ref_known` even when `check = true`, which **requires a live heap operand** (faults `.expectedHeapReference` on `.tagged`/`.erased` and checks `k == obj.objectFields.size` on `.ctor`).
    - **When `objs? = none`:** on `.object (.tagged _)` or **`.erased`**, if `check = true`, **no-op**; if `check = false`, fault `.expectedHeapReference`.
    - On `.object (.heap loc)`: requires live cell; if `cell.persistent`, no-op; if `cell.rc > 1`, `rc := cell.rc - 1`; if `cell.rc = 1`, marks `live := false, rc := 0`, then recursively decrements each `.object (.heap child)` in `cell.object.ownedValues`.
- **`isShared x`**:
  - Matches `EmitC.lean:693-695` (`!lean_is_exclusive`): returns `0` iff `x = .object (.heap loc)` with live cell `!cell.persistent ∧ cell.rc == 1`, and `1` on tagged/persistent/shared values.
- **`reset n x` and `reuse token info updateHeader args` (distinguishing raw reset/reuse from expanded `ExpandResetReuse` join/erased paths):**
  - **`reset n x`**:
    - On `.object (.tagged _)` or `.erased`: returns `(rt, .reuseToken none)`.
    - On `.object (.heap loc)`: requires live cell.
      - If `cell.persistent ∨ cell.rc ≠ 1`: decrements `loc` (`decLocation`) and returns `(rt', .reuseToken none)`.
      - If `!cell.persistent ∧ cell.rc = 1`: requires `cell.object = .ctor obj` and `n == obj.objectFields.size`; transitions `loc` to `.resetSlot obj.tag obj.layout obj.usizeFields obj.scalarBytes` (preserving the prior initialized `usizeFields` and `scalarBytes`, keeping `rc = 1, persistent = false, live = true`); then releases each field in `obj.objectFields` with checked decrement (treating `.erased`/`.tagged` as no-op); returns `(rt', .reuseToken (some loc))`.
  - **`reuse token info updateHeader args`**:
    - Requires `args.size == info.size` and `!(info.size == 0 ∧ info.usize == 0 ∧ info.ssize == 0)` consistently across **both** the `none` (fresh allocation) and `some loc` (in-place reuse) paths so nullary representation cannot diverge.
    - On `.reuseToken none`: allocates fresh `.ctor` via `allocCtor rt info args` (with fresh `none` `usizeFields`/`scalarBytes`).
    - On `.reuseToken (some loc)`:
      - Requires live cell at `loc` with `!cell.persistent ∧ cell.rc == 1` and `cell.object = .resetSlot oldTag oldLayout prevUSizes prevScalars`.
      - **Layout capacity compatibility:** requires `info.size == oldLayout.numObjs ∧ info.usize == oldLayout.numUSizes ∧ info.ssize == oldLayout.scalarBytes` (architecture-independent, matching Lean's `ResetReuse.lean`; implies byte-size equality on every `arch`).
      - **Preserves initialized `usize`/`scalar` bytes on successful reuse** (required by Lean `v4.37.0-rc2`: `Passes.lean:144-158` runs `ExpandResetReuse` before `saveImpure`, and `ExpandResetReuse.lean:148-180,220-238,262-281` explicitly omits self `uset`/`sset` on the fast path!). Consumes the `.resetSlot` and writes `.ctor { tag := if updateHeader then info.cidx else oldTag, objectFields := args, usizeFields := prevUSizes, scalarBytes := prevScalars }`. Returns `.object (.heap loc)`.
- **`del x`**:
  - On `.erased` or `.reuseToken none`: no-op (consistent failed-reset sentinel across both raw `reset`/`reuse` and expanded `ExpandResetReuse` join/erased paths).
  - On `.object (.heap loc)` or `.reuseToken (some loc)`: requires live cell with `!cell.persistent ∧ cell.rc == 1` (`.ctor` or `.resetSlot`); marks `live := false, rc := 0` without releasing children, consuming the token/cell.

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
      - If `allArgs.size > arity`: pushes `.apply extraArgs` frame and enters `decl` with first `arity` args.
- **`cases` & Discriminator Coverage:**
  - `getTag` accepts only `.object (.tagged p)` (tag `p`), `.object (.heap loc)` pointing to live `.ctor obj` (tag `obj.tag`), and narrow unsigned integer scalars (`uint8`, `uint16`, `uint32`). Rejects `float32`, `float64`, `uint64`, `usize`, `.erased`, `.reuseToken`.
  - `WellFormedAt .impure` requires distinct `cidx` alternatives and at most one trailing `.default`.
  - **Coverage note (`EmitC.lean:857-883`, `SimpCase.lean:118`):** In Lean C emission, a 2-arm `cases` with arms `0, 1` and no `.default` executes the second arm on discriminator `2`, whereas FIR currently faults on missing arms. Either establish reachable discriminator coverage in `ImpureWellTyped` / FRO upstream invariants, or explicitly mark uncovered discriminators as source UB (`.goesWrong`) so both C and Wasm refine them cleanly.

---

## 5. Axiomatized `ExternalSpec`, Snapshot Traces, and Behavioral Refinement

### 5.1 External Interface

```lean
structure ExternalRequest (arch : WordSize) where
  name : Name
  paramTypes : Array ImpureType
  paramBorrows : Array Bool
  resultType : ImpureType
  args : Array (Value arch)

inductive ExternalOutcome (arch : WordSize) where
  | ok (value : Value arch) (heap : Heap arch) (nextLocation : Location) (world : Nat)
  | fault (fault : RuntimeFault)

abbrev ExternalSpec (arch : WordSize) :=
  ExternalRequest arch → RuntimeState arch → ExternalOutcome arch → Prop
```

**Admissibility Laws (`ExternalSpec.Admissible spec`):**
1. **Totality / Explicit Refusal:** At every reachable well-typed request, `spec` either permits an `.ok` outcome or an explicit `.fault` refusal (never silently stuck).
2. **Heap WF & Monotonicity:** Every `.ok` outcome preserves `HeapWF arch`, satisfies `before.nextLocation ≤ after.nextLocation`, preserves `globals` and persistence of all global-reachable cells, and returns a value well-typed at `request.resultType`.
3. **Pre-Existing Framing, Fresh Allocation, & Caller-Share Preservation:** Every pre-existing location (`< before.nextLocation`) outside the transitive reachable footprint of `request.args` is untouched (value, `rc`, `persistent`, `live` unchanged); freshly allocated locations (`≥ before.nextLocation`) are allowed; when an argument overlaps with caller-held shares (owned or borrowed), the caller's remaining reference shares and borrowed arguments (`paramBorrows[i] = true`) are preserved.
4. **Address-Renaming Equivariance (Parametricity):** For any bijective `AddressRenaming ρ` relating `(req₁, rt₁)` and `(req₂, rt₂)` on the reachable footprint of `req₁.args`, every outcome `out₁` permitted on `(req₁, rt₁)` has an outcome `out₂` permitted on `(req₂, rt₂)` related by an extension `ρ' ⊇ ρ` covering freshly allocated locations.
5. **Unified Failure Semantics:** Both relational `Step` and executable `executeStep` transition to `.done (observe (.fault f))` when `spec` produces `.fault f` (eliminating the stuck-vs-fault split). Target hosts may **not** claim OOM/resource exhaustion arbitrarily — only with operation-specific evidence tied to the actual failing allocation/operation.

### 5.2 Snapshot Traces & CompCert-Style `Behaves` / `Refines`

- **Before/After Snapshot `ExternalEvent`:** Instead of storing mutable `Location` pointers in `rt.trace`, an external event records an **immutable `ObservableValue` snapshot of its arguments taken BEFORE the external call and its result taken AFTER the external call**. This prevents later mutations or `reuse` from altering past trace observations.
- **No `Location`s in observable faults:** `RuntimeFault` omits raw `Location` integers from the public `Observation` (keeping locations only in optional debug traces), making `RuntimeFault` equality exact without address-renaming collisions.
- **Defined Failures vs. Excluded Source Errors (UB):** Clearly distinguish:
  - **`.terminates (trace : Array ObservableEvent) (world : Nat) (result : ObservableValue)`** — normal return with exact declared ABI result, world, trace, and reachable heap;
  - **`.definedFail (trace : Array ObservableEvent) (world : Nat) (kind : DefinedFailure)`** — observable defined failure (explicit panic / external refusal / operation-evidenced resource exhaustion) retaining the exact visible event prefix and world up to failure;
  - **`.diverges (trace : Coinductive/Prefix Stream of ObservableEvent)`** — covers **both** reactive infinite traces and **silent divergence** (one infinite run producing a finite trace prefix);
  - **`.goesWrong (fault : RuntimeFault)`** — excluded undefined source errors (type mismatch, dangling deref, malformed IR, uncovered `cases` discriminator).
- **Compiler Correctness Contract (`Refines`):**
  > For every compiled artifact with fixed `(entry, abi)` and legal related entry inputs (requiring **no** upfront future execution budget merely to enter):
  > if the source does **not** go wrong (`.goesWrong`), then every target behavior (normal termination, silent or reactive divergence, or operation-evidenced resource exhaustion with matching visible prefix/world) refines a source behavior (or valid operation-evidenced exhaustion of a source prefix), and the target never traps on undefined behavior.
  - For deterministic subsets (such as `UnifiedFragment` and `ScalarRouting` with deterministic external providers), forward + backward agreement coincide (CompCert backward-from-forward theorem).

---

## 6. Proposed Upstream/Downstream Contract Split (FRO ↔ FIR — Pending FRO Agreement)

### What FRO's `Lean → Final Impure LCNF` Proof Establishes
1. **Structural Well-Formedness (`ImpureWellTyped program`):**
   - `NamesUnique` and `ImpureHygienic`.
   - Every type annotation classifies via `ImpureType.ofExpr?`.
   - Non-recursive, lexically scoped `jp` (matching `Hygiene.lean` and Wasm `.block`).
   - Saturated `.fap`, under-saturated `.pap`, exact `.jmp` and `.ctor`/`.reuse` arities.
   - Normalized `cases` (distinct `cidx`, optional trailing `.default`, valid discriminator type).
   - Valid `ScalarType` annotations on `box`/`unbox`/`sproj`/`sset`, `dec` with `n == 1`, and constructor tag bounds.
2. **Three Lean-Emitted Dynamic Invariants (assumed as explicit premises by FIR, discharged by FRO):**
   - **`ExpandResetReuse` guard:** On the failed-reset path, `.erased` sentinel only reaches `.del` or `.reuse` (never dereferenced by projections/mutations).
   - **`persistent = true` RC erasure validity:** Every `inc`/`dec` with `persistent = true` operates either on an already-persistent object or inside a nullary constant initializer whose result is marked persistent before any non-persistent escape.
   - **`void`/`erased` parameter discipline:** Arguments passed at `void`/`erased`-typed parameter slots evaluate to `.erased`.
3. **Behavioral Preservation:** Every safe Lean source execution refines to a safe Final Impure LCNF execution under this spec.

### What FIR's `Final Impure LCNF → Wasm32` Proof Establishes
1. **Compiler Acceptance:** Every `TypedImpureProgram` (Tier 1 → Tier 2 → Tier 3) lowers, validates symbolically, adapts to Talos, resolves hosts, and (Tier 3) encodes/links to Wasm bytes.
2. **Invocation-Budgeted Observation Agreement:** Under explicit invocation-scoped address-space and 32-bit RC headroom, every safe Final Impure LCNF execution agrees with the compiled Wasm32 export on return value (at exact declared ABI), world, ordered external trace, reachable heap, and divergence.

---

## 7. Open Design Questions & Astra Review Resolutions (for FRO Sign-Off)

1. **Q1 — Constructor tag & C-profile layout bounds (Amended per Astra review):** Separate **heap constructor tag (`≤ 243`)** from **immediate nullary payload (`≤ arch.maxTaggedPayload`)**. For the C profile (`lean.h:118,133-134,864-865,893`), also record `objectFields ≤ 255` and total scalar area `usize * arch.wordBytes + ssize ≤ 1023`. Confirm with FRO whether `WellFormedAt .impure` enforces these bounds directly or via target-profile predicates.
2. **Q2 — `reuse` scalar/usize field state (Resolved per Astra review against Lean `v4.37.0-rc2`):** **Must preserve initialized `usize`/`scalar` bytes on successful reuse.** `Passes.lean:144-158` runs `ExpandResetReuse` before `saveImpure`, and `ExpandResetReuse.lean:148-180,220-238,262-281` explicitly omits self `uset`/`sset` on the fast path. Add a differential test with one projected scalar/usize field stored unchanged and another modified, across both shared and exclusive paths. Also confirm raw `reset`/`reuse` vs expanded join/erased separation and `dec` with `objs?` (`lean_dec_ref_known`).
3. **Q3 — Nullary declarations, calling convention, & `cases` coverage (Amended per Astra review):** Artifacts must carry declaration class (`simpleGround` | `closedLazy` | `moduleInit` | `regular`) and initializer order (`EmitC.lean:625-663,988-1006`) — zero args alone ≠ cached. Confirm with FRO: (a) standard extern calls drop `erased` + `void` while ordinary calls drop `void`; (b) empty `.fvar` is rejected at the final impure boundary (`EmitC.lean:675`); (c) reachable discriminator coverage for `cases` (since C 2-arm `cases` falls through to arm 1 on tag 2, `EmitC.lean:857-883`, `SimpCase.lean:118`).
4. **Q4 — `Int` representation across externals (Resolved per Astra review):** Keep signed `Int` semantic in `Fir/LeanIR/` and prove the canonical encoding at the boundary. `lean.h:1923-1968` confirms `[-2^30, 2^30 - 1]` on `bits32` (payload of `-1` is `2^31 - 1`) and `[-2^31, 2^31 - 1]` on `bits64` (payload of `-1` is `2^32 - 1`).
5. **Q5 — `Arch` instantiation & multi-target reuse (Resolved by maintainer, 2026-12-23):** FIR completes the **Pure Wasm32 (`arch = .bits32` / `wasm32-lean32`)** proof first (retiring `wasm32-lean64` and declining Wasm64 `memory64`), while designing the `Fir/LeanIR/` semantics, `TypedImpureProgram`, and top-level compiler simulation/refinement theorem infrastructure **parametrically in `arch : WordSize` (`bits32` | `bits64`)** so the same infrastructure and theorems can target **`arm64`** and **`x86_64`** 64-bit semantics later; see [wasm-model-32-vs-64-adr.md](wasm-model-32-vs-64-adr.md). Confirm with FRO that parametric `bits32` + `bits64` LCNF semantics is the shared upstream handshake.
