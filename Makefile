ifeq ($(origin LAKE_CACHE_DIR), undefined)
LAKE_CACHE_DIR := $(shell bash scripts/fir-lake-cache-path.sh)
ifeq ($(strip $(LAKE_CACHE_DIR)),)
$(error failed to initialize FIR's Lake artifact cache)
endif
endif
LAKE_ARTIFACT_CACHE ?= true
LAKE_RESTORE_ARTIFACTS ?= true
export LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE LAKE_RESTORE_ARTIFACTS

FIR_BINARYEN_DIR ?= $(CURDIR)/.deps/lcnf-c-wasm/emsdk/upstream/bin
FIR_CHECK_JOBS ?= 8
export FIR_CHECK_JOBS
ifndef CI
ifeq ($(origin LEAN_NUM_THREADS), undefined)
LEAN_NUM_THREADS := 8
export LEAN_NUM_THREADS
endif
endif

# Keep only the current failed run for diagnosis. Opt in to keeping successful
# scratch for a specific investigation; CI logs are the durable run record.
FIR_KEEP_VALIDATION ?= 0
FIR_VERBOSE ?= 0
FIR_NICE ?= 19
FIR_TOOL_LOG_DIR ?= $(CURDIR)/.deps/tool-logs
ifeq ($(origin TMPDIR), undefined)
TMPDIR := $(CURDIR)/.deps/tmp
endif
$(shell mkdir -p "$(TMPDIR)")
export FIR_VERBOSE FIR_NICE FIR_TOOL_LOG_DIR TMPDIR


.PHONY: help build examples validation-build build-coverage scalar-surface-check private-float-check inspect validate-harness validate validate-direct-lcnf validate-v8 validate-source-from-v8 validate-native-oracle-attestations validate-coverage-index bug-cards trusted-assumptions proof-trust-sources proof-trust-tests proof-trust no-placeholders tooling-unit-check tooling-check check beam talos-setup talos-check talos-artifact-check blueprint blueprint-targets land-gate clean

help:
	@printf '%s\n' 'FIR commands are concise by default; use FIR_VERBOSE=1 for live tool output.' \
		'  make check              full repository gate' \
		'  make talos-check        Talos proof gate (after talos-setup)' \
		'  make blueprint          build and verify the compiler correctness Blueprint' \
		'  make blueprint-targets  audit non-draft Blueprint targets and test compiled calls' \
		'  make land-gate          full main landing gate (check + talos + artifact + blueprint)' \
		'  python3 scripts/proof_swarm.py counts   live 5 proof-strategy counts from Blueprint' \
		'  coordination/STATUS.md  live operational lane roster'

build:
	@bash scripts/quiet-run.sh build -- lake build

examples:
	@bash scripts/quiet-run.sh examples -- lake build Fir.LeanIR.HygieneExamples \
		Fir.LeanIR.InterpreterExamples \
		Fir.LeanIR.Spec.Tests.Machine Fir.LeanIR.Spec.Tests.Soundness Fir.LeanIR.Spec.Tests.OwnershipCall \
		Fir.Validation.SpecCorpus \
		Fir.Wasm.Examples \
		Fir.Wasm.Emit.Examples \
		Fir.Compiler.LCNF.CheckpointExamples Fir.Compiler.LCNF.CheckpointReadback \
		Fir.Compiler.LCNF.CheckpointShadowExamples Fir.Compiler.LCNF.ReifyExamples \
		Fir.LeanIR.HygieneTests Fir.Validation \
		Fir.Wasm.ClosureFlowTests Fir.Wasm.LowerCacheTests Fir.Wasm.LowerErasureTests \
		Fir.Wasm.Concrete Fir.Wasm.Concrete.Examples Fir.Wasm.Concrete.SpecBridgeTests \
		Fir.Wasm.Emit.ModuleSource Fir.Wasm.Emit.NativeSymbol \
		Fir.Wasm.Emit.Tests.NatMultiplication Fir.Wasm.Emit.Tests.SymbolicValidatorEquations \
		Fir.Compiler.GeneralCoverageExamples Fir.Compiler.LinkCoverageGeneral \
		Fir.Wasm.Bits32 Fir.Wasm.Bits32.Tests

validation-build:
	@bash scripts/quiet-run.sh validation-build -- lake build \
		fir-native-oracle fir-direct-native fir-direct-lcnf fir-wasm-scalar-surface Fir.Validation

scalar-surface-check:
	@if test "$(FIR_VALIDATION_NO_BUILD)" = 1 && test -x .lake/build/bin/fir-wasm-scalar-surface; then \
		mkdir -p _build; \
		bash scripts/quiet-run.sh scalar-surface-build -- .lake/build/bin/fir-wasm-scalar-surface _build/wasm-scalar-surface.wasm; \
	else \
		bash scripts/quiet-run.sh scalar-surface-build -- lake exe fir-wasm-scalar-surface _build/wasm-scalar-surface.wasm; \
	fi
	@bash scripts/quiet-run.sh scalar-surface-check -- node scripts/test_wasm_scalar_surface.mjs _build/wasm-scalar-surface.wasm

private-float-check:
	@if test "$(FIR_VALIDATION_NO_BUILD)" != 1; then $(MAKE) --no-print-directory build; fi
	@bash scripts/quiet-run.sh private-float-source -- lake env lean bugs/repro/FloatBits.lean
	@bash scripts/quiet-run.sh private-float-v8 -- node bugs/repro/float-bits.mjs

inspect:
	@bash scripts/quiet-run.sh inspect -- lake lean Inspect

validate-harness:
	@bash -euo pipefail -c '\
		pids=(); \
		bash scripts/quiet-run.sh validate-clean -- python3 scripts/test_clean_validation.py & pids+=($$!); \
		bash scripts/quiet-run.sh validate-interpreters-test -- python3 scripts/test_validate_interpreters.py & pids+=($$!); \
		bash scripts/quiet-run.sh validate-reuse-test -- python3 scripts/test_validation_reuse.py & pids+=($$!); \
		bash scripts/quiet-run.sh validation-parallel-test -- python3 scripts/test_validation_parallel.py & pids+=($$!); \
		bash scripts/quiet-run.sh float-transport-test -- node scripts/test_wasm_bit_exact_float_transport.mjs & pids+=($$!); \
		bash scripts/quiet-run.sh wasm-externals-test -- node scripts/test_wasm_validation_externals.mjs & pids+=($$!); \
		bash scripts/quiet-run.sh wasm-browser-layout-test -- node --test scripts/test_wasm_browser_layout.mjs & pids+=($$!); \
		status=0; \
		for pid in "$${pids[@]}"; do wait "$$pid" || status=$$?; done; \
		exit "$$status"'

VALIDATION_BUILD_FLAGS := $(if $(filter 1,$(FIR_VALIDATION_NO_BUILD)),--no-build,)

validate:
	@if test "$(FIR_SKIP_VALIDATE_HARNESS)" != 1; then $(MAKE) --no-print-directory validate-harness; fi
	@bash scripts/quiet-run.sh validate-native-lcnf -- python3 scripts/validate_interpreters.py $(VALIDATION_BUILD_FLAGS) --plan validation-plans/native-lcnf.json
	@bash scripts/quiet-run.sh validate-native-lcnf-receipt -- python3 scripts/validate_interpreters.py --verify-matrix _build/validation/matrix.json

validate-direct-lcnf:
	@bash scripts/quiet-run.sh validate-direct-lcnf -- python3 scripts/validate_interpreters.py \
		$(VALIDATION_BUILD_FLAGS) \
		--plan validation-plans/direct-lcnf.json \
		--out-dir _build/validation-direct-lcnf
	@bash scripts/quiet-run.sh validate-direct-lcnf-receipt -- python3 scripts/validate_interpreters.py \
		--verify-matrix _build/validation-direct-lcnf/matrix.json

validate-v8:
	@bash scripts/quiet-run.sh validate-v8 -- python3 scripts/validate_interpreters.py \
		$(VALIDATION_BUILD_FLAGS) \
		--plan validation-plans/native-lcnf-v8-scalars.json \
		--out-dir _build/validation-v8
	@bash scripts/quiet-run.sh validate-v8-receipt -- python3 scripts/validate_interpreters.py \
		--verify-matrix _build/validation-v8/matrix.json

validate-source-from-v8: validate-v8
	@bash scripts/quiet-run.sh validate-source-reuse -- python3 scripts/verify_validation_reuse.py \
		--receipt _build/validation-v8/evidence-receipt.json \
		--plan validation-plans/native-lcnf.json

validate-native-oracle-attestations:
	@if test "$(FIR_SKIP_ATTESTATION_DEPS)" != 1; then $(MAKE) --no-print-directory validate-v8; fi
	@bash scripts/quiet-run.sh oracle-attestations -- python3 scripts/record_backend_comparisons.py \
		--evidence-receipt _build/validation-v8/evidence-receipt.json \
		--policy validation-plans/native-oracle-attestations.json
	@bash scripts/quiet-run.sh oracle-attestations-receipt -- python3 scripts/record_backend_comparisons.py \
		--verify-attestations \
		_build/validation-comparison-attestations/attestations.json \
		--policy validation-plans/native-oracle-attestations.json

validate-coverage-index:
	@if test "$(FIR_SKIP_COVERAGE_DEPS)" != 1; then \
		$(MAKE) --no-print-directory validate-harness validate validate-v8 validate-direct-lcnf validate-native-oracle-attestations; \
	fi
	@bash scripts/quiet-run.sh validation-coverage-index -- python3 scripts/validation_coverage_index.py \
		--plan validation-plans/coverage-index.json \
		--out _build/validation-coverage/index.json
	@bash scripts/quiet-run.sh validation-coverage-receipt -- python3 scripts/validation_coverage_index.py \
		--verify-index _build/validation-coverage/index.json

no-placeholders:
	@if rg -n -w "sorry|admit" Fir docs Inspect FirValidation*.lean; then \
		echo "Found proof placeholders"; \
		exit 1; \
	fi

bug-cards:
	@bash scripts/quiet-run.sh bug-cards -- python3 scripts/validate_bug_cards.py

trusted-assumptions:
	@bash scripts/quiet-run.sh trusted-assumptions -- python3 scripts/validate_trusted_assumptions.py \
		--profile lean-4.37.1 --lean-project "$(CURDIR)"

build-coverage:
	@bash scripts/quiet-run.sh build-coverage-tests -- python3 -B scripts/test_check_build_coverage.py
	@bash scripts/quiet-run.sh build-coverage -- python3 -B scripts/check_build_coverage.py

proof-trust-sources:
	@bash scripts/quiet-run.sh proof-trust-sources -- python3 integration/talos/check-proof-trust.py --sources-only

proof-trust-tests:
	@bash scripts/quiet-run.sh proof-trust-tests -- python3 integration/talos/test_proof_trust.py
	@bash scripts/quiet-run.sh axiom-walk-tests -- python3 -B scripts/test_axiom_walk.py

# Prepares the official Talos project and forces its compiled inventory audit.
proof-trust:
	@bash scripts/quiet-run.sh proof-trust -- python3 integration/talos/check-proof-trust.py

tooling-unit-check:
	@$(MAKE) --no-print-directory -C tooling unit-check
	@bash scripts/quiet-run.sh wasm-runtime-unit -- node --test integration/wasm-runtime/fir-wasm-runtime.test.mjs

tooling-check:
	@$(MAKE) --no-print-directory -C tooling check FIR_BINARYEN_DIR="$(FIR_BINARYEN_DIR)"

.PHONY: clean-validation check-run

clean-validation:
	@bash scripts/quiet-run.sh clean-validation -- python3 scripts/clean_validation.py

check:
	@$(MAKE) --no-print-directory clean-validation
	@$(MAKE) --no-print-directory check-run
	@if test "$(FIR_KEEP_VALIDATION)" != 1; then $(MAKE) --no-print-directory clean-validation; fi

# Internal gate graph: consumers finish verifying the same run before cleanup.
# Wave 1 overlaps build+examples+validation-build with source/unit checks (zero
# .lake/build or _build writes). Wave 2 overlaps validate-v8 with the shorter
# native/direct/surface/float suites. Wave 3 verifies the combined coverage index.
check-run:
	@bash -euo pipefail -c '\
		( $(MAKE) --no-print-directory build && \
		  $(MAKE) --no-print-directory examples && \
		  $(MAKE) --no-print-directory validation-build ) & \
		pid_build=$$!; \
		( $(MAKE) --no-print-directory tooling-unit-check ) & \
		pid_tooling=$$!; \
		( $(MAKE) --no-print-directory validate-harness ) & \
		pid_harness=$$!; \
		( $(MAKE) --no-print-directory bug-cards trusted-assumptions build-coverage \
		    proof-trust-sources proof-trust-tests no-placeholders ) & \
		pid_audits=$$!; \
		status=0; \
		for pid in "$$pid_build" "$$pid_tooling" "$$pid_harness" "$$pid_audits"; do \
			wait "$$pid" || status=$$?; \
		done; \
		if [[ "$$status" != 0 ]]; then exit "$$status"; fi; \
		( $(MAKE) --no-print-directory FIR_VALIDATION_NO_BUILD=1 validate-v8 && \
		  $(MAKE) --no-print-directory FIR_SKIP_ATTESTATION_DEPS=1 validate-native-oracle-attestations ) & \
		pid_v8=$$!; \
		( $(MAKE) --no-print-directory FIR_VALIDATION_NO_BUILD=1 FIR_SKIP_VALIDATE_HARNESS=1 validate && \
		  $(MAKE) --no-print-directory FIR_VALIDATION_NO_BUILD=1 validate-direct-lcnf && \
		  $(MAKE) --no-print-directory FIR_VALIDATION_NO_BUILD=1 scalar-surface-check && \
		  $(MAKE) --no-print-directory FIR_VALIDATION_NO_BUILD=1 private-float-check ) & \
		pid_other=$$!; \
		wait "$$pid_v8" || status=$$?; \
		wait "$$pid_other" || status=$$?; \
		if [[ "$$status" != 0 ]]; then exit "$$status"; fi; \
		$(MAKE) --no-print-directory FIR_SKIP_COVERAGE_DEPS=1 validate-coverage-index'

beam:
	lean-beam sync Fir/LeanIR.lean
	lean-beam sync Fir/Wasm.lean
	lean-beam sync Fir.lean
	lean-beam sync Fir/LeanIR/HygieneExamples.lean
	lean-beam sync Fir/LeanIR/InterpreterExamples.lean
	lean-beam sync Fir/Validation/Protocol.lean
	lean-beam sync Fir/Validation/Corpus.lean
	lean-beam sync Fir/Validation/LCNF.lean
	lean-beam sync Fir/Validation/DirectLCNF.lean
	lean-beam sync Fir/Validation.lean
	lean-beam sync FirValidationNative.lean
	lean-beam sync FirValidationLCNF.lean
	lean-beam sync FirValidationDirectNative.lean
	lean-beam sync FirValidationDirectLCNF.lean
	lean-beam sync FirValidationWasm.lean
	lean-beam sync Fir/Wasm/Examples.lean
	lean-beam sync Inspect

talos-setup:
	@if test "$(FIR_SKIP_TALOS_SETUP)" != 1; then \
		bash scripts/quiet-run.sh talos-setup -- bash tooling/talos-435/setup.sh; \
	fi

talos-check:
	@bash scripts/quiet-run.sh talos-check -- bash tooling/talos-435/check.sh

talos-artifact-check:
	@bash integration/talos/artifact/check.sh

land-gate:
	@bash scripts/with-build-lock.sh land-gate -- bash -euo pipefail -c '\
		keep_validation="$${FIR_KEEP_VALIDATION:-0}"; \
		$(MAKE) --no-print-directory FIR_KEEP_VALIDATION=1 check; \
		$(MAKE) --no-print-directory talos-setup; \
		$(MAKE) --no-print-directory FIR_SKIP_TALOS_SETUP=1 FIR_SKIP_TALOS_SETUP_TEST=1 talos-check; \
		$(MAKE) --no-print-directory FIR_SKIP_TALOS_SETUP=1 FIR_SKIP_TALOS_DIFFERENTIAL_BUILD=1 talos-artifact-check & \
		pid_artifact=$$!; \
		( $(MAKE) --no-print-directory FIR_SKIP_TALOS_SETUP=1 blueprint && \
		  $(MAKE) --no-print-directory FIR_SKIP_TALOS_SETUP=1 blueprint-targets ) & \
		pid_blueprint=$$!; \
		status=0; \
		wait "$$pid_artifact" || status=$$?; \
		wait "$$pid_blueprint" || status=$$?; \
		if [[ "$$status" == 0 && "$$keep_validation" != 1 ]]; then \
			$(MAKE) --no-print-directory clean-validation; \
		fi; \
		exit "$$status"'

clean:
	@bash scripts/quiet-run.sh clean -- lake clean

blueprint: talos-setup
	@set -eu; \
		export TMPDIR="$(CURDIR)/.deps/tmp"; \
		mkdir -p "$$TMPDIR"; \
		cd blueprint; \
		LEAN_SRC_PATH=$$(LEAN_SRC_PATH= lake env printenv LEAN_SRC_PATH); \
		export LEAN_SRC_PATH; \
		bash ../scripts/quiet-run.sh blueprint-discover -- lake exe vbp discover; \
		bash ../scripts/quiet-run.sh blueprint-deps -- lake build FirBlueprint; \
		bash ../scripts/quiet-run.sh blueprint -- lake exe vbp build; \
		bash ../scripts/quiet-run.sh blueprint-retirement-queue -- \
			python3 -B ../scripts/proof_swarm.py queue --all; \
		bash ../scripts/quiet-run.sh blueprint-five-counts -- \
			python3 -B ../scripts/proof_swarm.py counts --with-totals; \
		bash ../scripts/quiet-run.sh blueprint-links -- \
			python3 -B check-site.py _out/site/html-multi --base-path /lean-fir/

blueprint-targets: talos-setup
	@python3 -B scripts/test_proof_swarm.py
	@python3 -B scripts/test_audit_blueprint_axioms.py
	@bash scripts/quiet-run.sh blueprint-targets -- \
		python3 scripts/audit_blueprint_axioms.py --build
	@set -eu; \
		export TMPDIR="$(CURDIR)/.deps/tmp"; \
		mkdir -p "$$TMPDIR"; \
		cd blueprint; \
		bash ../scripts/quiet-run.sh blueprint-test-deps -- \
			lake build +Fir.LeanIR.Arch +Fir.Compiler.Target +Fir.Compiler.TargetProbes \
				+Fir.Wasm.ValidateLaws +FirTalos.Binary; \
		for file in Tests/*.lean; do \
			[ -e "$$file" ] || continue; \
			name=$${file##*/}; \
			bash ../scripts/quiet-run.sh "blueprint-$${name%.lean}" -- lake env lean "$$file"; \
		done
