#!/usr/bin/env python3
"""LCNF-specific execution and coverage policy for interpreter validation."""

from __future__ import annotations

import json
import sys
from pathlib import Path

from validation_harness import (
    PROTOCOL_VERSION,
    BackendAudit,
    BackendRun,
    BuildContext,
    RunContext,
    ValidationError,
    ValidationFinding,
    ValidationTool,
    records_from_output,
    resolve_lake_command,
    result_map,
    run,
    validation_tool_from_file,
    write_process_artifacts,
)


LCNF_MANIFEST_FIELDS = {
    "requiredLcnfForms",
    "requiredExecutedLcnfForms",
    "requiredExecutedLcnfFormCounts",
    "requiredExecutedLcnfFormTrace",
    "requiredAdministrativeStepKinds",
    "requiredExternals",
    "requiredExecutedExternals",
    "requiredExecutedExternalCounts",
    "requiredExecutedExternalTrace",
}

ADMINISTRATIVE_STEP_KINDS = frozenset(
    {
        "admin:invoke-name",
        "admin:invoke-value",
        "admin:yield-apply",
        "admin:yield-bind",
        "admin:yield-cache",
        "admin:yield-done",
    }
)
FORM_STEP_PREFIX = "form:"


def prepare_manifest(descriptors: list[dict]) -> list[dict]:
    """Validate and canonicalize the LCNF-owned manifest extension."""
    prepared: list[dict] = []
    for descriptor in descriptors:
        case_id = descriptor["id"]
        missing = sorted(LCNF_MANIFEST_FIELDS - descriptor.keys())
        if missing:
            raise ValidationError(
                f"native corpus manifest/{case_id}: missing {', '.join(missing)}"
            )

        def checked_names(field_name: str) -> list[str]:
            values = descriptor[field_name]
            if not isinstance(values, list) or not all(
                isinstance(value, str) and value for value in values
            ):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: malformed {field_name}"
                )
            if len(set(values)) != len(values):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: duplicate {field_name}"
                )
            return sorted(values)

        def checked_optional_name_trace(field_name: str) -> list[str] | None:
            trace = descriptor[field_name]
            if trace is None:
                return None
            if not isinstance(trace, list) or not all(
                isinstance(name, str) and name for name in trace
            ):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: malformed {field_name}"
                )
            return list(trace)

        def checked_count_requirements(
            field_name: str,
            name_key: str,
            static_required_names: list[str],
            executed_required_names: list[str],
        ) -> list[dict]:
            requirements = descriptor[field_name]
            if not isinstance(requirements, list):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: malformed {field_name}"
                )
            prepared_requirements: list[dict] = []
            counted_names: set[str] = set()
            for requirement in requirements:
                if (
                    not isinstance(requirement, dict)
                    or set(requirement) != {name_key, "minimum", "maximum"}
                    or not isinstance(requirement[name_key], str)
                    or not requirement[name_key]
                    or not isinstance(requirement["minimum"], int)
                    or isinstance(requirement["minimum"], bool)
                    or requirement["minimum"] < 0
                    or (
                        requirement["maximum"] is not None
                        and (
                            not isinstance(requirement["maximum"], int)
                            or isinstance(requirement["maximum"], bool)
                            or requirement["maximum"] < requirement["minimum"]
                        )
                    )
                    or (
                        requirement["minimum"] == 0
                        and requirement["maximum"] != 0
                    )
                ):
                    raise ValidationError(
                        f"native corpus manifest/{case_id}: malformed {field_name}"
                    )
                name = requirement[name_key]
                if name in counted_names:
                    raise ValidationError(
                        f"native corpus manifest/{case_id}: duplicate {field_name}"
                    )
                counted_names.add(name)
                prepared_requirements.append(
                    {
                        name_key: name,
                        "minimum": requirement["minimum"],
                        "maximum": requirement["maximum"],
                    }
                )
            positive_names = {
                requirement[name_key]
                for requirement in prepared_requirements
                if requirement["minimum"] > 0
            }
            zero_names = counted_names - positive_names
            kind = "LCNF forms" if name_key == "form" else "externals"
            if not positive_names <= set(executed_required_names):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: counted executed "
                    f"{kind} "
                    "must also be required"
                )
            if not zero_names <= set(static_required_names):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: zero-counted {kind} "
                    "must also be statically required"
                )
            if zero_names & set(executed_required_names):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: zero-counted {kind} "
                    "cannot also be required executed"
                )
            return sorted(
                prepared_requirements,
                key=lambda requirement: requirement[name_key],
            )

        required_forms = checked_names("requiredLcnfForms")
        required_executed_forms = checked_names("requiredExecutedLcnfForms")
        prepared_count_requirements = checked_count_requirements(
            "requiredExecutedLcnfFormCounts",
            "form",
            required_forms,
            required_executed_forms,
        )
        required_executed_form_trace = checked_optional_name_trace(
            "requiredExecutedLcnfFormTrace"
        )
        if required_executed_form_trace is not None:
            if not set(required_executed_forms) <= set(
                required_executed_form_trace
            ):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: "
                    "requiredExecutedLcnfFormTrace must contain every "
                    "requiredExecutedLcnfForms name"
                )
            trace_counts = trace_name_counts(required_executed_form_trace)
            unsatisfied_trace_counts = unsatisfied_count_requirements(
                prepared_count_requirements,
                trace_counts,
                "form",
            )
            if unsatisfied_trace_counts:
                raise ValidationError(
                    f"native corpus manifest/{case_id}: "
                    "requiredExecutedLcnfFormTrace violates "
                    "requiredExecutedLcnfFormCounts"
                )

        required_administrative_step_kinds = checked_names(
            "requiredAdministrativeStepKinds"
        )
        unknown_required_step_kinds = sorted(
            set(required_administrative_step_kinds)
            - ADMINISTRATIVE_STEP_KINDS
        )
        if unknown_required_step_kinds:
            raise ValidationError(
                f"native corpus manifest/{case_id}: "
                "unknown requiredAdministrativeStepKinds: "
                + ",".join(unknown_required_step_kinds)
            )

        required_externals = checked_names("requiredExternals")
        required_executed_externals = checked_names("requiredExecutedExternals")
        prepared_external_count_requirements = checked_count_requirements(
            "requiredExecutedExternalCounts",
            "external",
            required_externals,
            required_executed_externals,
        )
        required_executed_external_trace = checked_optional_name_trace(
            "requiredExecutedExternalTrace"
        )
        if required_executed_external_trace is not None:
            trace_names = set(required_executed_external_trace)
            if trace_names != set(required_executed_externals):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: "
                    "requiredExecutedExternalTrace names must exactly match "
                    "requiredExecutedExternals"
                )
            if not trace_names <= set(required_externals):
                raise ValidationError(
                    f"native corpus manifest/{case_id}: "
                    "requiredExecutedExternalTrace names must be statically required"
                )
            trace_counts = trace_name_counts(required_executed_external_trace)
            unsatisfied_trace_counts = unsatisfied_count_requirements(
                prepared_external_count_requirements,
                trace_counts,
                "external",
            )
            if unsatisfied_trace_counts:
                raise ValidationError(
                    f"native corpus manifest/{case_id}: "
                    "requiredExecutedExternalTrace violates "
                    "requiredExecutedExternalCounts"
                )

        effect_externals = {
            projection["external"] for projection in descriptor["effectProjections"]
        }
        if not effect_externals <= (
            set(required_externals) & set(required_executed_externals)
        ):
            raise ValidationError(
                f"native corpus manifest/{case_id}: effect projection externals "
                "must be required and executed"
            )

        item = dict(descriptor)
        item["requiredLcnfForms"] = required_forms
        item["requiredExecutedLcnfForms"] = required_executed_forms
        item["requiredExecutedLcnfFormCounts"] = prepared_count_requirements
        item["requiredExecutedLcnfFormTrace"] = required_executed_form_trace
        item["requiredAdministrativeStepKinds"] = (
            required_administrative_step_kinds
        )
        item["requiredExternals"] = required_externals
        item["requiredExecutedExternals"] = required_executed_externals
        item["requiredExecutedExternalCounts"] = (
            prepared_external_count_requirements
        )
        item["requiredExecutedExternalTrace"] = required_executed_external_trace
        prepared.append(item)
    return prepared


def diagnostics(record: dict) -> dict[str, str]:
    result: dict[str, str] = {}
    items = record.get("diagnostics", [])
    if not isinstance(items, list):
        raise ValidationError(
            f"{record.get('backend', 'backend')}/{record.get('caseId', '?')}: "
            "malformed diagnostics"
        )
    for item in items:
        if (
            not isinstance(item, dict)
            or not isinstance(item.get("key"), str)
            or not item["key"]
            or not isinstance(item.get("value"), str)
        ):
            raise ValidationError(
                f"{record.get('backend', 'backend')}/{record.get('caseId', '?')}: "
                "malformed diagnostic"
            )
        if item["key"] in result:
            raise ValidationError(
                f"{record.get('backend', 'backend')}/{record.get('caseId', '?')}: "
                f"duplicate diagnostic {item['key']}"
            )
        result[item["key"]] = item["value"]
    return result


def diagnostic_forms(record: dict | None, key: str) -> tuple[bool, list[str]]:
    """Return whether a comma-separated form diagnostic exists and its set."""
    if record is None:
        return False, []
    values = diagnostics(record)
    if key not in values:
        return False, []
    forms = [form.strip() for form in values[key].split(",") if form.strip()]
    return True, sorted(set(forms))


def diagnostic_named_counts(
    record: dict | None, key: str, name_key: str
) -> tuple[bool, dict[str, int] | None]:
    """Return a JSON named-count diagnostic, preserving absence vs invalidity."""
    if record is None:
        return False, {}
    values = diagnostics(record)
    if key not in values:
        return False, {}
    try:
        items = json.loads(values[key])
    except (TypeError, json.JSONDecodeError):
        return True, None
    if not isinstance(items, list):
        return True, None
    counts: dict[str, int] = {}
    for item in items:
        if (
            not isinstance(item, dict)
            or set(item) != {name_key, "count"}
            or not isinstance(item[name_key], str)
            or not item[name_key]
            or not isinstance(item["count"], int)
            or isinstance(item["count"], bool)
            or item["count"] <= 0
            or item[name_key] in counts
        ):
            return True, None
        counts[item[name_key]] = item["count"]
    return True, dict(sorted(counts.items()))


def diagnostic_name_trace(
    record: dict | None, key: str
) -> tuple[bool, list[str] | None]:
    """Return an ordered JSON name trace, preserving absence vs invalidity."""
    if record is None:
        return False, []
    values = diagnostics(record)
    if key not in values:
        return False, []
    try:
        trace = json.loads(values[key])
    except (TypeError, json.JSONDecodeError):
        return True, None
    if not isinstance(trace, list) or not all(
        isinstance(name, str) and name for name in trace
    ):
        return True, None
    return True, trace


def trace_name_counts(trace: list[str]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for name in trace:
        counts[name] = counts.get(name, 0) + 1
    return dict(sorted(counts.items()))


def step_trace_inventory(
    trace: list[str],
) -> tuple[list[str], dict[str, int], list[str]]:
    """Project form steps, count administrative kinds, and retain unknown kinds."""
    forms: list[str] = []
    administrative: list[str] = []
    unknown: list[str] = []
    for kind in trace:
        if kind.startswith(FORM_STEP_PREFIX) and kind != FORM_STEP_PREFIX:
            forms.append(kind[len(FORM_STEP_PREFIX) :])
        elif kind in ADMINISTRATIVE_STEP_KINDS:
            administrative.append(kind)
        else:
            unknown.append(kind)
    return forms, trace_name_counts(administrative), unknown


def named_count_items(
    counts: dict[str, int], name_key: str, value_key: str
) -> list[dict]:
    return [
        {name_key: name, value_key: count}
        for name, count in sorted(counts.items())
    ]


def required_count_observations(
    requirements: list[dict], observed: dict[str, int], name_key: str
) -> list[dict]:
    """Project every required name to an explicit observed count, including zero."""
    return [
        {
            name_key: requirement[name_key],
            "count": observed.get(requirement[name_key], 0),
        }
        for requirement in requirements
    ]


def unsatisfied_count_requirements(
    requirements: list[dict], observed: dict[str, int], name_key: str
) -> list[dict]:
    """Return count requirements violated below or above their inclusive bounds."""
    unsatisfied: list[dict] = []
    for requirement in requirements:
        count = observed.get(requirement[name_key], 0)
        maximum = requirement["maximum"]
        if count < requirement["minimum"] or (
            maximum is not None and count > maximum
        ):
            unsatisfied.append({**requirement, "observed": count})
    return unsatisfied


def render_count_violations(items: list[dict], name_key: str) -> str:
    """Render deterministic below-minimum and above-maximum count failures."""
    rendered: list[str] = []
    for item in items:
        if item["observed"] < item["minimum"]:
            rendered.append(
                f"{item[name_key]}={item['observed']}<{item['minimum']}"
            )
        else:
            rendered.append(
                f"{item[name_key]}={item['observed']}>{item['maximum']}"
            )
    return ",".join(rendered)


def positive_int_diagnostic(record: dict | None, key: str) -> tuple[bool, int | None]:
    """Return a positive decimal diagnostic, preserving absence vs invalidity."""
    if record is None:
        return False, None
    values = diagnostics(record)
    if key not in values:
        return False, None
    raw_value = values[key]
    if not raw_value.isdecimal():
        return True, None
    value = int(raw_value)
    return True, value if value > 0 else None


def coverage_report(
    descriptors: list[dict],
    results: dict[str, dict],
    selected: list[str],
    *,
    backend: str = "lcnf",
) -> tuple[dict, list[ValidationFinding]]:
    """Build deterministic static and executed LCNF and external coverage."""
    descriptor_by_id = {descriptor["id"]: descriptor for descriptor in descriptors}
    cases: list[dict] = []
    findings: list[ValidationFinding] = []
    static_required: set[str] = set()
    static_observed: set[str] = set()
    executed_required: set[str] = set()
    executed_observed: set[str] = set()
    static_missing_count = 0
    executed_missing_count = 0
    executed_diagnostic_count = 0
    executed_requirement_count = 0
    executed_count_diagnostic_count = 0
    executed_count_valid_diagnostic_count = 0
    executed_count_requirement_count = 0
    executed_count_upper_bound_case_count = 0
    executed_count_zero_case_count = 0
    executed_count_zero_requirement_count = 0
    executed_count_missing_count = 0
    executed_count_required_totals: dict[str, int] = {}
    executed_count_bounded_maximum_totals: dict[str, int] = {}
    executed_count_observed_totals: dict[str, int] = {}
    executed_form_trace_diagnostic_count = 0
    executed_form_trace_valid_diagnostic_count = 0
    executed_form_trace_consistent_diagnostic_count = 0
    executed_form_trace_requirement_count = 0
    executed_form_trace_mismatch_count = 0
    executed_form_trace_event_count = 0
    executed_static_consistent_case_count = 0
    executed_unexpected_static_form_count = 0
    executed_step_trace_diagnostic_count = 0
    executed_step_trace_valid_diagnostic_count = 0
    executed_step_trace_complete_coverage_count = 0
    executed_step_trace_form_projection_count = 0
    executed_step_trace_observed_count = 0
    executed_step_trace_classified_count = 0
    executed_step_trace_unclassified_count = 0
    executed_step_trace_form_count = 0
    executed_step_trace_administrative_count = 0
    executed_step_trace_administrative_totals: dict[str, int] = {}
    executed_step_trace_administrative_required: set[str] = set()
    executed_step_trace_administrative_requirement_count = 0
    executed_step_trace_administrative_missing_count = 0
    static_external_required: set[str] = set()
    static_external_observed: set[str] = set()
    executed_external_required: set[str] = set()
    executed_external_observed: set[str] = set()
    static_external_missing_count = 0
    executed_external_missing_count = 0
    static_external_diagnostic_count = 0
    executed_external_diagnostic_count = 0
    static_external_missing_diagnostic_count = 0
    executed_external_missing_diagnostic_count = 0
    static_external_requirement_count = 0
    executed_external_requirement_count = 0
    executed_external_count_diagnostic_count = 0
    executed_external_count_valid_diagnostic_count = 0
    executed_external_count_requirement_count = 0
    executed_external_count_upper_bound_case_count = 0
    executed_external_count_zero_case_count = 0
    executed_external_count_zero_requirement_count = 0
    executed_external_count_missing_count = 0
    executed_external_count_required_totals: dict[str, int] = {}
    executed_external_count_bounded_maximum_totals: dict[str, int] = {}
    executed_external_count_observed_totals: dict[str, int] = {}
    executed_external_trace_diagnostic_count = 0
    executed_external_trace_valid_diagnostic_count = 0
    executed_external_trace_consistent_diagnostic_count = 0
    executed_external_trace_requirement_count = 0
    executed_external_trace_mismatch_count = 0
    executed_external_trace_event_count = 0
    interpreter_steps: list[int] = []

    for case_id in sorted(selected):
        descriptor = descriptor_by_id[case_id]
        record = results.get(case_id)
        static_present, observed_static = diagnostic_forms(record, "lcnf-forms")
        executed_present, observed_executed = diagnostic_forms(
            record, "executed-lcnf-forms"
        )
        executed_counts_present, observed_executed_counts = diagnostic_named_counts(
            record, "executed-lcnf-form-counts", "form"
        )
        (
            executed_form_trace_present,
            observed_executed_form_trace,
        ) = diagnostic_name_trace(record, "executed-lcnf-form-trace")
        (
            executed_step_trace_present,
            observed_executed_step_trace,
        ) = diagnostic_name_trace(record, "executed-step-trace")
        steps_present, steps = positive_int_diagnostic(record, "interpreter-steps")
        static_external_present, observed_static_externals = diagnostic_forms(
            record, "externals"
        )
        static_external_missing_present, reported_missing_static_externals = (
            diagnostic_forms(record, "missing-externals")
        )
        executed_external_present, observed_executed_externals = diagnostic_forms(
            record, "executed-externals"
        )
        (
            executed_external_counts_present,
            observed_executed_external_counts,
        ) = diagnostic_named_counts(record, "executed-external-counts", "external")
        (
            executed_external_trace_present,
            observed_executed_external_trace,
        ) = diagnostic_name_trace(record, "executed-external-trace")
        executed_external_missing_present, reported_missing_executed_externals = (
            diagnostic_forms(record, "missing-executed-externals")
        )
        required_static = descriptor["requiredLcnfForms"]
        required_executed = descriptor["requiredExecutedLcnfForms"]
        required_executed_counts = descriptor["requiredExecutedLcnfFormCounts"]
        required_executed_form_trace = descriptor[
            "requiredExecutedLcnfFormTrace"
        ]
        required_administrative_step_kinds = descriptor[
            "requiredAdministrativeStepKinds"
        ]
        required_static_externals = descriptor["requiredExternals"]
        required_executed_externals = descriptor["requiredExecutedExternals"]
        required_executed_external_counts = descriptor[
            "requiredExecutedExternalCounts"
        ]
        required_executed_external_trace = descriptor[
            "requiredExecutedExternalTrace"
        ]
        executed_obligations_active = bool(required_executed)
        executed_count_obligations_active = bool(required_executed_counts)
        executed_count_upper_bounds_active = any(
            requirement["maximum"] is not None
            for requirement in required_executed_counts
        )
        executed_count_zero_counts_active = any(
            requirement["minimum"] == 0
            for requirement in required_executed_counts
        )
        executed_form_trace_obligations_active = (
            required_executed_form_trace is not None
        )
        administrative_step_obligations_active = bool(
            required_administrative_step_kinds
        )
        static_external_obligations_active = bool(required_static_externals)
        executed_external_obligations_active = bool(required_executed_externals)
        executed_external_count_obligations_active = bool(
            required_executed_external_counts
        )
        executed_external_count_upper_bounds_active = any(
            requirement["maximum"] is not None
            for requirement in required_executed_external_counts
        )
        executed_external_count_zero_counts_active = any(
            requirement["minimum"] == 0
            for requirement in required_executed_external_counts
        )
        executed_external_trace_obligations_active = (
            required_executed_external_trace is not None
        )
        missing_static = sorted(set(required_static) - set(observed_static))
        missing_executed = sorted(set(required_executed) - set(observed_executed))
        observed_count_map = observed_executed_counts or {}
        observed_form_trace = observed_executed_form_trace or []
        form_trace_names_consistent = (
            observed_executed_form_trace is not None
            and (
                not executed_present
                or sorted(set(observed_form_trace)) == observed_executed
            )
        )
        form_trace_counts_consistent = (
            observed_executed_form_trace is not None
            and (
                not executed_counts_present
                or observed_executed_counts is None
                or trace_name_counts(observed_form_trace) == observed_count_map
            )
        )
        form_trace_matches_required = (
            observed_executed_form_trace == required_executed_form_trace
            if (
                executed_form_trace_present
                and observed_executed_form_trace is not None
                and executed_form_trace_obligations_active
            )
            else None
        )
        observed_step_trace = observed_executed_step_trace or []
        (
            step_trace_form_projection,
            step_trace_administrative_counts,
            step_trace_unknown_kinds,
        ) = step_trace_inventory(observed_step_trace)
        step_trace_valid = (
            executed_step_trace_present
            and observed_executed_step_trace is not None
            and not step_trace_unknown_kinds
        )
        step_trace_complete_coverage = (
            len(observed_step_trace) == steps
            if step_trace_valid and steps is not None
            else None
        )
        step_trace_form_projection_consistent = (
            step_trace_form_projection == observed_form_trace
            if (
                step_trace_valid
                and executed_form_trace_present
                and observed_executed_form_trace is not None
            )
            else None
        )
        missing_administrative_step_kinds = sorted(
            set(required_administrative_step_kinds)
            - set(step_trace_administrative_counts)
        )
        unexpected_executed_forms = (
            sorted(set(observed_executed) - set(observed_static))
            if static_present and executed_present
            else []
        )
        executed_static_consistent = (
            static_present and executed_present and not unexpected_executed_forms
        )
        unsatisfied_executed_counts = unsatisfied_count_requirements(
            required_executed_counts, observed_count_map, "form"
        )
        missing_static_externals = sorted(
            set(required_static_externals) - set(observed_static_externals)
        )
        missing_executed_externals = sorted(
            set(required_executed_externals) - set(observed_executed_externals)
        )
        observed_external_count_map = observed_executed_external_counts or {}
        observed_external_trace = observed_executed_external_trace or []
        external_trace_names_consistent = (
            observed_executed_external_trace is not None
            and (
                not executed_external_present
                or sorted(set(observed_external_trace))
                == observed_executed_externals
            )
        )
        external_trace_counts_consistent = (
            observed_executed_external_trace is not None
            and (
                not executed_external_counts_present
                or observed_executed_external_counts is None
                or trace_name_counts(observed_external_trace)
                == observed_external_count_map
            )
        )
        external_trace_matches_required = (
            observed_executed_external_trace
            == required_executed_external_trace
            if (
                executed_external_trace_present
                and observed_executed_external_trace is not None
                and executed_external_trace_obligations_active
            )
            else None
        )
        unsatisfied_executed_external_counts = unsatisfied_count_requirements(
            required_executed_external_counts,
            observed_external_count_map,
            "external",
        )

        static_required.update(required_static)
        static_observed.update(observed_static)
        executed_required.update(required_executed)
        executed_observed.update(observed_executed)
        static_missing_count += len(missing_static)
        executed_missing_count += len(missing_executed)
        executed_diagnostic_count += int(executed_present)
        executed_requirement_count += int(executed_obligations_active)
        executed_count_diagnostic_count += int(executed_counts_present)
        executed_count_valid_diagnostic_count += int(
            executed_counts_present and observed_executed_counts is not None
        )
        executed_count_requirement_count += int(executed_count_obligations_active)
        executed_count_upper_bound_case_count += int(
            executed_count_upper_bounds_active
        )
        executed_count_zero_case_count += int(executed_count_zero_counts_active)
        executed_count_zero_requirement_count += sum(
            requirement["minimum"] == 0
            for requirement in required_executed_counts
        )
        executed_count_missing_count += len(unsatisfied_executed_counts)
        for requirement in required_executed_counts:
            form = requirement["form"]
            executed_count_required_totals[form] = (
                executed_count_required_totals.get(form, 0)
                + requirement["minimum"]
            )
            if requirement["maximum"] is not None:
                executed_count_bounded_maximum_totals[form] = (
                    executed_count_bounded_maximum_totals.get(form, 0)
                    + requirement["maximum"]
                )
        if observed_executed_counts is not None:
            for form, count in observed_executed_counts.items():
                executed_count_observed_totals[form] = (
                    executed_count_observed_totals.get(form, 0) + count
                )
        executed_form_trace_diagnostic_count += int(executed_form_trace_present)
        executed_form_trace_valid_diagnostic_count += int(
            executed_form_trace_present
            and observed_executed_form_trace is not None
        )
        executed_form_trace_consistent_diagnostic_count += int(
            executed_form_trace_present
            and form_trace_names_consistent
            and form_trace_counts_consistent
        )
        executed_form_trace_requirement_count += int(
            executed_form_trace_obligations_active
        )
        executed_form_trace_mismatch_count += int(
            form_trace_matches_required is False
        )
        if observed_executed_form_trace is not None:
            executed_form_trace_event_count += len(observed_executed_form_trace)
        executed_static_consistent_case_count += int(executed_static_consistent)
        executed_unexpected_static_form_count += len(unexpected_executed_forms)
        executed_step_trace_diagnostic_count += int(executed_step_trace_present)
        executed_step_trace_valid_diagnostic_count += int(step_trace_valid)
        executed_step_trace_complete_coverage_count += int(
            step_trace_complete_coverage is True
        )
        executed_step_trace_form_projection_count += int(
            step_trace_form_projection_consistent is True
        )
        if observed_executed_step_trace is not None:
            executed_step_trace_observed_count += len(observed_executed_step_trace)
            executed_step_trace_classified_count += (
                len(step_trace_form_projection)
                + sum(step_trace_administrative_counts.values())
            )
            executed_step_trace_unclassified_count += len(
                step_trace_unknown_kinds
            )
            executed_step_trace_form_count += len(step_trace_form_projection)
            executed_step_trace_administrative_count += sum(
                step_trace_administrative_counts.values()
            )
            for kind, count in step_trace_administrative_counts.items():
                executed_step_trace_administrative_totals[kind] = (
                    executed_step_trace_administrative_totals.get(kind, 0)
                    + count
                )
        executed_step_trace_administrative_required.update(
            required_administrative_step_kinds
        )
        executed_step_trace_administrative_requirement_count += int(
            administrative_step_obligations_active
        )
        executed_step_trace_administrative_missing_count += len(
            missing_administrative_step_kinds
        )
        static_external_required.update(required_static_externals)
        static_external_observed.update(observed_static_externals)
        executed_external_required.update(required_executed_externals)
        executed_external_observed.update(observed_executed_externals)
        static_external_missing_count += len(missing_static_externals)
        executed_external_missing_count += len(missing_executed_externals)
        static_external_diagnostic_count += int(static_external_present)
        executed_external_diagnostic_count += int(executed_external_present)
        static_external_missing_diagnostic_count += int(
            static_external_missing_present
        )
        executed_external_missing_diagnostic_count += int(
            executed_external_missing_present
        )
        static_external_requirement_count += int(static_external_obligations_active)
        executed_external_requirement_count += int(
            executed_external_obligations_active
        )
        executed_external_count_diagnostic_count += int(
            executed_external_counts_present
        )
        executed_external_count_valid_diagnostic_count += int(
            executed_external_counts_present
            and observed_executed_external_counts is not None
        )
        executed_external_count_requirement_count += int(
            executed_external_count_obligations_active
        )
        executed_external_count_upper_bound_case_count += int(
            executed_external_count_upper_bounds_active
        )
        executed_external_count_zero_case_count += int(
            executed_external_count_zero_counts_active
        )
        executed_external_count_zero_requirement_count += sum(
            requirement["minimum"] == 0
            for requirement in required_executed_external_counts
        )
        executed_external_count_missing_count += len(
            unsatisfied_executed_external_counts
        )
        for requirement in required_executed_external_counts:
            external = requirement["external"]
            executed_external_count_required_totals[external] = (
                executed_external_count_required_totals.get(external, 0)
                + requirement["minimum"]
            )
            if requirement["maximum"] is not None:
                executed_external_count_bounded_maximum_totals[external] = (
                    executed_external_count_bounded_maximum_totals.get(external, 0)
                    + requirement["maximum"]
                )
        if observed_executed_external_counts is not None:
            for external, count in observed_executed_external_counts.items():
                executed_external_count_observed_totals[external] = (
                    executed_external_count_observed_totals.get(external, 0)
                    + count
                )
        executed_external_trace_diagnostic_count += int(
            executed_external_trace_present
        )
        executed_external_trace_valid_diagnostic_count += int(
            executed_external_trace_present
            and observed_executed_external_trace is not None
        )
        executed_external_trace_consistent_diagnostic_count += int(
            executed_external_trace_present
            and external_trace_names_consistent
            and external_trace_counts_consistent
        )
        executed_external_trace_requirement_count += int(
            executed_external_trace_obligations_active
        )
        executed_external_trace_mismatch_count += int(
            external_trace_matches_required is False
        )
        if observed_executed_external_trace is not None:
            executed_external_trace_event_count += len(
                observed_executed_external_trace
            )
        if steps is not None:
            interpreter_steps.append(steps)

        def audit_finding(message: str) -> None:
            findings.append(ValidationFinding("audit", message, backend, case_id))

        if missing_static:
            audit_finding(
                f"missing required static LCNF forms: {','.join(missing_static)}"
            )
        if missing_executed:
            audit_finding(
                "missing required executed LCNF forms: "
                f"{','.join(missing_executed)}"
            )
        if unexpected_executed_forms:
            audit_finding(
                "executed LCNF forms absent from the compiled artifact: "
                f"{','.join(unexpected_executed_forms)}"
            )
        if unsatisfied_executed_counts:
            audit_finding(
                "executed LCNF form counts outside required bounds: "
                + render_count_violations(unsatisfied_executed_counts, "form")
            )
        if missing_static_externals:
            audit_finding(
                "missing required static externals: "
                f"{','.join(missing_static_externals)}"
            )
        if missing_executed_externals:
            audit_finding(
                "missing required executed externals: "
                f"{','.join(missing_executed_externals)}"
            )
        if unsatisfied_executed_external_counts:
            audit_finding(
                "executed external counts outside required bounds: "
                + render_count_violations(
                    unsatisfied_executed_external_counts, "external"
                )
            )
        if record is not None and not executed_present:
            audit_finding("missing executed-lcnf-forms diagnostic")
        if record is not None and not executed_counts_present:
            audit_finding("missing executed-lcnf-form-counts diagnostic")
        elif record is not None and observed_executed_counts is None:
            audit_finding(
                "executed-lcnf-form-counts must be a unique JSON array of "
                "positive form counts"
            )
        elif (
            record is not None
            and executed_present
            and sorted(observed_executed_counts) != observed_executed
        ):
            audit_finding(
                "executed-lcnf-form-counts diagnostic disagrees with "
                "executed-lcnf-forms"
            )
        if record is not None and not executed_form_trace_present:
            audit_finding("missing executed-lcnf-form-trace diagnostic")
        elif record is not None and observed_executed_form_trace is None:
            audit_finding(
                "executed-lcnf-form-trace must be a JSON array of "
                "nonempty form names"
            )
        else:
            if (
                record is not None
                and executed_present
                and not form_trace_names_consistent
            ):
                audit_finding(
                    "executed-lcnf-form-trace diagnostic disagrees with "
                    "executed-lcnf-forms"
                )
            if (
                record is not None
                and observed_executed_counts is not None
                and not form_trace_counts_consistent
            ):
                audit_finding(
                    "executed-lcnf-form-trace diagnostic disagrees with "
                    "executed-lcnf-form-counts"
                )
            if record is not None and form_trace_matches_required is False:
                audit_finding(
                    "executed LCNF form trace differs from exact requirement "
                    f"(required={json.dumps(required_executed_form_trace, separators=(',', ':'))}; "
                    f"observed={json.dumps(observed_form_trace, separators=(',', ':'))})"
                )
        if record is not None and not executed_step_trace_present:
            audit_finding("missing executed-step-trace diagnostic")
        elif record is not None and observed_executed_step_trace is None:
            audit_finding(
                "executed-step-trace must be a JSON array of nonempty step kinds"
            )
        elif record is not None:
            if step_trace_unknown_kinds:
                audit_finding(
                    "executed-step-trace contains unknown step kinds: "
                    + ",".join(sorted(set(step_trace_unknown_kinds)))
                )
            else:
                if (
                    steps is not None
                    and step_trace_complete_coverage is False
                ):
                    audit_finding(
                        "executed-step-trace does not cover every interpreter step "
                        f"(trace={len(observed_step_trace)}; steps={steps})"
                    )
                if step_trace_form_projection_consistent is False:
                    audit_finding(
                        "executed-step-trace form projection disagrees with "
                        "executed-lcnf-form-trace"
                    )
                if missing_administrative_step_kinds:
                    audit_finding(
                        "missing required administrative step kinds: "
                        + ",".join(missing_administrative_step_kinds)
                    )
        if record is not None and not steps_present:
            audit_finding("missing interpreter-steps diagnostic")
        elif record is not None and steps is None:
            audit_finding("interpreter-steps must be a positive integer")
        if record is not None and not static_external_present:
            audit_finding("missing externals diagnostic")
        if record is not None and not static_external_missing_present:
            audit_finding("missing missing-externals diagnostic")
        elif reported_missing_static_externals != missing_static_externals:
            audit_finding(
                "missing-externals diagnostic disagrees with obligations "
                f"(reported={','.join(reported_missing_static_externals)}; "
                f"computed={','.join(missing_static_externals)})"
            )
        if record is not None and not executed_external_present:
            audit_finding("missing executed-externals diagnostic")
        if record is not None and not executed_external_counts_present:
            audit_finding("missing executed-external-counts diagnostic")
        elif record is not None and observed_executed_external_counts is None:
            audit_finding(
                "executed-external-counts must be a unique JSON array of "
                "positive external counts"
            )
        elif (
            record is not None
            and executed_external_present
            and sorted(observed_executed_external_counts)
            != observed_executed_externals
        ):
            audit_finding(
                "executed-external-counts diagnostic disagrees with "
                "executed-externals"
            )
        if record is not None and not executed_external_trace_present:
            audit_finding("missing executed-external-trace diagnostic")
        elif record is not None and observed_executed_external_trace is None:
            audit_finding(
                "executed-external-trace must be a JSON array of "
                "nonempty external names"
            )
        else:
            if (
                record is not None
                and executed_external_present
                and not external_trace_names_consistent
            ):
                audit_finding(
                    "executed-external-trace diagnostic disagrees with "
                    "executed-externals"
                )
            if (
                record is not None
                and observed_executed_external_counts is not None
                and not external_trace_counts_consistent
            ):
                audit_finding(
                    "executed-external-trace diagnostic disagrees with "
                    "executed-external-counts"
                )
            if (
                record is not None
                and external_trace_matches_required is False
            ):
                audit_finding(
                    "executed external trace differs from exact requirement "
                    f"(required={json.dumps(required_executed_external_trace, separators=(',', ':'))}; "
                    f"observed={json.dumps(observed_external_trace, separators=(',', ':'))})"
                )
        if record is not None and not executed_external_missing_present:
            audit_finding("missing missing-executed-externals diagnostic")
        elif reported_missing_executed_externals != missing_executed_externals:
            audit_finding(
                "missing-executed-externals diagnostic disagrees with "
                "obligations "
                f"(reported={','.join(reported_missing_executed_externals)}; "
                f"computed={','.join(missing_executed_externals)})"
            )

        cases.append(
            {
                "caseId": case_id,
                "static": {
                    "diagnosticPresent": static_present,
                    "requiredForms": required_static,
                    "observedForms": observed_static,
                    "missingRequiredForms": missing_static,
                },
                "executed": {
                    "diagnosticPresent": executed_present,
                    "obligationsActive": executed_obligations_active,
                    "requiredForms": required_executed,
                    "observedForms": observed_executed,
                    "missingRequiredForms": missing_executed,
                    "formCounts": {
                        "diagnosticPresent": executed_counts_present,
                        "diagnosticValid": (
                            executed_counts_present
                            and observed_executed_counts is not None
                        ),
                        "obligationsActive": executed_count_obligations_active,
                        "upperBoundsActive": executed_count_upper_bounds_active,
                        "zeroCountsActive": executed_count_zero_counts_active,
                        "required": required_executed_counts,
                        "requiredObservations": required_count_observations(
                            required_executed_counts, observed_count_map, "form"
                        ),
                        "observed": named_count_items(
                            observed_count_map, "form", "count"
                        ),
                        "unsatisfied": unsatisfied_executed_counts,
                    },
                    "formTrace": {
                        "diagnosticPresent": executed_form_trace_present,
                        "diagnosticValid": (
                            executed_form_trace_present
                            and observed_executed_form_trace is not None
                        ),
                        "namesConsistent": form_trace_names_consistent,
                        "countsConsistent": form_trace_counts_consistent,
                        "obligationsActive": (
                            executed_form_trace_obligations_active
                        ),
                        "required": required_executed_form_trace,
                        "observed": observed_form_trace,
                        "matchesRequired": form_trace_matches_required,
                    },
                    "staticConsistency": {
                        "consistent": executed_static_consistent,
                        "unexpectedForms": unexpected_executed_forms,
                    },
                    "stepTrace": {
                        "diagnosticPresent": executed_step_trace_present,
                        "diagnosticValid": step_trace_valid,
                        "completeCoverage": step_trace_complete_coverage,
                        "formProjectionConsistent": (
                            step_trace_form_projection_consistent
                        ),
                        "observed": observed_step_trace,
                        "formSteps": step_trace_form_projection,
                        "administrativeCounts": named_count_items(
                            step_trace_administrative_counts, "kind", "count"
                        ),
                        "administrativeObligationsActive": (
                            administrative_step_obligations_active
                        ),
                        "requiredAdministrativeKinds": (
                            required_administrative_step_kinds
                        ),
                        "missingRequiredAdministrativeKinds": (
                            missing_administrative_step_kinds
                        ),
                        "unknownKinds": step_trace_unknown_kinds,
                    },
                    "interpreterSteps": steps,
                },
                "externals": {
                    "static": {
                        "diagnosticPresent": static_external_present,
                        "missingDiagnosticPresent": static_external_missing_present,
                        "obligationsActive": static_external_obligations_active,
                        "requiredNames": required_static_externals,
                        "observedNames": observed_static_externals,
                        "missingRequiredNames": missing_static_externals,
                        "reportedMissingNames": reported_missing_static_externals,
                    },
                    "executed": {
                        "diagnosticPresent": executed_external_present,
                        "missingDiagnosticPresent": executed_external_missing_present,
                        "obligationsActive": executed_external_obligations_active,
                        "requiredNames": required_executed_externals,
                        "observedNames": observed_executed_externals,
                        "missingRequiredNames": missing_executed_externals,
                        "reportedMissingNames": reported_missing_executed_externals,
                        "counts": {
                            "diagnosticPresent": executed_external_counts_present,
                            "diagnosticValid": (
                                executed_external_counts_present
                                and observed_executed_external_counts is not None
                            ),
                            "obligationsActive": (
                                executed_external_count_obligations_active
                            ),
                            "upperBoundsActive": (
                                executed_external_count_upper_bounds_active
                            ),
                            "zeroCountsActive": (
                                executed_external_count_zero_counts_active
                            ),
                            "required": required_executed_external_counts,
                            "requiredObservations": required_count_observations(
                                required_executed_external_counts,
                                observed_external_count_map,
                                "external",
                            ),
                            "observed": named_count_items(
                                observed_external_count_map, "external", "count"
                            ),
                            "unsatisfied": unsatisfied_executed_external_counts,
                        },
                        "trace": {
                            "diagnosticPresent": executed_external_trace_present,
                            "diagnosticValid": (
                                executed_external_trace_present
                                and observed_executed_external_trace is not None
                            ),
                            "namesConsistent": external_trace_names_consistent,
                            "countsConsistent": external_trace_counts_consistent,
                            "obligationsActive": (
                                executed_external_trace_obligations_active
                            ),
                            "required": required_executed_external_trace,
                            "observed": observed_external_trace,
                            "matchesRequired": external_trace_matches_required,
                        },
                    },
                },
            }
        )

    report = {
        "version": PROTOCOL_VERSION,
        "backend": backend,
        "caseCount": len(cases),
        "summary": {
            "static": {
                "requiredForms": sorted(static_required),
                "observedForms": sorted(static_observed),
                "missingObligationCount": static_missing_count,
            },
            "executed": {
                "casesWithRequirements": executed_requirement_count,
                "casesWithDiagnostics": executed_diagnostic_count,
                "requiredForms": sorted(executed_required),
                "observedForms": sorted(executed_observed),
                "missingObligationCount": executed_missing_count,
                "formCounts": {
                    "casesWithRequirements": executed_count_requirement_count,
                    "casesWithUpperBounds": executed_count_upper_bound_case_count,
                    "casesWithZeroRequirements": executed_count_zero_case_count,
                    "zeroRequirementCount": executed_count_zero_requirement_count,
                    "casesWithDiagnostics": executed_count_diagnostic_count,
                    "casesWithValidDiagnostics": (
                        executed_count_valid_diagnostic_count
                    ),
                    "requiredMinimums": named_count_items(
                        executed_count_required_totals, "form", "minimum"
                    ),
                    "boundedMaximums": named_count_items(
                        executed_count_bounded_maximum_totals,
                        "form",
                        "maximum",
                    ),
                    "observed": named_count_items(
                        executed_count_observed_totals, "form", "count"
                    ),
                    "unsatisfiedObligationCount": executed_count_missing_count,
                },
                "formTrace": {
                    "casesWithRequirements": executed_form_trace_requirement_count,
                    "casesWithDiagnostics": executed_form_trace_diagnostic_count,
                    "casesWithValidDiagnostics": (
                        executed_form_trace_valid_diagnostic_count
                    ),
                    "casesWithConsistentDiagnostics": (
                        executed_form_trace_consistent_diagnostic_count
                    ),
                    "mismatchedObligationCount": (
                        executed_form_trace_mismatch_count
                    ),
                    "observedEventCount": executed_form_trace_event_count,
                },
                "staticConsistency": {
                    "casesConsistent": executed_static_consistent_case_count,
                    "unexpectedFormCount": (
                        executed_unexpected_static_form_count
                    ),
                },
                "stepTrace": {
                    "casesWithDiagnostics": (
                        executed_step_trace_diagnostic_count
                    ),
                    "casesWithValidDiagnostics": (
                        executed_step_trace_valid_diagnostic_count
                    ),
                    "casesWithCompleteCoverage": (
                        executed_step_trace_complete_coverage_count
                    ),
                    "casesWithConsistentFormProjection": (
                        executed_step_trace_form_projection_count
                    ),
                    "observedStepCount": executed_step_trace_observed_count,
                    "classifiedStepCount": (
                        executed_step_trace_classified_count
                    ),
                    "unclassifiedStepCount": (
                        executed_step_trace_unclassified_count
                    ),
                    "formStepCount": executed_step_trace_form_count,
                    "administrativeStepCount": (
                        executed_step_trace_administrative_count
                    ),
                    "administrativeKinds": named_count_items(
                        executed_step_trace_administrative_totals,
                        "kind",
                        "count",
                    ),
                    "casesWithAdministrativeRequirements": (
                        executed_step_trace_administrative_requirement_count
                    ),
                    "requiredAdministrativeKinds": sorted(
                        executed_step_trace_administrative_required
                    ),
                    "missingAdministrativeObligationCount": (
                        executed_step_trace_administrative_missing_count
                    ),
                    "unobservedAdministrativeKinds": sorted(
                        ADMINISTRATIVE_STEP_KINDS
                        - set(executed_step_trace_administrative_totals)
                    ),
                },
                "totalInterpreterSteps": sum(interpreter_steps),
                "minimumInterpreterSteps": min(interpreter_steps, default=None),
                "maximumInterpreterSteps": max(interpreter_steps, default=None),
            },
            "externals": {
                "static": {
                    "casesWithRequirements": static_external_requirement_count,
                    "casesWithDiagnostics": static_external_diagnostic_count,
                    "casesWithMissingDiagnostics": (
                        static_external_missing_diagnostic_count
                    ),
                    "requiredNames": sorted(static_external_required),
                    "observedNames": sorted(static_external_observed),
                    "missingObligationCount": static_external_missing_count,
                },
                "executed": {
                    "casesWithRequirements": executed_external_requirement_count,
                    "casesWithDiagnostics": executed_external_diagnostic_count,
                    "casesWithMissingDiagnostics": (
                        executed_external_missing_diagnostic_count
                    ),
                    "requiredNames": sorted(executed_external_required),
                    "observedNames": sorted(executed_external_observed),
                    "missingObligationCount": executed_external_missing_count,
                    "counts": {
                        "casesWithRequirements": (
                            executed_external_count_requirement_count
                        ),
                        "casesWithUpperBounds": (
                            executed_external_count_upper_bound_case_count
                        ),
                        "casesWithZeroRequirements": (
                            executed_external_count_zero_case_count
                        ),
                        "zeroRequirementCount": (
                            executed_external_count_zero_requirement_count
                        ),
                        "casesWithDiagnostics": (
                            executed_external_count_diagnostic_count
                        ),
                        "casesWithValidDiagnostics": (
                            executed_external_count_valid_diagnostic_count
                        ),
                        "requiredMinimums": named_count_items(
                            executed_external_count_required_totals,
                            "external",
                            "minimum",
                        ),
                        "boundedMaximums": named_count_items(
                            executed_external_count_bounded_maximum_totals,
                            "external",
                            "maximum",
                        ),
                        "observed": named_count_items(
                            executed_external_count_observed_totals,
                            "external",
                            "count",
                        ),
                        "unsatisfiedObligationCount": (
                            executed_external_count_missing_count
                        ),
                    },
                    "trace": {
                        "casesWithRequirements": (
                            executed_external_trace_requirement_count
                        ),
                        "casesWithDiagnostics": (
                            executed_external_trace_diagnostic_count
                        ),
                        "casesWithValidDiagnostics": (
                            executed_external_trace_valid_diagnostic_count
                        ),
                        "casesWithConsistentDiagnostics": (
                            executed_external_trace_consistent_diagnostic_count
                        ),
                        "mismatchedObligationCount": (
                            executed_external_trace_mismatch_count
                        ),
                        "observedEventCount": executed_external_trace_event_count,
                    },
                },
            },
        },
        "cases": cases,
    }
    return report, findings


def write_coverage_artifact(out_dir: Path, report: dict) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "coverage.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )


class LcnfAdapter:
    name = "lcnf"

    def __init__(self) -> None:
        self.engine: Path | None = None
        self.lean_path: str | None = None
        self.tools: tuple[ValidationTool, ...] | None = None

    def prepare_manifest(self, descriptors: list[dict]) -> list[dict]:
        return prepare_manifest(descriptors)

    def build(self, context: BuildContext) -> None:
        self.engine = None
        self.lean_path = None
        self.tools = None
        if not context.no_build:
            built = run(["lake", "build", "Fir.Validation"], context.root)
            if built.returncode != 0:
                sys.stderr.write(built.stdout + built.stderr)
                raise ValidationError("failed to build LCNF validation backend")
        self.engine = resolve_lake_command(context.root, "lean")
        runner = context.root / "FirValidationLCNF.lean"
        module = (
            context.root
            / ".lake"
            / "build"
            / "lib"
            / "lean"
            / "Fir"
            / "Validation"
            / "LCNF.olean"
        )
        self.tools = (
            validation_tool_from_file(
                self.name, "engine", "lean-toolchain/bin/lean", self.engine
            ),
            validation_tool_from_file(
                self.name, "runner-source", "FirValidationLCNF.lean", runner
            ),
            validation_tool_from_file(
                self.name,
                "module",
                ".lake/build/lib/lean/Fir/Validation/LCNF.olean",
                module,
            ),
        )
        environment = run(
            ["lake", "env", "printenv", "LEAN_PATH"], context.root
        )
        if environment.returncode != 0 or not environment.stdout.strip():
            raise ValidationError("failed to resolve LCNF validation LEAN_PATH")
        self.lean_path = environment.stdout.strip()

    def verify_tools(self) -> None:
        if self.engine is None or self.tools is None:
            raise ValidationError("LCNF adapter must be built before execution")
        current: list[ValidationTool] = []
        for tool in self.tools:
            if tool.source_path is None:
                raise ValidationError("LCNF tool has no source path")
            current.append(
                validation_tool_from_file(
                    tool.backend,
                    tool.kind,
                    tool.name,
                    tool.source_path,
                )
            )
        if tuple(current) != self.tools:
            raise ValidationError("LCNF validation tools changed during run")

    def execute(self, context: RunContext) -> BackendRun:
        self.verify_tools()
        if self.engine is None or self.lean_path is None or self.tools is None:
            raise ValidationError("LCNF adapter must be built before execution")
        command = [str(self.engine), "FirValidationLCNF.lean"]
        completed = run(
            command,
            context.root,
            extra_env={
                "LEAN_PATH": self.lean_path,
                "FIR_VALIDATION_LCNF_OUT_DIR": str(context.out_dir),
            },
        )
        execution_artifacts = write_process_artifacts(
            context.out_dir / self.name, completed, self.name
        )
        self.verify_tools()
        backend_run = BackendRun(
            self.name,
            context.all_cases,
            tools=list(self.tools),
            artifacts=list(execution_artifacts),
        )
        if completed.returncode != 0:
            backend_run.findings.append(
                ValidationFinding(
                    "execution",
                    f"process exited {completed.returncode}",
                    self.name,
                )
            )
            backend_run.blocked_cases.update(context.selected)
            return backend_run
        backend_run.results = result_map(
            records_from_output(completed.stdout, command), self.name
        )
        return backend_run

    def audit(self, context: RunContext, backend_run: BackendRun) -> BackendAudit:
        report, findings = coverage_report(
            context.descriptors, backend_run.results, context.selected
        )
        write_coverage_artifact(context.out_dir / self.name, report)
        return BackendAudit(report, findings)
