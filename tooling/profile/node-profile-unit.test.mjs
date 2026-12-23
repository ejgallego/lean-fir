import assert from "node:assert/strict";
import test from "node:test";

import {
  makeProfileQuality,
  profileQualityPolicy,
  residentHelperFamily,
  summarizeCpuProfile,
} from "./node-profile-lib.mjs";

function frame(id, functionName, url = "wasm://fixture") {
  return { id, callFrame: { functionName, url } };
}

test("groups cropped self samples by retained identity and helper family",
  () => {
    const sidecar = {
      functions: [
        { name: "Example.run", origin: "lean-source",
          compilerShape: "ordinary" },
        { name: "fir_heap_alloc", origin: "resident-helper",
          compilerShape: "ordinary" },
        { name: "fir_dec_once", origin: "resident-helper",
          compilerShape: "ordinary" },
      ],
    };
    const profile = {
      startTime: 0,
      endTime: 100,
      nodes: [
        frame(1, "wasm-function[0]"),
        frame(2, "wasm-function[1]"),
        frame(3, "wasm-function[2]"),
        frame(4, "dispatch", "file:///driver.mjs"),
      ],
      samples: [1, 2, 2, 3, 4],
      timeDeltas: [10, 20, 20, 20, 30],
    };
    const summary = summarizeCpuProfile(profile, sidecar);
    assert.equal(summary.totalSampleMicros, 100);
    assert.deepEqual(Object.fromEntries(summary.groups.map(({ name,
      selfMicros }) => [name, selfMicros])), {
      "resident/allocation": 40,
      "host-or-runtime/unattributed": 30,
      "resident/reference-counting": 20,
      "lean-source/function": 10,
    });
    const cropped = summarizeCpuProfile(profile, sidecar, {
      startMicros: 30,
      durationMicros: 40,
    });
    assert.equal(cropped.totalSampleMicros, 40);
    assert.deepEqual(cropped.groups, [
      { name: "resident/allocation", selfMicros: 20 },
      { name: "resident/reference-counting", selfMicros: 20 },
    ]);
  });

test("keeps unresolved Wasm and host frames explicit", () => {
  const profile = {
    startTime: 0,
    endTime: 30,
    nodes: [
      frame(1, "wasm-function[8]"),
      frame(2, "dispatch", "file:///driver.mjs"),
    ],
    samples: [1, 2],
  };
  const summary = summarizeCpuProfile(profile, { functions: [] }, {
    startMicros: 5,
    durationMicros: 20,
  });
  assert.equal(summary.window.method, "uniform-profile-interval/v1");
  assert.equal(summary.window.rawProfileMicros, 30);
  assert.equal(summary.totalSampleMicros, 20);
  assert.equal(summary.unresolvedWasmMicros, 10);
  assert.equal(summary.hostMicros, 10);
  assert.deepEqual(summary.groups, [
    { name: "host-or-runtime/unattributed", selfMicros: 10 },
    { name: "wasm/unattributed", selfMicros: 10 },
  ]);
  assert.throws(() => summarizeCpuProfile(profile, { functions: [] }, {
    requireTimeDeltas: true,
  }), /requires sample time deltas/);
});

test("attributes Wasm self samples to immediate recursive, Wasm, and host callers",
  () => {
    const sidecar = {
      functions: [
        { name: "Example.run", origin: "lean-source",
          compilerShape: "ordinary" },
        { name: "fir_dec_once", origin: "resident-helper",
          compilerShape: "ordinary" },
        { name: "fir_alloc_ctor_10", origin: "resident-helper",
          compilerShape: "ordinary" },
      ],
    };
    const withChildren = (node, children) => ({ ...node, children });
    const profile = {
      startTime: 0,
      endTime: 60,
      nodes: [
        withChildren(frame(1, "(root)", ""), [2, 5, 9]),
        withChildren(frame(2, "wasm-function[0]"), [3, 4]),
        withChildren(frame(3, "wasm-function[1]"), [8]),
        withChildren(frame(4, "wasm-function[2]"), [6]),
        withChildren(frame(5, "callback", "file:///driver.mjs"), [7]),
        frame(6, "wasm-function[1]"),
        frame(7, "wasm-function[1]"),
        frame(8, "wasm-function[1]"),
        frame(9, "wasm-function[1]"),
      ],
      samples: [3, 8, 4, 6, 7, 9],
      timeDeltas: [10, 10, 10, 10, 10, 10],
    };
    const summary = summarizeCpuProfile(profile, sidecar, {
      strictFunctionIndices: true,
    });
    assert.equal(summary.callerAttribution.attributedWasmSelfSamples, 6);
    const releaseCallers = summary.callerEdges.filter(({ targetIndex }) =>
      targetIndex === 1);
    assert.deepEqual(releaseCallers.map(({ caller, selfSamples }) => ({
      kind: caller.kind,
      index: caller.index,
      name: caller.name,
      selfSamples,
    })), [
      { kind: "host-or-runtime", index: null, name: "callback",
        selfSamples: 1 },
      { kind: "root", index: null, name: null, selfSamples: 1 },
      { kind: "wasm", index: 0, name: "Example.run", selfSamples: 1 },
      { kind: "wasm", index: 1, name: "fir_dec_once", selfSamples: 1 },
      { kind: "wasm", index: 2, name: "fir_alloc_ctor_10", selfSamples: 1 },
    ]);
    const constructor = summary.callerEdges.find(({ targetIndex }) =>
      targetIndex === 2);
    assert.equal(constructor.caller.index, 0);
    assert.equal(constructor.caller.name, "Example.run");
  });

test("does not reconstruct an absent sampled caller from the static call graph", () => {
  const sidecar = {
    functions: [
      { name: "Fixture.leaf", origin: "lean-source" },
      { name: "Fixture.entry", origin: "lean-source", directCallees: [0] },
    ],
  };
  const profile = {
    startTime: 0,
    endTime: 20,
    nodes: [
      { ...frame(1, "(root)", ""), children: [2, 4] },
      { ...frame(2, "js-to-wasm:i:i", ""), children: [3] },
      frame(3, "wasm-function[0]"),
      frame(4, "wasm-function[1]"),
    ],
    samples: [3, 3],
    timeDeltas: [10, 10],
  };
  const summary = summarizeCpuProfile(profile, sidecar, {
    strictFunctionIndices: true,
    requireTimeDeltas: true,
  });
  assert.equal(summary.callerAttribution.attributedWasmSelfSamples, 2);
  assert.equal(summary.callerEdges.length, 1);
  assert.equal(summary.callerEdges[0].targetName, "Fixture.leaf");
  assert.equal(summary.callerEdges[0].caller.kind, "host-or-runtime");
  assert.equal(summary.callerEdges[0].caller.name, "js-to-wasm:i:i");
  assert.equal(summary.callerEdges[0].selfSamples, 2);
  assert(!summary.callerEdges.some(({ caller }) => caller.name === "Fixture.entry"));
});

test("rejects malformed CPU profile parent graphs", () => {
  const sidecar = { functions: [] };
  const base = {
    startTime: 0,
    endTime: 1,
    samples: [1],
    timeDeltas: [1],
  };
  assert.throws(() => summarizeCpuProfile({
    ...base,
    nodes: [frame(1, "host"), frame(1, "host-again")],
  }, sidecar), /duplicate node ids/);
  assert.throws(() => summarizeCpuProfile({
    ...base,
    nodes: [{ ...frame(1, "host"), children: [2] }],
  }, sidecar), /missing child 2/);
  assert.throws(() => summarizeCpuProfile({
    ...base,
    nodes: [
      { ...frame(1, "host"), children: [3] },
      { ...frame(2, "host"), children: [3] },
      frame(3, "host"),
    ],
  }, sidecar), /multiple parents/);
  assert.throws(() => summarizeCpuProfile({
    ...base,
    nodes: [
      { ...frame(1, "host"), children: [2] },
      { ...frame(2, "host"), children: [1] },
    ],
  }, sidecar), /parent graph contains a cycle/);
});

test("classifies boxing separately and rejects malformed profiles", () => {
  assert.equal(residentHelperFamily("fir_float_box"), "resident/boxing");
  assert.equal(residentHelperFamily("fir_float_unbox"), "resident/boxing");
  assert.equal(residentHelperFamily("fir_heap_alloc"),
    "resident/allocation");
  assert.equal(residentHelperFamily("fir_ext_Array_getInternalBorrowed"),
    "resident/array");
  assert.equal(residentHelperFamily("fir_ext_USize_ofNat"),
    "resident/numeric");
  assert.equal(residentHelperFamily("Illuminate._fir_bit_exact"),
    "resident/other");
  const valid = {
    startTime: 0,
    endTime: 1,
    nodes: [frame(1, "dispatch", "file:///driver.mjs")],
    samples: [1],
    timeDeltas: [1],
  };
  assert.throws(() => summarizeCpuProfile({ ...valid, samples: [] },
    { functions: [] }), /contains no samples/);
  assert.throws(() => summarizeCpuProfile({ ...valid, samples: [2] },
    { functions: [] }), /missing node 2/);
  assert.throws(() => summarizeCpuProfile({ ...valid, timeDeltas: [-1] },
    { functions: [] }), /negative total sample duration/);
  assert.throws(() => summarizeCpuProfile({ ...valid,
    samples: [1, 1], timeDeltas: [10, -50] }, { functions: [] }),
  /negative total sample duration/);
  for (const badDelta of [Number.NaN, Number.POSITIVE_INFINITY,
    Number.NEGATIVE_INFINITY, "10", null]) {
    assert.throws(() => summarizeCpuProfile({ ...valid,
      timeDeltas: [badDelta] }, { functions: [] }), /invalid sample delta/);
  }
  assert.throws(() => summarizeCpuProfile({ ...valid,
    samples: [1, 1], timeDeltas: [1e308, 1e308] }, { functions: [] }),
  /exceed finite bounds/);
  assert.throws(() => summarizeCpuProfile({ ...valid,
    samples: [1, 1], timeDeltas: [1] }, { functions: [] }),
  /time deltas do not match/);
  assert.throws(() => summarizeCpuProfile(valid, { functions: [] }, {
    startMicros: -1,
  }), /nonnegative finite offset/);
});

test("absorbs interior negative timeDeltas across full and clipped windows",
  () => {
    const sidecar = {
      functions: [
        { name: "Example.entry", origin: "lean-source",
          compilerShape: "ordinary" },
        { name: "Example.work", origin: "lean-source",
          compilerShape: "ordinary" },
        { name: "fir_heap_alloc", origin: "resident-helper",
          compilerShape: "ordinary" },
      ],
    };
    const profile = {
      startTime: 0,
      endTime: 318,
      nodes: [
        { ...frame(1, "(root)", ""), children: [2] },
        { ...frame(2, "wasm-function[0]"), children: [3, 4] },
        frame(3, "wasm-function[1]"),
        frame(4, "wasm-function[2]"),
      ],
      samples: [2, 4, 3],
      timeDeltas: [155, -226, 389],
    };
    const full = summarizeCpuProfile(profile, sidecar, {
      strictFunctionIndices: true,
      requireTimeDeltas: true,
    });
    assert.equal(full.window.method, "phase-overlap-time-deltas/v1");
    assert.equal(full.window.rawProfileMicros, 318);
    assert.equal(full.window.monotoneProfileMicros, 318);
    assert.equal(full.window.negativeDeltaSamples, 1);
    assert.equal(full.window.negativeDeltaMicros, 226);
    assert.equal(full.window.trailingNegativeOvershootMicros, 0);
    assert.equal(full.totalSampleMicros, 318);
    assert.equal(full.sampleCount, 2);
    assert.equal(full.resolvedWasmSamples, 2);
    assert.equal(full.callerAttribution.attributedWasmSelfSamples, 2);
    assert.deepEqual(full.functions.map(({ name, selfMicros, selfSamples }) =>
      ({ name, selfMicros, selfSamples })), [
      { name: "Example.work", selfMicros: 163, selfSamples: 1 },
      { name: "Example.entry", selfMicros: 155, selfSamples: 1 },
    ]);

    const clipped = summarizeCpuProfile(profile, sidecar, {
      startMicros: 100,
      durationMicros: 100,
      strictFunctionIndices: true,
      requireTimeDeltas: true,
    });
    assert.equal(clipped.window.rawProfileMicros, 318);
    assert.equal(clipped.window.monotoneProfileMicros, 318);
    assert.equal(clipped.window.negativeDeltaSamples, 1);
    assert.equal(clipped.window.negativeDeltaMicros, 226);
    assert.equal(clipped.window.trailingNegativeOvershootMicros, 0);
    assert.equal(clipped.totalSampleMicros, 100);
    assert.equal(clipped.sampleCount, 2);
    assert.equal(clipped.callerAttribution.attributedWasmSelfSamples, 2);
    assert.deepEqual(clipped.functions.map(({ name, selfMicros,
      selfSamples }) => ({ name, selfMicros, selfSamples })), [
      { name: "Example.entry", selfMicros: 55, selfSamples: 1 },
      { name: "Example.work", selfMicros: 45, selfSamples: 1 },
    ]);

    // Leading negative delta is absorbed into the first positive advance.
    const leadingDip = summarizeCpuProfile({
      startTime: 0,
      endTime: 40,
      nodes: profile.nodes,
      samples: [4, 3],
      timeDeltas: [-10, 50],
    }, sidecar, {
      strictFunctionIndices: true,
      requireTimeDeltas: true,
    });
    assert.equal(leadingDip.window.rawProfileMicros, 40);
    assert.equal(leadingDip.window.monotoneProfileMicros, 40);
    assert.equal(leadingDip.window.negativeDeltaSamples, 1);
    assert.equal(leadingDip.window.negativeDeltaMicros, 10);
    assert.equal(leadingDip.window.trailingNegativeOvershootMicros, 0);
    assert.equal(leadingDip.totalSampleMicros, 40);
    assert.equal(leadingDip.sampleCount, 1);
    assert.deepEqual(leadingDip.functions.map(({ name, selfMicros,
      selfSamples }) => ({ name, selfMicros, selfSamples })), [
      { name: "Example.work", selfMicros: 40, selfSamples: 1 },
    ]);

    // Multi-sample recovery: the +2 sample remains below the 30 µs high-water
    // mark and is absorbed together with the -5 dip by the following +15 delta.
    const multiDip = summarizeCpuProfile({
      startTime: 0,
      endTime: 42,
      nodes: profile.nodes,
      samples: [2, 3, 4, 4, 3],
      timeDeltas: [10, 20, -5, 2, 15],
    }, sidecar, {
      strictFunctionIndices: true,
      requireTimeDeltas: true,
    });
    assert.equal(multiDip.window.rawProfileMicros, 42);
    assert.equal(multiDip.window.monotoneProfileMicros, 42);
    assert.equal(multiDip.window.negativeDeltaSamples, 1);
    assert.equal(multiDip.window.negativeDeltaMicros, 5);
    assert.equal(multiDip.window.trailingNegativeOvershootMicros, 0);
    assert.equal(multiDip.totalSampleMicros, 42);
    assert.equal(multiDip.sampleCount, 3);
    assert.deepEqual(multiDip.functions.map(({ name, selfMicros,
      selfSamples }) => ({ name, selfMicros, selfSamples })), [
      { name: "Example.work", selfMicros: 32, selfSamples: 2 },
      { name: "Example.entry", selfMicros: 10, selfSamples: 1 },
    ]);
  });

test("bounds and reports trailing negative timeDeltas against net duration",
  () => {
    const sidecar = {
      functions: [
        { name: "Example.work", origin: "lean-source",
          compilerShape: "ordinary" },
        { name: "fir_heap_alloc", origin: "resident-helper",
          compilerShape: "ordinary" },
      ],
    };
    const profile = {
      startTime: 0,
      endTime: 80,
      nodes: [
        { ...frame(1, "(root)", ""), children: [2, 3] },
        frame(2, "wasm-function[0]"),
        frame(3, "wasm-function[1]"),
      ],
      samples: [2, 3],
      timeDeltas: [100, -20],
    };
    const full = summarizeCpuProfile(profile, sidecar, {
      strictFunctionIndices: true,
      requireTimeDeltas: true,
    });
    assert.equal(full.window.rawProfileMicros, 80);
    assert.equal(full.window.monotoneProfileMicros, 100);
    assert.equal(full.window.negativeDeltaSamples, 1);
    assert.equal(full.window.negativeDeltaMicros, 20);
    assert.equal(full.window.trailingNegativeOvershootMicros, 20);
    assert.equal(full.totalSampleMicros, 80);
    assert.equal(full.sampleCount, 1);
    assert.deepEqual(full.functions.map(({ name, selfMicros, selfSamples }) =>
      ({ name, selfMicros, selfSamples })), [
      { name: "Example.work", selfMicros: 80, selfSamples: 1 },
    ]);

    const clipped = summarizeCpuProfile(profile, sidecar, {
      startMicros: 50,
      durationMicros: 50,
      strictFunctionIndices: true,
      requireTimeDeltas: true,
    });
    assert.equal(clipped.window.rawProfileMicros, 80);
    assert.equal(clipped.window.monotoneProfileMicros, 100);
    assert.equal(clipped.window.trailingNegativeOvershootMicros, 20);
    assert.equal(clipped.totalSampleMicros, 30);
    assert.equal(clipped.sampleCount, 1);

    const pastNetEnd = summarizeCpuProfile(profile, sidecar, {
      startMicros: 80,
      durationMicros: 20,
      strictFunctionIndices: true,
      requireTimeDeltas: true,
    });
    assert.equal(pastNetEnd.totalSampleMicros, 0);
    assert.equal(pastNetEnd.sampleCount, 0);
  });

test("classifies structurally bound profiles below the sample floor as screening",
  () => {
    const summary = {
      window: { method: "phase-overlap-time-deltas/v1" },
      sampleCount: profileQualityPolicy.minimumWasmSelfSamples - 1,
      resolvedWasmSamples: profileQualityPolicy.minimumWasmSelfSamples - 1,
      unresolvedWasmSamples: 0,
      hostSamples: 0,
      totalSampleMicros: 99_000,
    };
    const comparability = { eligible: true, limitations: [] };
    const screening = makeProfileQuality(summary, comparability);
    assert.equal(screening.classification, "screening");
    assert.deepEqual(screening.limitations,
      ["low-wasm-self-sample-count"]);
    const checked = makeProfileQuality({
      ...summary,
      sampleCount: profileQualityPolicy.minimumWasmSelfSamples,
      resolvedWasmSamples: profileQualityPolicy.minimumWasmSelfSamples,
    }, comparability);
    assert.equal(checked.classification, "checked-diagnostic");
    assert.deepEqual(checked.limitations, []);
  });
