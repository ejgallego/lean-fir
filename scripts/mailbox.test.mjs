import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { chmod, mkdir, mkdtemp, readdir, rename, rm, symlink, writeFile } from "node:fs/promises";
import { join, resolve } from "node:path";
import test from "node:test";
import { archiveMailbox, planArchive } from "./mailbox-archive.mjs";

import {
  bindCodexRoute,
  deliverMessage,
  inspectMailbox,
  notifyCodexSession,
  parseMessage,
  primaryCheckout,
  readCodexRoutes,
  resolveCodexRoute,
  resolveMailbox,
  unbindCodexRoute,
  validateMessages,
} from "./mailbox-lib.mjs";

const script = resolve(import.meta.dirname, "mailbox");
const scratchRoot = resolve(import.meta.dirname, "../.deps/mailbox-tests");

function message({
  id,
  thread = id,
  reply = "",
  time = "2026-08-13T14:30:00+02:00",
  from = "lean-zip/root",
  to = "fir/*",
  kind = "request",
  state = "open",
  subject = "persist interpreted constants across calls",
  fields = {},
  body = "## Request\n\nPreserve the package-scoped cache.",
}) {
  const headers = {
    protocol: "agent-mailbox/v1",
    "message-id": id,
    "thread-id": thread,
    "in-reply-to": reply,
    time,
    from,
    to,
    kind,
    state,
    ...(kind === "request" ? { "requires-ack": "true" } : {}),
    ...fields,
    subject,
  };
  return `---\n${Object.entries(headers).map(([key, value]) => `${key}: ${value}`).join("\n")}\n---\n\n${body}\n`;
}

async function withMailbox(run) {
  await mkdir(scratchRoot, { recursive: true });
  const root = await mkdtemp(join(scratchRoot, "case-"));
  const mailbox = join(root, ".fir-mailbox");
  await mkdir(mailbox, { recursive: true });
  try {
    await run(mailbox, root);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
}

async function put(mailbox, id, source) {
  await writeFile(join(mailbox, `${id}.md`), source);
}

const testSessionId = "019f6b4e-540b-77e3-b7e7-a47feb55e777";

async function sessionIndex(root, records = [
  { id: testSessionId, thread_name: "wasm-gen", updated_at: "2026-08-26T20:00:00Z" },
]) {
  const path = join(root, "session-index.jsonl");
  await writeFile(path, `${records.map((record) => JSON.stringify(record)).join("\n")}\n`);
  return path;
}

async function fakeCodex(root) {
  const path = join(root, "fake-codex.sh");
  await writeFile(path, [
    "#!/usr/bin/env bash",
    "printf '%s\\n' \"$*\" >> \"$FIR_TEST_CODEX_LOG\"",
    "if [[ \"${FIR_TEST_CODEX_FAIL:-0}\" == 1 ]]; then",
    "  echo 'session unavailable' >&2",
    "  exit 1",
    "fi",
    `echo 'Queued test message for thread ${testSessionId}.'`,
    "",
  ].join("\n"));
  await chmod(path, 0o755);
  return path;
}

function cliEnvironment({ index, codex, log, fail = false }) {
  return {
    ...process.env,
    FIR_CODEX_SESSION_INDEX: index,
    FIR_MAILBOX_CODEX: codex,
    FIR_TEST_CODEX_LOG: log,
    FIR_TEST_CODEX_FAIL: fail ? "1" : "0",
  };
}

test("documentation message examples conform to the protocol", () => {
  const source = readFileSync(resolve(import.meta.dirname, "../docs/MAILBOX_PROTOCOL.md"), "utf8");
  const examples = [...source.matchAll(/```markdown\n(---\n[\s\S]*?\n---\n[\s\S]*?)\n```/g)]
    .map((match, index) => parseMessage(`${match[1]}\n`, `documentation example ${index + 1}`));

  assert.equal(examples.length, 3, "expected request, acknowledgement, and completion examples");
  assert.deepEqual(validateMessages(examples).errors, []);
});

test("validates and summarizes a complete cross-project lifecycle", async () => {
  await withMailbox(async (mailbox) => {
    const thread = "ROOT-FIR-20260813-001";
    await put(mailbox, thread, message({ id: thread }));
    await put(mailbox, "FIR-ROOT-20260813-001", message({
      id: "FIR-ROOT-20260813-001",
      thread,
      reply: thread,
      time: "2026-08-13T15:10:00+02:00",
      from: "fir/wasm-gen",
      to: "lean-zip/root",
      kind: "acknowledgement",
      state: "claimed",
      fields: {
        owner: "fir/wasm-gen",
        worktree: ".worktrees/wasm-generation",
        branch: "wasm/generation",
        base: "515bf40",
        publication: "local-only",
      },
    }));
    await put(mailbox, "FIR-ROOT-20260813-002", message({
      id: "FIR-ROOT-20260813-002",
      thread,
      reply: "FIR-ROOT-20260813-001",
      time: "2026-08-13T18:20:00+02:00",
      from: "fir/wasm-gen",
      to: "lean-zip/root",
      kind: "completion",
      state: "completed",
      fields: {
        worktree: ".worktrees/wasm-generation",
        branch: "wasm/generation",
        base: "515bf40",
        head: "abcdef0123456789abcdef0123456789abcdef01",
        "worktree-state": "clean",
        publication: "local-only",
        disposition: "ready-for-review",
      },
    }));
    await put(mailbox, "ROOT-FIR-20260813-002", message({
      id: "ROOT-FIR-20260813-002",
      thread,
      reply: "FIR-ROOT-20260813-002",
      time: "2026-08-13T19:00:00+02:00",
      from: "lean-zip/root",
      to: "fir/wasm-gen",
      kind: "closure",
      state: "closed",
      fields: { disposition: "landed" },
    }));

    const result = inspectMailbox(mailbox);
    assert.deepEqual(result.errors, []);
    assert.deepEqual(result.threads, [{
      threadId: thread,
      state: "closed",
      subject: "persist interpreted constants across calls",
      from: "lean-zip/root",
      to: "fir/*",
      owner: "fir/wasm-gen",
      messageCount: 4,
      tail: "ROOT-FIR-20260813-002",
      updatedAt: "2026-08-13T19:00:00+02:00",
      disposition: "landed",
      worktree: ".worktrees/wasm-generation",
      branch: "wasm/generation",
      base: "515bf40",
      head: "abcdef0123456789abcdef0123456789abcdef01",
      worktreeState: "clean",
      publication: "local-only",
      integrationCheckpoint: {
        messageId: "FIR-ROOT-20260813-002",
        head: "abcdef0123456789abcdef0123456789abcdef01",
        worktree: ".worktrees/wasm-generation",
        branch: "wasm/generation",
        base: "515bf40",
        publication: "local-only",
      },
      parentThread: null,
      dependsOn: [],
    }]);
  });
});

test("integration checkpoints use one exact clean event without inherited fields", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({ id: thread }), `${thread}.md`);
  const claim = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    time: "2026-08-13T15:00:00+02:00",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: {
      owner: "fir/wasm-gen",
      worktree: ".worktrees/wasm-generation",
      branch: "wasm/generation",
      base: "515bf40",
    },
  }), "FIR-ROOT-20260813-001.md");
  const splitMetadata = parseMessage(message({
    id: "FIR-ROOT-20260813-002",
    thread,
    reply: "FIR-ROOT-20260813-001",
    time: "2026-08-13T16:00:00+02:00",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "update",
    state: "in-progress",
    fields: {
      head: "def4567def4567def4567def4567def4567def45",
      worktree: ".worktrees/wasm-generation",
      "worktree-state": "clean",
    },
  }), "FIR-ROOT-20260813-002.md");
  const result = validateMessages([request, claim, splitMetadata]);
  assert.deepEqual(result.errors, []);
  assert.equal(result.threads[0].integrationCheckpoint, null);
});

test("rejects work before a required acknowledgement", () => {
  const thread = "ROOT-FIR-20260813-001";
  const messages = [
    parseMessage(message({ id: thread }), `${thread}.md`),
    parseMessage(message({
      id: "FIR-ROOT-20260813-001",
      thread,
      reply: thread,
      from: "fir/wasm-gen",
      to: "lean-zip/root",
      kind: "update",
      state: "in-progress",
    }), "FIR-ROOT-20260813-001.md"),
  ];
  const result = validateMessages(messages);
  assert(result.errors.some((error) => error.includes("must be claimed before work updates")));
});

test("rejects forks and replies after a terminal state", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({ id: thread }), `${thread}.md`);
  const acknowledgement = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-gen" },
  }), "FIR-ROOT-20260813-001.md");
  const cancel = parseMessage(message({
    id: "ROOT-FIR-20260813-002",
    thread,
    reply: "FIR-ROOT-20260813-001",
    from: "lean-zip/root",
    to: "fir/wasm-gen",
    kind: "cancellation",
    state: "cancelled",
    fields: { disposition: "discarded" },
  }), "ROOT-FIR-20260813-002.md");
  const afterCancel = parseMessage(message({
    id: "FIR-ROOT-20260813-002",
    thread,
    reply: "ROOT-FIR-20260813-002",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "update",
    state: "in-progress",
  }), "FIR-ROOT-20260813-002.md");
  const fork = parseMessage(message({
    id: "FIR-ROOT-20260813-003",
    thread,
    reply: "FIR-ROOT-20260813-001",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "update",
    state: "in-progress",
  }), "FIR-ROOT-20260813-003.md");
  const result = validateMessages([request, acknowledgement, cancel, afterCancel, fork]);
  assert(result.errors.some((error) => error.includes("thread forks")));
  assert(result.errors.some((error) => error.includes("terminal state `cancelled`")));
});

test("rejects malformed operational metadata", () => {
  const source = message({
    id: "ROOT-FIR-20260813-001",
    fields: {
      worktree: "/tmp/not-project-relative",
      branch: "bad branch",
      base: "not-a-hash",
      publication: "maybe",
    },
  });
  const result = validateMessages([parseMessage(source, "ROOT-FIR-20260813-001.md")]);
  assert(result.errors.some((error) => error.includes("project-relative")));
  assert(result.errors.some((error) => error.includes("valid Git branch")));
  assert(result.errors.some((error) => error.includes("Git object ID")));
  assert(result.errors.some((error) => error.includes("unknown publication state")));
});

test("invalid required fields remain diagnostics instead of graph-validation crashes", () => {
  const parsed = parseMessage(message({
    id: "ROOT-FIR-20260813-001",
    from: "invalid-address",
  }), "ROOT-FIR-20260813-001.md");
  assert.doesNotThrow(() => validateMessages([parsed]));
  const result = validateMessages([parsed]);
  assert(result.errors.some((error) => error.includes("project/agent address")));
  assert.deepEqual(result.threads, []);
});

test("rejects lifecycle metadata on kinds that cannot own it", () => {
  const source = message({
    id: "ROOT-FIR-20260813-001",
    fields: {
      owner: "fir/wasm-gen",
      disposition: "implemented",
      "parent-thread": "ROOT-FIR-20260812-001",
      "depends-on": "ROOT-FIR-20260812-002",
    },
  });
  const result = validateMessages([parseMessage(source, "ROOT-FIR-20260813-001.md")]);
  assert(result.errors.some((error) => error.includes("`owner` is valid only")));
  assert(result.errors.some((error) => error.includes("`disposition` is valid only")));
  assert(!result.errors.some((error) => error.includes("`parent-thread` is valid only")));
  assert(!result.errors.some((error) => error.includes("`depends-on` is valid only")));
});

test("rejects ad hoc correspondence kinds and states", () => {
  const source = message({
    id: "ROOT-FIR-20260813-001",
    kind: "decision",
    state: "acknowledged",
    fields: { "requires-ack": "true" },
  });
  const result = validateMessages([parseMessage(source, "ROOT-FIR-20260813-001.md")]);
  assert(result.errors.some((error) => error.includes("unknown message kind `decision`")));
  assert(result.errors.some((error) => error.includes("`requires-ack` is valid only on a request")));
});

test("rejects empty optional fields and cyclic or duplicate thread links", () => {
  const thread = "ROOT-FIR-20260813-001";
  const source = message({
    id: thread,
    fields: {
      branch: "",
      worktree: "none",
      "worktree-state": "clean",
      "parent-thread": thread,
      "depends-on": `${thread}, ROOT-FIR-20260812-001, ROOT-FIR-20260812-001`,
    },
  });
  const result = validateMessages([parseMessage(source, `${thread}.md`)]);
  assert(result.errors.some((error) => error.includes("optional field `branch` must be omitted")));
  assert(result.errors.some((error) => error.includes("requires a concrete `worktree` path")));
  assert(result.errors.some((error) => error.includes("cannot name itself as its parent")));
  assert(result.errors.some((error) => error.includes("cannot depend on itself")));
  assert(result.errors.some((error) => error.includes("duplicate dependency thread ID")));
});

test("rejects normalized but impossible timestamp dates", () => {
  const source = message({
    id: "ROOT-FIR-20260230-001",
    time: "2026-02-30T14:30:00+02:00",
  });
  const result = validateMessages([parseMessage(source, "ROOT-FIR-20260230-001.md")]);
  assert(result.errors.some((error) => error.includes("valid ISO 8601 timestamp")));
});

test("requires concrete sender and owner addresses", () => {
  const request = parseMessage(message({
    id: "ROOT-FIR-20260813-001",
    from: "lean-zip/*",
  }), "ROOT-FIR-20260813-001.md");
  const acknowledgement = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread: "ROOT-FIR-20260813-001",
    reply: "ROOT-FIR-20260813-001",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/*" },
  }), "FIR-ROOT-20260813-001.md");
  const result = validateMessages([request, acknowledgement]);
  assert(result.errors.some((error) => error.includes("`from` must name a concrete agent")));
  assert(result.errors.some((error) => error.includes("`owner` must name a concrete agent")));
});

test("enforces requested-project claims and current-owner completion", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({ id: thread }), `${thread}.md`);
  const wrongClaim = parseMessage(message({
    id: "OTHER-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "other/runtime",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "other/runtime" },
  }), "OTHER-ROOT-20260813-001.md");
  let result = validateMessages([request, wrongClaim]);
  assert(result.errors.some((error) => error.includes("must match the requested project/agent address")));

  const claim = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-gen" },
  }), "FIR-ROOT-20260813-001.md");
  const wrongCompletion = parseMessage(message({
    id: "FIR-ROOT-20260813-002",
    thread,
    reply: "FIR-ROOT-20260813-001",
    from: "fir/other",
    to: "lean-zip/root",
    kind: "completion",
    state: "completed",
    fields: { disposition: "implemented" },
  }), "FIR-ROOT-20260813-002.md");
  result = validateMessages([request, claim, wrongCompletion]);
  assert(result.errors.some((error) => error.includes("completion must come from the current owner")));
});

test("cross-project replies address the other participating project", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({ id: thread }), `${thread}.md`);
  const wrongDestination = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/wasm-gen",
    to: "other/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-gen" },
  }), "FIR-ROOT-20260813-001.md");
  const result = validateMessages([request, wrongDestination]);
  assert(result.errors.some((error) => error.includes("must address project `lean-zip`")));
});

test("concrete recipients cannot be claimed by sibling agents", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({
    id: thread,
    to: "fir/wasm-gen",
  }), `${thread}.md`);
  const siblingClaim = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/wasm-proof",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-proof" },
  }), "FIR-ROOT-20260813-001.md");
  const result = validateMessages([request, siblingClaim]);
  assert(result.errors.some((error) => error.includes("must match the requested project/agent address")));
});

test("handoff transfers completion ownership while requester updates remain allowed", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({ id: thread }), `${thread}.md`);
  const claim = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-gen" },
  }), "FIR-ROOT-20260813-001.md");
  const requesterUpdate = parseMessage(message({
    id: "ROOT-FIR-20260813-002",
    thread,
    reply: "FIR-ROOT-20260813-001",
    from: "lean-zip/root",
    to: "fir/wasm-gen",
    kind: "update",
    state: "in-progress",
  }), "ROOT-FIR-20260813-002.md");
  const handoff = parseMessage(message({
    id: "FIR-ROOT-20260813-002",
    thread,
    reply: "ROOT-FIR-20260813-002",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "handoff",
    state: "in-progress",
    fields: { owner: "fir/wasm-proof" },
  }), "FIR-ROOT-20260813-002.md");
  const completion = parseMessage(message({
    id: "FIR-ROOT-20260813-003",
    thread,
    reply: "FIR-ROOT-20260813-002",
    from: "fir/wasm-proof",
    to: "lean-zip/root",
    kind: "completion",
    state: "completed",
    fields: { disposition: "ready-for-review" },
  }), "FIR-ROOT-20260813-003.md");
  const result = validateMessages([request, claim, requesterUpdate, handoff, completion]);
  assert.deepEqual(result.errors, []);
  assert.equal(result.threads[0].owner, "fir/wasm-proof");
});

test("handoff cannot regress an active work state", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({ id: thread }), `${thread}.md`);
  const claim = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-gen" },
  }), "FIR-ROOT-20260813-001.md");
  const progress = parseMessage(message({
    id: "FIR-ROOT-20260813-002",
    thread,
    reply: "FIR-ROOT-20260813-001",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "update",
    state: "in-progress",
  }), "FIR-ROOT-20260813-002.md");
  const handoff = parseMessage(message({
    id: "FIR-ROOT-20260813-003",
    thread,
    reply: "FIR-ROOT-20260813-002",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "handoff",
    state: "claimed",
    fields: { owner: "fir/wasm-proof" },
  }), "FIR-ROOT-20260813-003.md");
  const result = validateMessages([request, claim, progress, handoff]);
  assert(result.errors.some((error) => error.includes("handoff cannot move state")));
});

test("requires-ack false permits only requested-project direct completion", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({
    id: thread,
    fields: { "requires-ack": "false" },
  }), `${thread}.md`);
  const completion = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/root",
    to: "lean-zip/root",
    kind: "completion",
    state: "completed",
    fields: { disposition: "decided" },
  }), "FIR-ROOT-20260813-001.md");
  assert.deepEqual(validateMessages([request, completion]).errors, []);

  const update = parseMessage(message({
    id: "FIR-ROOT-20260813-002",
    thread,
    reply: thread,
    from: "fir/root",
    to: "lean-zip/root",
    kind: "update",
    state: "in-progress",
  }), "FIR-ROOT-20260813-002.md");
  const result = validateMessages([request, update]);
  assert(result.errors.some((error) => error.includes("accepts acknowledgement, completion")));
});

test("same-project replies remain addressed within the shared project", () => {
  const thread = "FIR-FIR-20260813-001";
  const request = parseMessage(message({
    id: thread,
    from: "fir/root",
    to: "fir/*",
  }), `${thread}.md`);
  const wrongDestination = parseMessage(message({
    id: "FIR-FIR-20260813-002",
    thread,
    reply: thread,
    from: "fir/wasm-gen",
    to: "other/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-gen" },
  }), "FIR-FIR-20260813-002.md");
  const result = validateMessages([request, wrongDestination]);
  assert(result.errors.some((error) => error.includes("must address project `fir`")));
});

test("rejects state regressions and terminal messages without disposition", () => {
  const thread = "ROOT-FIR-20260813-001";
  const request = parseMessage(message({ id: thread }), `${thread}.md`);
  const acknowledgement = parseMessage(message({
    id: "FIR-ROOT-20260813-001",
    thread,
    reply: thread,
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "acknowledgement",
    state: "claimed",
    fields: { owner: "fir/wasm-gen" },
  }), "FIR-ROOT-20260813-001.md");
  const progress = parseMessage(message({
    id: "FIR-ROOT-20260813-002",
    thread,
    reply: "FIR-ROOT-20260813-001",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "update",
    state: "in-progress",
  }), "FIR-ROOT-20260813-002.md");
  const regression = parseMessage(message({
    id: "FIR-ROOT-20260813-003",
    thread,
    reply: "FIR-ROOT-20260813-002",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "update",
    state: "claimed",
  }), "FIR-ROOT-20260813-003.md");
  const completion = parseMessage(message({
    id: "FIR-ROOT-20260813-004",
    thread,
    reply: "FIR-ROOT-20260813-003",
    from: "fir/wasm-gen",
    to: "lean-zip/root",
    kind: "completion",
    state: "completed",
  }), "FIR-ROOT-20260813-004.md");
  const result = validateMessages([request, acknowledgement, progress, regression, completion]);
  assert(result.errors.some((error) => error.includes("cannot move state from `in-progress` to `claimed`")));
  assert(result.errors.some((error) => error.includes("requires a durable disposition")));
});

test("rejects obsolete directional ledgers as malformed messages", async () => {
  await withMailbox(async (mailbox) => {
    await writeFile(join(mailbox, "root-to-fir.md"), "# legacy\n");
    await writeFile(join(mailbox, "README.md"), "# Local mailbox\n");
    const result = inspectMailbox(mailbox);
    assert(result.errors.some((error) => error.includes("message must start with `---`")));
    assert.deepEqual(result.ignoredFiles, ["README.md"]);
    assert.deepEqual(result.threads, []);
  });
});

test("reports malformed messages and filename mismatches", async () => {
  await withMailbox(async (mailbox) => {
    const id = "ROOT-FIR-20260813-001";
    await writeFile(join(mailbox, "WRONG-FIR-20260813-001.md"), message({ id }));
    await writeFile(join(mailbox, "BROKEN-FIR-20260813-001.md"), "not front matter\n");
    const result = inspectMailbox(mailbox);
    assert(result.errors.some((error) => error.includes(`filename must be \`${id}.md\``)));
    assert(result.errors.some((error) => error.includes("message must start with `---`")));
  });
});

test("atomically binds, resolves, lists, and unbinds exact Codex routes", async () => {
  await withMailbox(async (mailbox, root) => {
    const index = await sessionIndex(root);
    const route = bindCodexRoute(mailbox, "fir/root", testSessionId,
      { sessionIndexPath: index });
    assert.deepEqual(route, {
      address: "fir/root",
      sessionId: testSessionId,
      sessionName: "wasm-gen",
    });
    assert.deepEqual(resolveCodexRoute(mailbox, "fir/root",
      { sessionIndexPath: index }), route);
    assert.deepEqual(readCodexRoutes(mailbox).routes, [route]);
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
    assert.deepEqual((await readdir(join(mailbox, "tmp"))), []);
    assert.equal(unbindCodexRoute(mailbox, "fir/root"), true);
    assert.equal(unbindCodexRoute(mailbox, "fir/root"), false);
    assert.throws(() => resolveCodexRoute(mailbox, "fir/root",
      { sessionIndexPath: index }), /missing Codex route/);
  });
});

test("route validation rejects ambiguous names and malformed, duplicate, or stale routes", async () => {
  await withMailbox(async (mailbox, root) => {
    const secondId = "019ff651-dc7c-71f1-83b3-1e099fd09740";
    const index = await sessionIndex(root, [
      { id: testSessionId, thread_name: "wasm-gen" },
      { id: secondId, thread_name: "wasm-gen" },
    ]);
    assert.throws(() => bindCodexRoute(mailbox, "fir/root", "wasm-gen",
      { sessionIndexPath: index }), /ambiguous Codex session name/);

    await writeFile(join(mailbox, "codex-routes.json"), "not json\n");
    assert.throws(() => readCodexRoutes(mailbox), /malformed route registry/);

    await writeFile(join(mailbox, "codex-routes.json"), JSON.stringify({
      schemaVersion: "fir.mailbox.codex-routes/v1",
      routes: [
        { address: "fir/root", sessionId: testSessionId, sessionName: "wasm-gen" },
        { address: "fir/root", sessionId: secondId, sessionName: "wasm-gen" },
      ],
    }));
    assert.throws(() => readCodexRoutes(mailbox), /ambiguous route registry/);

    await writeFile(join(mailbox, "codex-routes.json"), JSON.stringify({
      schemaVersion: "fir.mailbox.codex-routes/v1",
      routes: [
        { address: "fir/root", sessionId: testSessionId, sessionName: "old-name" },
      ],
    }));
    assert.throws(() => resolveCodexRoute(mailbox, "fir/root",
      { sessionIndexPath: index }), /stale Codex route/);
  });
});

test("route publication respects its exclusive lock", async () => {
  await withMailbox(async (mailbox, root) => {
    const index = await sessionIndex(root);
    await mkdir(join(mailbox, "tmp"), { recursive: true });
    await writeFile(join(mailbox, "tmp", "routes.lock"), "held\n");
    assert.throws(() => bindCodexRoute(mailbox, "fir/root", testSessionId,
      { sessionIndexPath: index }), /another mailbox operation holds/);
    assert.equal(readFileSync(join(mailbox, "tmp", "routes.lock"), "utf8"), "held\n");
    assert.deepEqual(readCodexRoutes(mailbox).routes, []);
  });
});

test("atomically delivers a validated draft and preserves the draft", async () => {
  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const source = message({ id });
    const draft = join(root, "draft.md");
    await writeFile(draft, source);

    const delivered = deliverMessage(mailbox, draft);

    assert.equal(delivered.messageId, id);
    assert.equal(readFileSync(draft, "utf8"), source);
    assert.equal(readFileSync(join(mailbox, `${id}.md`), "utf8"), source);
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
    assert.deepEqual(await readdir(join(mailbox, "tmp")), []);
  });
});

test("delivery rejects malformed drafts without publishing them", async () => {
  await withMailbox(async (mailbox, root) => {
    const draft = join(root, "broken.md");
    await writeFile(draft, "not front matter\n");

    assert.throws(() => deliverMessage(mailbox, draft), /message must start with/);
    assert.deepEqual((await readdir(mailbox)).filter((name) => name.endsWith(".md")), []);
  });
});

test("delivery does not remove another process's lock", async () => {
  await withMailbox(async (mailbox, root) => {
    const draft = join(root, "draft.md");
    const lock = join(mailbox, "tmp", "delivery.lock");
    await writeFile(draft, message({ id: "ROOT-FIR-20260813-001" }));
    await mkdir(join(mailbox, "tmp"), { recursive: true });
    await writeFile(lock, "held\n");

    assert.throws(() => deliverMessage(mailbox, draft), /another mailbox delivery is active/);
    assert.equal(readFileSync(lock, "utf8"), "held\n");
  });
});

test("Codex notification contains only an authoritative mailbox pointer", () => {
  const delivered = {
    messageId: "ROOT-FIR-20260813-001",
    from: "lean-zip/root",
    to: "fir/wasm-gen",
    subject: "review a measured candidate",
  };
  let invocation;
  const success = notifyCodexSession("fir-wasm-gen", delivered, {
    run(command, args, options) {
      invocation = { command, args, options };
      return { status: 0, stdout: "queued\n", stderr: "" };
    },
  });

  assert.equal(success.ok, true);
  assert.equal(invocation.command, "codex");
  assert.deepEqual(invocation.args.slice(0, 3), ["queue", "--thread", "fir-wasm-gen"]);
  assert.equal(invocation.options.timeout, 5_000);
  assert.match(invocation.args[4], /mailbox message ROOT-FIR-20260813-001/);
  assert.match(invocation.args[4], /mailbox event is authoritative/);
  assert.doesNotMatch(invocation.args[4], /\.fir-mailbox|\/home\//);

  const failure = notifyCodexSession("fir-wasm-gen", delivered, {
    run: () => ({ status: 1, stdout: "", stderr: "session unavailable\n" }),
  });
  assert.deepEqual(
    { ok: failure.ok, detail: failure.detail },
    { ok: false, detail: "session unavailable" },
  );
});

test("CLI explicit notify resolves its recipient and queues", async () => {
  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const draft = join(root, "draft.md");
    const index = await sessionIndex(root);
    const codex = await fakeCodex(root);
    const log = join(root, "codex.log");
    await writeFile(draft, message({ id }));
    bindCodexRoute(mailbox, "fir/*", testSessionId,
      { sessionIndexPath: index });

    const result = spawnSync(script, ["deliver", draft, "--mailbox", mailbox, "--notify"], {
      encoding: "utf8",
      env: cliEnvironment({ index, codex, log }),
    });

    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, new RegExp(`delivered ${id}`));
    assert.match(result.stdout, /notified Codex session wasm-gen/);
    assert.match(readFileSync(log, "utf8"),
      new RegExp(`queue --thread ${testSessionId} --message`));
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
  });
});

test("CLI warns after delivery for a missing route and direct session overrides routing", async () => {
  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const draft = join(root, "draft.md");
    const index = await sessionIndex(root);
    const codex = await fakeCodex(root);
    const log = join(root, "codex.log");
    await writeFile(draft, message({ id }));
    const environment = cliEnvironment({ index, codex, log });

    const missing = spawnSync(script, ["deliver", draft, "--mailbox", mailbox, "--notify"], {
      encoding: "utf8",
      env: environment,
    });
    assert.equal(missing.status, 0, missing.stderr);
    assert.match(missing.stderr, /durably delivered.*missing Codex route/);
    assert.equal((await readdir(mailbox)).includes(`${id}.md`), true);
  });

  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const draft = join(root, "draft.md");
    const index = await sessionIndex(root);
    const codex = await fakeCodex(root);
    const log = join(root, "codex.log");
    await writeFile(draft, message({ id }));
    await writeFile(join(mailbox, "codex-routes.json"), JSON.stringify({
      schemaVersion: "fir.mailbox.codex-routes/v1",
      routes: [{
        address: "fir/*",
        sessionId: testSessionId,
        sessionName: "former-name",
      }],
    }));
    const stale = spawnSync(script, ["deliver", draft, "--mailbox", mailbox, "--notify"], {
      encoding: "utf8",
      env: cliEnvironment({ index, codex, log }),
    });
    assert.equal(stale.status, 0, stale.stderr);
    assert.match(stale.stderr, /durably delivered.*stale Codex route/);
    assert.equal((await readdir(mailbox)).includes(`${id}.md`), true);
  });

  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const draft = join(root, "draft.md");
    const index = await sessionIndex(root);
    const codex = await fakeCodex(root);
    const log = join(root, "codex.log");
    await writeFile(draft, message({ id }));
    const environment = cliEnvironment({ index, codex, log });

    bindCodexRoute(mailbox, "fir/*", testSessionId,
      { sessionIndexPath: index });
    await writeFile(join(mailbox, "codex-routes.json"), "malformed route\n");
    const override = spawnSync(script, [
      "deliver", draft, "--mailbox", mailbox,
      "--notify-session", testSessionId,
    ], { encoding: "utf8", env: environment });
    assert.equal(override.status, 0, override.stderr);
    assert.match(override.stdout, new RegExp(`notified Codex session ${testSessionId}`));
    assert.match(readFileSync(log, "utf8"), new RegExp(`--thread ${testSessionId}`));
    assert.equal((await readdir(mailbox)).includes(`${id}.md`), true);
  });
});

test("CLI preserves successful delivery when queue notification fails", async () => {
  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const draft = join(root, "draft.md");
    const index = await sessionIndex(root);
    const codex = await fakeCodex(root);
    const log = join(root, "codex.log");
    await writeFile(draft, message({ id }));
    bindCodexRoute(mailbox, "fir/*", testSessionId,
      { sessionIndexPath: index });

    const failed = spawnSync(script, ["deliver", draft, "--mailbox", mailbox, "--notify"], {
      encoding: "utf8",
      env: cliEnvironment({ index, codex, log, fail: true }),
    });
    assert.equal(failed.status, 0, failed.stderr);
    assert.match(failed.stderr, /durably delivered.*notification failed/);
    assert.equal(readFileSync(join(mailbox, `${id}.md`), "utf8"), message({ id }));
    assert.equal(readFileSync(log, "utf8").trim().split("\n").length, 1);
  });
});

test("CLI silent default and no-notify compatibility skip routes and queue invocation", async () => {
  for (const flags of [[], ["--no-notify"]]) {
    await withMailbox(async (mailbox, root) => {
      const id = "ROOT-FIR-20260813-001";
      const draft = join(root, "draft.md");
      const index = await sessionIndex(root);
      const codex = await fakeCodex(root);
      const log = join(root, "codex.log");
      await writeFile(draft, message({ id }));
      await writeFile(join(mailbox, "codex-routes.json"), "malformed route\n");
      const result = spawnSync(script, [
        "deliver", draft, "--mailbox", mailbox, ...flags,
      ], {
        encoding: "utf8",
        env: cliEnvironment({ index, codex, log }),
      });
      assert.equal(result.status, 0, result.stderr);
      assert.equal(result.stderr, "");
      assert.equal(result.stdout, `delivered ${id} -> ${join(mailbox, `${id}.md`)}\n`);
      assert.equal((await readdir(mailbox)).includes(`${id}.md`), true);
      assert.equal(readFileSync(join(mailbox, `${id}.md`), "utf8"), message({ id }));
      assert.throws(() => readFileSync(log, "utf8"), /ENOENT/);
    });
  }
});

test("CLI silent delivery does not queue even with a valid route", async () => {
  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const draft = join(root, "draft.md");
    const index = await sessionIndex(root);
    const codex = await fakeCodex(root);
    const log = join(root, "codex.log");
    bindCodexRoute(mailbox, "fir/*", testSessionId, { sessionIndexPath: index });
    await writeFile(draft, message({ id }));
    const result = spawnSync(script, ["deliver", draft, "--mailbox", mailbox], {
      encoding: "utf8", env: cliEnvironment({ index, codex, log }),
    });
    assert.equal(result.status, 0, result.stderr);
    assert.equal(result.stderr, "");
    assert.equal(result.stdout.trim().split("\n").length, 1);
    assert.throws(() => readFileSync(log, "utf8"), /ENOENT/);
  });
});

test("CLI completion and requester closure are silent receipts", async () => {
  await withMailbox(async (mailbox, root) => {
    const thread = "ROOT-FIR-20260813-001";
    await put(mailbox, thread, message({ id: thread,
      fields: { "requires-ack": "false" } }));
    const index = await sessionIndex(root);
    const codex = await fakeCodex(root);
    const log = join(root, "codex.log");
    const completion = "FIR-ROOT-20260813-001";
    const closure = "ROOT-FIR-20260813-002";
    for (const source of [
      message({ id: completion, thread, reply: thread, from: "fir/wasm-gen",
        to: "lean-zip/root", kind: "completion", state: "completed",
        fields: { disposition: "implemented" } }),
      message({ id: closure, thread, reply: completion, kind: "closure",
        state: "closed", fields: { disposition: "landed" } }),
    ]) {
      const draft = join(root, "draft.md");
      await writeFile(draft, source);
      const result = spawnSync(script, ["deliver", draft, "--mailbox", mailbox], {
        encoding: "utf8", env: cliEnvironment({ index, codex, log }),
      });
      assert.equal(result.status, 0, result.stderr);
      assert.equal(result.stderr, "");
      assert.equal(result.stdout.trim().split("\n").length, 1);
    }
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
    assert.equal(inspectMailbox(mailbox).threads[0].state, "closed");
    assert.throws(() => readFileSync(log, "utf8"), /ENOENT/);
  });
});

test("CLI rejects conflicting and misplaced notification flags before delivery", async () => {
  const notifyFlags = [["--notify"], ["--notify-session", testSessionId],
    ["--no-notify"]];
  await withMailbox(async (mailbox, root) => {
    const id = "ROOT-FIR-20260813-001";
    const draft = join(root, "draft.md");
    await writeFile(draft, message({ id }));
    for (let left = 0; left < notifyFlags.length; left += 1) {
      for (let right = 0; right < notifyFlags.length; right += 1) {
        if (left === right) continue;
        const result = spawnSync(script, ["deliver", draft, "--mailbox", mailbox,
          ...notifyFlags[left], ...notifyFlags[right]], { encoding: "utf8" });
        assert.equal(result.status, 2);
        assert.match(result.stderr, /cannot be combined/);
        assert.equal(result.stdout, "");
        assert.deepEqual(await readdir(mailbox), []);
      }
      const misplaced = spawnSync(script, ["list", "--mailbox", mailbox,
        ...notifyFlags[left]], { encoding: "utf8" });
      assert.equal(misplaced.status, 2);
      assert.match(misplaced.stderr, /deliver options/);
    }
    for (const following of [[], ["--notify"]]) {
      const result = spawnSync(script, ["deliver", draft, "--mailbox", mailbox,
        "--notify-session", ...following], { encoding: "utf8" });
      assert.equal(result.status, 2);
      assert.match(result.stderr, /requires a session/);
      assert.deepEqual(await readdir(mailbox), []);
    }
  });
});

test("CLI exposes bind, list, and unbind routing operations", async () => {
  await withMailbox(async (mailbox, root) => {
    const index = await sessionIndex(root);
    const environment = { ...process.env, FIR_CODEX_SESSION_INDEX: index };
    const bound = spawnSync(script, [
      "route", "bind", "fir/root", testSessionId, "--mailbox", mailbox,
    ], { encoding: "utf8", env: environment });
    assert.equal(bound.status, 0, bound.stderr);
    assert.match(bound.stdout, /bound fir\/root -> wasm-gen/);

    const listed = spawnSync(script,
      ["route", "list", "--json", "--mailbox", mailbox],
      { encoding: "utf8", env: environment });
    assert.equal(listed.status, 0, listed.stderr);
    assert.deepEqual(JSON.parse(listed.stdout).routes, [{
      address: "fir/root",
      sessionId: testSessionId,
      sessionName: "wasm-gen",
    }]);

    const unbound = spawnSync(script,
      ["route", "unbind", "fir/root", "--mailbox", mailbox],
      { encoding: "utf8", env: environment });
    assert.equal(unbound.status, 0, unbound.stderr);
    assert.match(unbound.stdout, /unbound fir\/root/);
    assert.deepEqual(readCodexRoutes(mailbox).routes, []);
  });
});

test("CLI lists actionable threads compactly and exposes explicit detail filters", async () => {
  await withMailbox(async (mailbox) => {
    const open = "ROOT-FIR-20260813-001";
    const closed = "ROOT-FIR-20260813-002";
    await put(mailbox, open, message({
      id: open,
      subject: "active request",
      fields: {
        "parent-thread": "ROOT-FIR-20260812-001",
        "depends-on": "ROOT-FIR-20260812-002, ROOT-FIR-20260812-003",
      },
    }));
    await put(mailbox, "FIR-ROOT-20260813-001", message({
      id: "FIR-ROOT-20260813-001",
      thread: open,
      reply: open,
      from: "fir/wasm-gen",
      to: "lean-zip/root",
      kind: "acknowledgement",
      state: "claimed",
      fields: {
        owner: "fir/wasm-gen",
        branch: "fix/active-request",
        base: "abc1234",
        publication: "local-only",
      },
    }));
    await put(mailbox, "FIR-ROOT-20260813-002", message({
      id: "FIR-ROOT-20260813-002",
      thread: open,
      reply: "FIR-ROOT-20260813-001",
      time: "2026-08-13T14:45:00+02:00",
      from: "fir/wasm-gen",
      to: "lean-zip/root",
      kind: "update",
      state: "in-progress",
      fields: {
        worktree: ".worktrees/wasm-generation",
        branch: "fix/active-request",
        base: "abc1234",
        head: "abcdef0123456789abcdef0123456789abcdef01",
        "worktree-state": "clean",
        publication: "local-only",
      },
    }));
    await writeFile(join(mailbox, "README.md"), "# Local mailbox\n");
    await put(mailbox, closed, message({
      id: closed,
      time: "2026-08-13T15:00:00+02:00",
      subject: "closed request",
      fields: { "requires-ack": "false" },
    }));
    await put(mailbox, "ROOT-FIR-20260813-003", message({
      id: "ROOT-FIR-20260813-003",
      thread: closed,
      reply: closed,
      time: "2026-08-13T15:05:00+02:00",
      from: "lean-zip/root",
      to: "fir/*",
      kind: "cancellation",
      state: "cancelled",
      fields: { disposition: "discarded" },
    }));
    const completed = "ROOT-FIR-20260813-004";
    await put(mailbox, completed, message({
      id: completed,
      time: "2026-08-13T15:10:00+02:00",
      to: "fir/wasm-gen",
      subject: "completed request awaiting closure",
      fields: { "requires-ack": "false" },
    }));
    await put(mailbox, "FIR-ROOT-20260813-004", message({
      id: "FIR-ROOT-20260813-004",
      thread: completed,
      reply: completed,
      time: "2026-08-13T15:15:00+02:00",
      from: "fir/wasm-gen",
      to: "lean-zip/root",
      kind: "completion",
      state: "completed",
      subject: "completed request awaiting closure",
      fields: { disposition: "implemented" },
    }));

    const listed = spawnSync(script, ["list", "--mailbox", mailbox], {
      encoding: "utf8",
    });
    assert.equal(listed.status, 0, listed.stderr);
    assert.match(listed.stdout, /active request/);
    assert.match(listed.stdout, /^in-progress .*active request$/m);
    assert.doesNotMatch(listed.stdout, /lane:/);
    assert.doesNotMatch(listed.stdout, /completed request awaiting closure/);
    assert.doesNotMatch(listed.stdout, /closed request/);

    const verbose = spawnSync(script, ["list", "--mailbox", mailbox, "--verbose"], {
      encoding: "utf8",
    });
    assert.equal(verbose.status, 0, verbose.stderr);
    assert.match(verbose.stdout, /active request/);
    assert.match(verbose.stdout,
      /lane: .*branch=fix\/active-request .*base=abc1234 .*publication=local-only/);
    assert.match(verbose.stdout,
      /integration checkpoint: message=FIR-ROOT-20260813-002 head=abcdef0123456789abcdef0123456789abcdef01/);
    assert.match(verbose.stdout, /parent: ROOT-FIR-20260812-001/);
    assert.match(verbose.stdout, /depends on: ROOT-FIR-20260812-002, ROOT-FIR-20260812-003/);

    const completedOnly = spawnSync(script,
      [
        "list", "--mailbox", mailbox, "--state", "completed",
        "--for", "fir/wasm-gen", "--json",
      ],
      { encoding: "utf8" });
    assert.equal(completedOnly.status, 0, completedOnly.stderr);
    const completedPayload = JSON.parse(completedOnly.stdout);
    assert.deepEqual(completedPayload.filter, {
      states: ["completed"],
      address: "fir/wasm-gen",
    });
    assert.deepEqual(completedPayload.threads.map((thread) => thread.state), ["completed"]);

    const all = spawnSync(script, ["list", "--mailbox", mailbox, "--all", "--json"], {
      encoding: "utf8",
    });
    assert.equal(all.status, 0, all.stderr);
    const payload = JSON.parse(all.stdout);
    assert.deepEqual(payload.ignoredFiles, ["README.md"]);
    assert.deepEqual(payload.threads.map((thread) => thread.state),
      ["in-progress", "cancelled", "completed"]);
    assert.equal(payload.threads[0].integrationCheckpoint.messageId,
      "FIR-ROOT-20260813-002");
    assert.deepEqual(payload.threads[0].dependsOn, ["ROOT-FIR-20260812-002", "ROOT-FIR-20260812-003"]);
  });
});

test("CLI bounds recent filtered activity by parsed time and deterministic ID ties", async () => {
  await withMailbox(async (mailbox) => {
    const id = (index) => `ROOT-FIR-20260813-${String(index).padStart(3, "0")}`;
    for (let index = 1; index <= 22; index += 1) {
      const time = index === 1 ? "2026-08-13T23:00:00+14:00"
        : index === 22 ? "2026-08-13T22:00:00-12:00"
        : index === 2 ? "2026-08-13T20:00:00+08:00"
        : index === 3 ? "2026-08-13T12:00:00Z"
        : `2026-08-13T12:${String(index).padStart(2, "0")}:00Z`;
      await put(mailbox, id(index), message({ id: id(index), time, to: "fir/tooling" }));
    }
    const claim = "FIR-ROOT-20260813-023";
    const update = "FIR-ROOT-20260813-024";
    await put(mailbox, claim, message({ id: claim, thread: id(4), reply: id(4),
      time: "2026-08-13T12:05:00Z", from: "fir/tooling", to: "lean-zip/root",
      kind: "acknowledgement", state: "claimed", fields: { owner: "fir/tooling" } }));
    await put(mailbox, update, message({ id: update, thread: id(4), reply: claim,
      time: "2026-08-13T23:00:00-12:00", from: "fir/tooling", to: "lean-zip/root",
      kind: "update", state: "in-progress" }));
    for (let index = 23; index <= 25; index += 1) {
      await put(mailbox, id(index), message({ id: id(index),
        time: "2026-08-13T23:59:00-12:00", to: "fir/wasm-gen" }));
    }
    await put(mailbox, id(26), message({ id: id(26), to: "fir/tooling" }));
    await put(mailbox, id(27), message({ id: id(27), thread: id(26), reply: id(26),
      time: "2026-08-13T23:59:00-12:00", to: "fir/tooling",
      kind: "cancellation", state: "cancelled", fields: { disposition: "discarded" } }));
    await writeFile(join(mailbox, "README.md"), "# Ignored local metadata\n");
    const run = (...args) => {
      const result = spawnSync(script, ["list", "--mailbox", mailbox,
        "--for", "fir/tooling", ...args], { encoding: "utf8" });
      assert.equal(result.status, 0, result.stderr);
      return result;
    };
    const compact = run();
    assert.equal(compact.stderr, "");
    assert.match(compact.stdout, /showing 20 of 22.*2 omitted/);
    const rows = compact.stdout.trim().split("\n").slice(1);
    assert.equal(rows.length, 20);
    assert.deepEqual(rows.map((row) => row.split(/\s+/)[1]), [
      id(4), id(22), ...Array.from({ length: 17 }, (_, index) => id(21 - index)), id(2),
    ]);
    assert.doesNotMatch(compact.stdout, /lane:/);
    const open = run("--state", "open");
    assert.match(open.stdout, /showing 20 of 21.*1 omitted/);
    assert.doesNotMatch(open.stdout, new RegExp(id(4)));
    const verbose = run("--verbose");
    assert.equal(verbose.stdout.trim().split("\n").filter((row) => /^\S+\s+ROOT-FIR-/.test(row)).length, 22);
    assert.doesNotMatch(verbose.stdout, /omitted/);
    assert.match(verbose.stderr, /ignored non-message/);
    const all = run("--all");
    assert.equal(all.stdout.trim().split("\n").length, 23);
    assert.match(all.stdout, /cancelled/);
    assert.doesNotMatch(all.stdout, /omitted/);
    const json = JSON.parse(run("--json").stdout);
    assert.equal(json.threads.length, 22);
    assert.deepEqual(json.ignoredFiles, ["README.md"]);
    assert.equal(JSON.parse(run("--all", "--json").stdout).threads.length, 23);
    assert.equal(JSON.parse(run("--state", "cancelled", "--json").stdout).threads.length, 1);
    const brief = spawnSync(script, ["brief", update, "--mailbox", mailbox], { encoding: "utf8" });
    assert.equal(brief.status, 0, brief.stderr);
    assert.match(brief.stdout, new RegExp(`${update} update/in-progress`));
  });
});

test("CLI rejects a missing mailbox option value", () => {
  const result = spawnSync(script, ["list", "--mailbox", "--all"], {
    encoding: "utf8",
  });
  assert.equal(result.status, 2);
  assert.match(result.stderr, /`--mailbox` requires a path/);
});

test("brief prints bounded review fields without dumping an event", async () => {
  await withMailbox(async (mailbox) => {
    const thread = "ROOT-FIR-20260813-008";
    await put(mailbox, thread, message({
      id: thread,
      fields: { "requires-ack": "false" },
      body: "## Request\n\nProduce a compact handoff.",
    }));
    const completion = "FIR-ROOT-20260813-008";
    await put(mailbox, completion, message({
      id: completion,
      thread,
      reply: thread,
      from: "fir/wasm-gen",
      to: "lean-zip/root",
      kind: "completion",
      state: "completed",
      subject: "compact handoff ready",
      fields: {
        base: "1234567",
        head: "abcdef0123456789abcdef0123456789abcdef01",
        worktree: ".worktrees/wasm-generation",
        branch: "wasm/generation",
        "worktree-state": "clean",
        disposition: "ready-for-review",
      },
      body: [
        "## Outcome",
        "",
        "The exact checkpoint implements the requested compact result.",
        "",
        "## Validation",
        "",
        "Focused checks pass; full diagnostic is at `.deps/evidence.json`.",
        "",
        "## Remaining Work",
        "",
        "None.",
        "",
        "## Transcript",
        "",
        "UNIQUE_FULL_TRANSCRIPT_SHOULD_NOT_APPEAR ".repeat(40),
      ].join("\n"),
    }));
    const result = spawnSync(script, ["brief", completion, "--mailbox", mailbox], {
      encoding: "utf8",
    });
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, new RegExp(`${completion} completion/completed`));
    assert.match(result.stdout, /base=1234567 .*head=abcdef0123456789abcdef0123456789abcdef01/);
    assert.match(result.stdout, /outcome: The exact checkpoint implements/);
    assert.match(result.stdout, /validation: Focused checks pass/);
    assert.match(result.stdout, /next: None/);
    assert.doesNotMatch(result.stdout, /UNIQUE_FULL_TRANSCRIPT_SHOULD_NOT_APPEAR/);
    assert.ok(result.stdout.split("\n").filter(Boolean).length <= 5);
  });
});

test("CLI rejects a nonexistent explicit mailbox", async () => {
  await mkdir(scratchRoot, { recursive: true });
  const mailbox = join(scratchRoot, `missing-${process.pid}`);
  const result = spawnSync(script, ["check", "--mailbox", mailbox], {
    encoding: "utf8",
  });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /mailbox does not exist/);
});

test("default mailbox resolves to the primary checkout from a linked worktree", () => {
  const primary = primaryCheckout(process.cwd());
  assert.equal(resolveMailbox(), join(primary, ".fir-mailbox"));
});

async function cancelledThread(mailbox, number, body = "## Decision\n\nDisposable test evidence; no source work.") {
  const thread = `ROOT-FIR-20260813-${number}`;
  const tail = `ROOT-FIR-20260814-${number}`;
  await put(mailbox, thread, message({ id: thread }));
  await put(mailbox, tail, message({ id: tail, thread, reply: thread,
    time: "2026-08-14T14:30:00+02:00",
    kind: "cancellation", state: "cancelled", fields: { disposition: "discarded" }, body }));
  return { thread, tail };
}

test("archive dry run is read-only; apply preserves bytes, history, routes and global IDs", async () => {
  await withMailbox(async (mailbox, root) => {
    const { thread, tail } = await cancelledThread(mailbox, "001");
    const original = readFileSync(join(mailbox, `${tail}.md`));
    await writeFile(join(mailbox, "codex-routes.json"), "untouched metadata\n");
    const before = inspectMailbox(mailbox);
    const files = await readdir(mailbox);
    assert.deepEqual(planArchive(mailbox).threads, [thread]);
    assert.deepEqual(await readdir(mailbox), files);
    const dry = spawnSync(script, ["archive", "--mailbox", mailbox], { encoding: "utf8" });
    assert.equal(dry.status, 0, dry.stderr);
    assert.match(dry.stdout, /dry run/);
    assert.deepEqual(await readdir(mailbox), files);
    archiveMailbox(mailbox, { apply: true });
    // Legacy loaders parse every non-reserved Markdown file and fail closed.
    assert.throws(() => parseMessage(readFileSync(join(mailbox, "ARCHIVE.md"), "utf8"), "ARCHIVE.md"));
    assert.deepEqual(readFileSync(join(mailbox, "archive", `${tail}.md`)), original);
    assert.equal(readFileSync(join(mailbox, "codex-routes.json"), "utf8"), "untouched metadata\n");
    const after = inspectMailbox(mailbox);
    assert.deepEqual(after.errors, []);
    assert.deepEqual(after.threads, before.threads);
    assert.equal(after.messages.length, before.messages.length);
    assert.equal(archiveMailbox(mailbox, { apply: true }).files.length, 0);
    const brief = spawnSync(script, ["brief", tail, "--mailbox", mailbox], { encoding: "utf8" });
    assert.equal(brief.status, 0, brief.stderr);
    assert.match(brief.stdout, /history: .*archive\//);
    const draft = join(root, "duplicate.md");
    await writeFile(draft, message({ id: thread }));
    assert.throws(() => deliverMessage(mailbox, draft), /duplicate message ID/);
  });
});

test("archive protects unfinished threads and transitive header/body references", async () => {
  await withMailbox(async (mailbox) => {
    const older = await cancelledThread(mailbox, "001");
    const referenced = await cancelledThread(mailbox, "002", `## Decision\n\nSee ${older.tail}.`);
    const independent = await cancelledThread(mailbox, "003");
    const active = "ROOT-FIR-20260815-001";
    await put(mailbox, active, message({ id: active, time: "2026-08-15T14:30:00+02:00",
      fields: { "depends-on": referenced.thread } }));
    const pending = "ROOT-FIR-20260815-002";
    await put(mailbox, pending, message({ id: pending, time: "2026-08-15T14:30:00+02:00",
      fields: { "requires-ack": "false" } }));
    await put(mailbox, "FIR-ROOT-20260815-001", message({
      id: "FIR-ROOT-20260815-001", thread: pending, reply: pending,
      time: "2026-08-15T14:30:00+02:00",
      from: "fir/root", to: "lean-zip/root", kind: "completion", state: "completed",
      fields: { disposition: "no-action" },
    }));
    const plan = planArchive(mailbox);
    assert.deepEqual(plan.threads, [independent.thread]);
    assert.equal(plan.protectedTerminalThreads, 2);
    assert.equal(plan.reviewPendingThreads, 1);
    archiveMailbox(mailbox, { apply: true });
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
    assert.ok((await readdir(mailbox)).includes(`${older.tail}.md`));
    await put(mailbox, "ROOT-FIR-20260815-003", message({
      id: "ROOT-FIR-20260815-003", thread: pending, reply: "FIR-ROOT-20260815-001",
      time: "2026-08-15T14:30:00+02:00", kind: "closure", state: "closed",
      fields: { disposition: "no-action" },
    }));
    assert.deepEqual(archiveMailbox(mailbox, { apply: true }).threads, [pending]);
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
  });
});

test("archive shares delivery lock and can resume a partially moved thread", async () => {
  await withMailbox(async (mailbox) => {
    const { thread, tail } = await cancelledThread(mailbox, "001");
    await mkdir(join(mailbox, "tmp"));
    const lock = join(mailbox, "tmp", "delivery.lock");
    await writeFile(lock, "someone else's lock");
    assert.throws(() => archiveMailbox(mailbox, { apply: true }), /EEXIST/);
    assert.equal(readFileSync(lock, "utf8"), "someone else's lock");
    await rm(lock);
    await mkdir(join(mailbox, "archive"));
    await rename(join(mailbox, `${thread}.md`), join(mailbox, "archive", `${thread}.md`));
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
    const result = archiveMailbox(mailbox, { apply: true });
    assert.deepEqual(result.files, [`${tail}.md`]);
    assert.deepEqual(inspectMailbox(mailbox).errors, []);
    assert.equal(planArchive(mailbox).files.length, 0);
  });
});

test("archive fails closed on corrupt history, duplicate IDs and nonterminal archived threads", async () => {
  await withMailbox(async (mailbox) => {
    const { thread } = await cancelledThread(mailbox, "001");
    archiveMailbox(mailbox, { apply: true });
    await put(mailbox, thread, message({ id: thread }));
    assert.throws(() => archiveMailbox(mailbox, { apply: true }), /duplicate message ID/);
    await rm(join(mailbox, `${thread}.md`));
    await writeFile(join(mailbox, "archive", `${thread}.md`), "invalid event");
    assert.throws(() => planArchive(mailbox), /integrity checks/);
  });
  await withMailbox(async (mailbox) => {
    await mkdir(join(mailbox, "archive"));
    const id = "ROOT-FIR-20260813-001";
    await put(join(mailbox, "archive"), id, message({ id }));
    assert.throws(() => planArchive(mailbox), /only terminal threads/);
  });
  await withMailbox(async (mailbox, root) => {
    await symlink(root, join(mailbox, "archive"));
    assert.throws(() => planArchive(mailbox), /archive must be a directory/);
  });
});
