# FIR scripts

Repository build and validation tasks use the root `Makefile`. Active
coordination uses direct handoffs and [live status](../coordination/STATUS.md).

## Historical mailbox

The legacy CLI remains available for reading ignored archives outside build and
CI. Use `scripts/mailbox brief <ID> --mailbox <archive-dir>` to read a message,
or `scripts/mailbox check --mailbox <archive-dir>` to verify an archive. See
the [retired protocol](../docs/MAILBOX_PROTOCOL.md) to interpret old records.
