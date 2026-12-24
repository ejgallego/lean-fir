// A raw pre-Wasm32 persistent natural for discriminator and RC reader tests.
// No source value or manifest may construct this obsolete representation.
export function legacyTagFixture(host, payload) {
  const address = host.allocate(5, 8, { aux0: 1, aux1: 1 },
    { persistent: true, logical: false });
  host.writeU64(address + 32, payload);
  return address;
}
