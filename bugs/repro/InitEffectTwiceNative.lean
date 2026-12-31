/-! Prints "setup ran 2 times". See bugs/FIR-BUG-impure-none-init-effect-called-again.md. -/
initialize counter : IO.Ref Nat ← IO.mkRef 0

@[init] def setup : IO Unit := counter.modify (· + 1)

def main : IO Unit := do
  setup
  IO.println s!"setup ran {← counter.get} times"
