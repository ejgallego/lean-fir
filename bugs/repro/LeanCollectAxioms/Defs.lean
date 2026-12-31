axiom bad : 0 = 1

def Tag (_ : (0 : Nat) = 1) : Prop := True

-- `Claim` and `Evidence` differ only in their names.
structure Claim : Prop where
  field : Tag bad

structure Evidence : Prop where
  field : Tag bad

theorem claim_self (h : Claim) : Claim := h
theorem evidence_self (h : Evidence) : Evidence := h

#print axioms Claim          -- [bad]
#print axioms Evidence       -- [bad]
