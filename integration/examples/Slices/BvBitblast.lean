import Std.Tactic.BVDecide.Bitblast
import Std.Sat.AIG.CNF
import Std.Sat.CNF.Dimacs

namespace FirExamples.BvBitblast

open Std.Tactic.BVDecide Std.Sat

/-- Bit-blast the `w`-bit SMT query `!((x + y) + z == x + (y + z))` using Lean 4's
verified `bv_decide` engine (`BVLogicalExpr.bitblast` -> `AIG.toCNF` -> `CNF.dimacs`),
returning the full DIMACS CNF string. Unlike commutativity, associativity does not
collapse under local AIG hash-consing and exercises multi-bit ripple-carry adders,
Tseitin encoding, and DIMACS serialization. -/
def bitblastAddAssocDimacs (w : UInt32) : String :=
  let width := w.toNat
  let x : BVExpr width := .var 0
  let y : BVExpr width := .var 1
  let z : BVExpr width := .var 2
  let lhs : BVExpr width := .bin (.bin x .add y) .add z
  let rhs : BVExpr width := .bin x .add (.bin y .add z)
  let query : BVLogicalExpr := .not (.literal (.eq lhs rhs))
  let entry := BVLogicalExpr.bitblast query
  let cnf := AIG.toCNF entry
  CNF.dimacs cnf

end FirExamples.BvBitblast
