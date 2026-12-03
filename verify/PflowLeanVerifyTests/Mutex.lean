import PflowLeanVerify
import PflowLeanTests.Certify

/-! The Core mutex test (`PflowLeanTests/Certify.lean`) restated over Mathlib. -/

open Pflow CertifyTest

example : X.reachSet.Finite := X.reachSet_finite closed

example : ∀ m ∈ X.reachSet, net.wsum Ps y1 m = net.wsum Ps y1 m0 :=
  X.wsum_eq_on_reachSet Ps y1 y1_invariant

example (m : net.Marking) :
    RReach net.MStep m0 m ↔ Relation.ReflTransGen (fun a b => ∃ l, net.MStep a l b) m0 m :=
  rreach_iff_reflTransGen _ _ _

example : net.wsum Ps y1 m0 = ∑ p ∈ Ps.toFinset, y1 p * (m0 p : Int) :=
  net.wsum_eq_sum (by decide) y1 m0
