import PflowLeanVerify.PetriNet.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# P-invariants

Generic, independent of the RNS example.

A weight vector `y : P → ℤ` supported on a finite set of places `S` is a
**P-invariant** when `yᵀ C = 0`, i.e. for every transition `t`,
`Σ_{p ∈ S} y p * C p t = 0`. Then `y · M` is the same at every reachable marking
(`dotOn_reachable`). Over a `Fintype` place type, `S = univ` gives the textbook
statement (`dot_reachable`).

Restricting to a support `S` keeps the place type arbitrary (no `Fintype`
needed) and lets one state an invariant that mentions only a few places of a
large net: the RNS one-hot and barrier invariants are of this kind.

pflow-lean Core proves the same conservation law for list-indexed sums
(`LNet.wsum_reach`, with `IsInvariant`). `dotOn_eq_wsum` and
`isPInvariantOn_iff_isInvariant` show the two notions agree, so a certificate
checked against either applies to the other.
-/

namespace Pflow
namespace LNet

open Finset

variable {Λ : Type} (N : LNet Λ)

/-- `y · m` over the places in `S`. -/
def dotOn (S : Finset N.P) (y : N.P → ℤ) (m : N.Marking) : ℤ := ∑ p ∈ S, y p * m p

/-- `y` (supported on `S`) is a P-invariant: `yᵀ C = 0`. -/
def IsPInvariantOn (S : Finset N.P) (y : N.P → ℤ) : Prop :=
  ∀ t : N.T, ∑ p ∈ S, y p * N.delta t p = 0

variable {N}

/-- Firing an enabled transition adds `yᵀ C_t` to `y · m`. -/
theorem dotOn_fire (S : Finset N.P) (y : N.P → ℤ) {t : N.T} {m : N.Marking}
    (he : N.Enabled t m) :
    N.dotOn S y (N.fire t m) = N.dotOn S y m + ∑ p ∈ S, y p * N.delta t p := by
  simp only [dotOn, fire_cast he, mul_add, sum_add_distrib]

/-- A P-invariant is conserved along every firing sequence. -/
theorem dotOn_fireSeq {S : Finset N.P} {y : N.P → ℤ} (hy : N.IsPInvariantOn S y)
    {σ : List N.T} {m m' : N.Marking} (h : N.FireSeq m σ m') :
    N.dotOn S y m' = N.dotOn S y m := by
  induction h with
  | nil => rfl
  | cons he _ ih => rw [ih, dotOn_fire S y he, hy, add_zero]

/-- **P-invariant theorem.** If `yᵀ C = 0` then `y · M` is constant over the
markings reachable from `m₀`. -/
theorem dotOn_reachable {S : Finset N.P} {y : N.P → ℤ} (hy : N.IsPInvariantOn S y)
    {m₀ m : N.Marking} (h : N.Reachable m₀ m) : N.dotOn S y m = N.dotOn S y m₀ :=
  let ⟨_, hσ⟩ := h; dotOn_fireSeq hy hσ

/-! ## Over a finite place type -/

section Fintype

variable (N) [Fintype N.P]

/-- `y · m` over all places. -/
def dot (y : N.P → ℤ) (m : N.Marking) : ℤ := ∑ p, y p * m p

/-- `yᵀ C = 0` over all places. -/
def IsPInvariant (y : N.P → ℤ) : Prop := ∀ t : N.T, ∑ p, y p * N.delta t p = 0

variable {N}

/-- **P-invariant theorem**, textbook form. -/
theorem dot_reachable {y : N.P → ℤ} (hy : N.IsPInvariant y) {m₀ m : N.Marking}
    (h : N.Reachable m₀ m) : N.dot y m = N.dot y m₀ :=
  dotOn_reachable (S := univ) hy h

end Fintype

/-! ## Agreement with pflow-lean Core -/

/-- `dotOn` is Core's `wsum` over any duplicate-free enumeration of `S`. -/
theorem dotOn_eq_wsum [DecidableEq N.P] (S : Finset N.P) (y : N.P → ℤ) (m : N.Marking) :
    N.dotOn S y m = N.wsum S.toList y m := by
  rw [N.wsum_eq_sum (Finset.nodup_toList S), Finset.toList_toFinset]
  rfl

theorem sumOver_eq_sum [DecidableEq N.P] (S : Finset N.P) (g : N.P → ℤ) :
    sumOver S.toList g = ∑ p ∈ S, g p := by
  exact Finset.sum_map_toList S g

/-- `IsPInvariantOn` is Core's `IsInvariant` (over a complete list of transitions). -/
theorem isPInvariantOn_iff_isInvariant [DecidableEq N.P] (S : Finset N.P) (y : N.P → ℤ)
    {Ts : List N.T} (hTs : ∀ t, t ∈ Ts) :
    N.IsPInvariantOn S y ↔ IsInvariant S.toList (N.toNet Ts) y := by
  simp only [IsPInvariantOn, IsInvariant, LNet.toNet, List.mem_map]
  constructor
  · rintro h _ ⟨t, -, rfl⟩
    rw [sumOver_eq_sum]
    simpa [Trans.col, delta] using h t
  · intro h t
    have := h _ ⟨t, hTs t, rfl⟩
    rw [sumOver_eq_sum] at this
    simpa [Trans.col, delta] using this

end LNet
end Pflow
