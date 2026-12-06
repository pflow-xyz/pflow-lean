import PflowLeanVerify.PetriNet.Invariant
import Mathlib.Tactic.Linarith

/-!
# T-invariants and minimal T-invariants

Generic, independent of the RNS example (and of the certificate checkers that
use it). Written against the same `Pflow.LNet` as `PetriNet/`, so it can move
there unchanged.

A vector `x : T → ℤ` is a **T-invariant** when `C x = 0`: for every place `p`,
`Σ_t x t * C p t = 0`. Through the state equation (`FireSeq.state_eq`), a firing
sequence returns to its start marking exactly when its Parikh vector (how often
each transition occurs) is a T-invariant (`FireSeq.eq_iff_isTInvariant`).

**Minimality.** The standard notion (Martínez–Silva; Murata §5): a T-invariant
`x` is *minimal* when it is

* semi-positive: `x ≥ 0` and `x ≠ 0`;
* support-minimal: no semi-positive T-invariant has a strictly smaller support;
* canonical: the only common divisors of its entries are units (gcd 1).

`IsMinimalTInvariant` is that conjunction. The certificate checker
(`Certificate/Minimal.lean`) proves, besides it, the stronger statement that
every integer T-invariant whose support lies inside `supp x` is an integer
multiple of `x` (`IsMinimalTInvariant.eq_of_le` then shows `x` is also
componentwise least among the semi-positive invariants on its support).
-/

namespace Pflow
namespace LNet

open Finset

variable {Λ : Type} (N : LNet Λ) [Fintype N.T]

/-- `x` is a T-invariant: `C x = 0`. -/
def IsTInvariant (x : N.T → ℤ) : Prop := ∀ p : N.P, ∑ t, x t * N.delta t p = 0

/-- The Parikh vector of a sequence: how often each transition occurs. -/
def parikh [DecidableEq N.T] (σ : List N.T) : N.T → ℤ := fun t => (σ.count t : ℤ)

/-- `x` is a **minimal T-invariant** (semi-positive, support-minimal, canonical). -/
structure IsMinimalTInvariant (x : N.T → ℤ) : Prop where
  inv : N.IsTInvariant x
  nonneg : ∀ t, 0 ≤ x t
  ne_zero : x ≠ 0
  supp_min : ∀ y : N.T → ℤ, N.IsTInvariant y → (∀ t, 0 ≤ y t) → y ≠ 0 →
    Function.support y ⊆ Function.support x → Function.support y = Function.support x
  canonical : ∀ d : ℤ, (∀ t, d ∣ x t) → IsUnit d

variable {N}

/-- A list sum of `f` is the Parikh-weighted sum of `f`. -/
theorem sum_map_eq_parikh [DecidableEq N.T] (σ : List N.T) (f : N.T → ℤ) :
    (σ.map f).sum = ∑ t, N.parikh σ t * f t := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => ?_) |>.trans ?_
  · rw [List.mem_toFinset] at ht
    simp [List.count_eq_zero_of_not_mem ht]
  · simp [parikh]

/-- **State equation, Parikh form:** `m' = m + C · parikh σ`. -/
theorem FireSeq.state_eq_parikh [DecidableEq N.T] {σ : List N.T} {m m' : N.Marking}
    (h : N.FireSeq m σ m') (p : N.P) :
    (m' p : ℤ) = m p + ∑ t, N.parikh σ t * N.delta t p := by
  rw [h.state_eq p, sum_map_eq_parikh]

/-- **A firing sequence returns to its start iff its Parikh vector is a
T-invariant.** -/
theorem FireSeq.eq_iff_isTInvariant [DecidableEq N.T] {σ : List N.T} {m m' : N.Marking}
    (h : N.FireSeq m σ m') : m' = m ↔ N.IsTInvariant (N.parikh σ) := by
  constructor
  · rintro rfl p
    have := h.state_eq_parikh p
    omega
  · intro hx
    funext p
    have := h.state_eq_parikh p
    rw [hx p] at this
    omega

/-- A firing sequence whose Parikh vector is a T-invariant is a cycle. -/
theorem FireSeq.eq_of_isTInvariant [DecidableEq N.T] {σ : List N.T} {m m' : N.Marking}
    (h : N.FireSeq m σ m') (hx : N.IsTInvariant (N.parikh σ)) : m' = m :=
  h.eq_iff_isTInvariant.mpr hx

/-- The Parikh vector of a cycle is a T-invariant. -/
theorem FireSeq.isTInvariant_of_cycle [DecidableEq N.T] {σ : List N.T} {m : N.Marking}
    (h : N.FireSeq m σ m) : N.IsTInvariant (N.parikh σ) :=
  h.eq_iff_isTInvariant.mp rfl

/-- If every integer T-invariant supported inside `supp x` is an integer multiple
of `x` (what the minimality certificate proves), then `x` is the least
semi-positive T-invariant on its support. -/
theorem eq_of_le_of_multiple {x : N.T → ℤ} (hx0 : ∀ t, 0 ≤ x t) (hxne : x ≠ 0)
    (hmul : ∀ y : N.T → ℤ, N.IsTInvariant y →
      Function.support y ⊆ Function.support x → ∃ k : ℤ, y = k • x)
    {y : N.T → ℤ} (hy : N.IsTInvariant y) (hy0 : ∀ t, 0 ≤ y t) (hyne : y ≠ 0)
    (hle : ∀ t, y t ≤ x t) : y = x := by
  have hsupp : Function.support y ⊆ Function.support x := by
    intro t ht
    simp only [Function.mem_support] at ht ⊢
    have := hy0 t; have := hle t; omega
  obtain ⟨k, rfl⟩ := hmul y hy hsupp
  obtain ⟨t, ht⟩ : ∃ t, x t ≠ 0 := by simpa using Function.ne_iff.mp hxne
  have hxt : 0 < x t := lt_of_le_of_ne (hx0 t) (Ne.symm ht)
  have h1 : 0 ≤ k * x t := by simpa using hy0 t
  have h2 : k * x t ≤ x t := by simpa using hle t
  have hk0 : k ≠ 0 := by rintro rfl; exact hyne (by simp)
  have hk : k = 1 := by
    have hkpos : 0 ≤ k := (mul_nonneg_iff_of_pos_right hxt).mp h1
    have : k ≤ 1 := le_of_mul_le_mul_right (by simpa using h2) hxt
    omega
  simp [hk]

end LNet
end Pflow
