import PflowLeanVerify.Certificate.Invariant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Minimal T-invariant certificates

Generic, independent of the RNS example.

**What is certified.** For a T-invariant `x ≥ 0` with support `S = supp x`, the
checker `minB` establishes `IsMinimalTInvariant x` (semi-positive,
support-minimal, canonical; see `Certificate/TInvariant.lean`) and the stronger
fact that every integer T-invariant `y` with `supp y ⊆ S` is an integer
multiple `k • x` (`minB_sound`).

**Witness format** (`MinCert`): a reduced-row-echelon certificate that the
kernel of `C` restricted to the columns `S` is one-dimensional, plus Bézout
coefficients for `gcd x = 1`.

* `last`: one column `L ∈ S` (the free column).
* `rows`: for every other column `s ∈ S` a pair `(s, r)`, where `r` is an integer
  combination of places such that the row vector `rᵀ C`, restricted to `S`,
  vanishes except at the pivot `s` (where it is nonzero) and at `L`.
* `bezout`: integers `u` with `Σ_t u t * x t = 1`.

Finding these needs Gaussian elimination and an extended gcd; checking them is
one matrix–vector product per row. A support-minimal invariant always has such
a witness (its support submatrix has rank `|S| - 1`), so the format is complete.

**Why it is sound.** For any T-invariant `y` with `supp y ⊆ S`,
`Σ_t (rᵀC)_t y_t = rᵀ (C y) = 0`, and only the terms `s` and `L` survive, so
`a y_s + b y_L = 0` with `a ≠ 0`; the same holds for `x`. Eliminating gives
`x_L y_s = y_L x_s` for every `s`, i.e. `x_L • y = y_L • x` (`key`). Then
`x_L ∣ y_L x_t` for all `t`, and Bézout gives `x_L ∣ y_L`, so `y = k • x`.
-/

namespace Pflow
namespace Cert

open Finset LNet

/-- A minimality witness for a T-invariant (see the module docstring). -/
structure MinCert where
  last : ℕ
  rows : List (ℕ × List ℤ)
  bezout : List ℤ
  deriving Repr

namespace MatNet

variable (M : MatNet)

/-- `(rᵀ C)_t`, on raw indices. -/
def rC (r : List ℤ) (t : ℕ) : ℤ := ((List.range M.np).map fun p => r.getD p 0 * M.cE t p).sum

/-- The minimality checker. -/
def minB (x : List ℤ) (c : MinCert) : Bool :=
  M.tinvB x &&
  (List.range M.nt).all (fun t => decide (0 ≤ x.getD t 0)) &&
  decide (c.last < M.nt) && x.getD c.last 0 != 0 &&
  c.rows.all (fun pr => pr.1 != c.last && M.rC pr.2 pr.1 != 0 &&
    (List.range M.nt).all fun t =>
      x.getD t 0 == 0 || t == pr.1 || t == c.last || M.rC pr.2 t == 0) &&
  (List.range M.nt).all (fun t => x.getD t 0 == 0 || t == c.last || c.rows.any (·.1 == t)) &&
  ((List.range M.nt).map fun t => c.bezout.getD t 0 * x.getD t 0).sum == 1

variable {M}

theorem rC_eq (r : List ℤ) (t : M.toLNet.T) :
    M.rC r t = ∑ p : M.toLNet.P, r.getD p 0 * M.toLNet.delta t p := by
  rw [rC, sum_range_eq_sum_fin]; rfl

/-- `Σ_t (rᵀC)_t y_t = rᵀ (C y) = 0` for a T-invariant `y`. -/
theorem sum_rC_mul {y : M.toLNet.T → ℤ} (hy : M.toLNet.IsTInvariant y) (r : List ℤ) :
    ∑ t : M.toLNet.T, M.rC r t * y t = 0 := by
  simp_rw [rC_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  have := hy p
  calc ∑ t, r.getD p 0 * M.toLNet.delta t p * y t
      = r.getD p 0 * ∑ t, y t * M.toLNet.delta t p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    _ = 0 := by rw [this, mul_zero]

/-- One certificate row gives `a y_s + b y_L = 0` for every T-invariant `y` with
support inside `supp x`. -/
theorem row_eq {x : List ℤ} {L : M.toLNet.T} {s : M.toLNet.T} {r : List ℤ}
    (hsL : s ≠ L)
    (hz : ∀ t : M.toLNet.T, x.getD t 0 = 0 ∨ t = s ∨ t = L ∨ M.rC r t = 0)
    {y : M.toLNet.T → ℤ} (hy : M.toLNet.IsTInvariant y)
    (hsupp : ∀ t : M.toLNet.T, x.getD t 0 = 0 → y t = 0) :
    M.rC r s * y s + M.rC r L * y L = 0 := by
  rw [← sum_rC_mul hy r, Finset.sum_eq_add_of_mem s L (mem_univ _) (mem_univ _) hsL]
  intro t _ ht
  rcases hz t with h | h | h | h
  · rw [hsupp t h, mul_zero]
  · exact absurd h ht.1
  · exact absurd h ht.2
  · rw [h, zero_mul]

theorem minB_spec {x : List ℤ} {c : MinCert} (h : M.minB x c = true) :
    M.tinvB x = true ∧ (∀ t : M.toLNet.T, 0 ≤ x.getD t 0) ∧ c.last < M.nt ∧
      x.getD c.last 0 ≠ 0 ∧
      (∀ pr ∈ c.rows, pr.1 ≠ c.last ∧ M.rC pr.2 pr.1 ≠ 0 ∧
        ∀ t < M.nt, x.getD t 0 = 0 ∨ t = pr.1 ∨ t = c.last ∨ M.rC pr.2 t = 0) ∧
      (∀ t < M.nt, x.getD t 0 = 0 ∨ t = c.last ∨ ∃ pr ∈ c.rows, pr.1 = t) ∧
      ∑ t : M.toLNet.T, c.bezout.getD t 0 * x.getD t 0 = 1 := by
  simp only [minB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  rw [sum_range_eq_sum_fin] at h7
  refine ⟨h1, fun t => h2 t t.isLt, h3, h4, fun pr hpr => ?_, fun t ht => ?_, h7⟩
  · obtain ⟨⟨a, b⟩, d⟩ := h5 pr hpr
    exact ⟨a, b, fun t ht => by simpa only [or_assoc] using d t ht⟩
  · simpa only [or_assoc] using h6 t ht

/-- **Key identity.** `x_L • y = y_L • x` for every T-invariant `y` with support
inside `supp x`. -/
theorem minB_key {x : List ℤ} {c : MinCert} (h : M.minB x c = true)
    {y : M.toLNet.T → ℤ} (hy : M.toLNet.IsTInvariant y)
    (hsupp : ∀ t : M.toLNet.T, x.getD t 0 = 0 → y t = 0) (t : M.toLNet.T) :
    x.getD c.last 0 * y t = y ⟨c.last, (minB_spec h).2.2.1⟩ * x.getD t 0 := by
  obtain ⟨hx, -, hL, -, hrows, hcov, -⟩ := minB_spec h
  set L : M.toLNet.T := ⟨c.last, hL⟩
  rcases hcov t t.isLt with h0 | h0 | ⟨⟨s, r⟩, hpr, rfl⟩
  · rw [hsupp t h0, h0]; ring
  · have : t = L := Fin.ext h0
    subst this; ring
  · obtain ⟨hsL, ha, hz⟩ := hrows _ hpr
    have hsL' : t ≠ L := fun e => hsL (congrArg Fin.val e)
    have hz' : ∀ u : M.toLNet.T, x.getD u 0 = 0 ∨ u = t ∨ u = L ∨ M.rC r u = 0 := by
      intro u
      rcases hz u u.isLt with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (Fin.ext e))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inr e))
    have ey := row_eq hsL' hz' hy hsupp
    have ex := row_eq hsL' hz' (tinvB_sound hx) (fun u hu => hu)
    simp only [vecT] at ex
    have : M.rC r t * (x.getD c.last 0 * y t - y L * x.getD t 0) = 0 := by
      linear_combination x.getD c.last 0 * ey - y L * ex
    rcases mul_eq_zero.mp this with e | e
    · exact absurd e ha
    · exact sub_eq_zero.mp e

/-- **Minimality soundness.** A checked certificate makes `x` a minimal
T-invariant, and every integer T-invariant supported inside `supp x` an integer
multiple of `x`. -/
theorem minB_sound {x : List ℤ} {c : MinCert} (h : M.minB x c = true) :
    M.toLNet.IsMinimalTInvariant (M.vecT x) ∧
      ∀ y : M.toLNet.T → ℤ, M.toLNet.IsTInvariant y →
        Function.support y ⊆ Function.support (M.vecT x) → ∃ k : ℤ, y = k • M.vecT x := by
  obtain ⟨hx, hx0, hL, hxL, -, -, hbez⟩ := minB_spec h
  set L : M.toLNet.T := ⟨c.last, hL⟩
  -- every invariant on the support is a multiple
  have hmul : ∀ y : M.toLNet.T → ℤ, M.toLNet.IsTInvariant y →
      Function.support y ⊆ Function.support (M.vecT x) → ∃ k : ℤ, y = k • M.vecT x := by
    intro y hy hsub
    have hsupp : ∀ t : M.toLNet.T, x.getD t 0 = 0 → y t = 0 := fun t ht => by
      by_contra hne
      exact hsub (show t ∈ Function.support y from hne) (by simpa [vecT] using ht)
    have key := minB_key h hy hsupp
    -- x_L ∣ y_L
    have hdvd : x.getD c.last 0 ∣ y L := by
      have : y L = ∑ t : M.toLNet.T, c.bezout.getD t 0 * (y L * x.getD t 0) := by
        simp_rw [mul_left_comm _ (y L), ← Finset.mul_sum, hbez, mul_one]
      rw [this]
      exact Finset.dvd_sum fun t _ => Dvd.dvd.mul_left ⟨y t, (key t).symm⟩ _
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, funext fun t => ?_⟩
    have := key t
    rw [hk] at this
    have : x.getD c.last 0 * (y t - k * x.getD t 0) = 0 := by linear_combination this
    rcases mul_eq_zero.mp this with e | e
    · exact absurd e hxL
    · simpa [vecT] using sub_eq_zero.mp e
  have hne : M.vecT x ≠ 0 := fun e => hxL (by simpa [vecT, L] using congrFun e L)
  refine ⟨⟨tinvB_sound hx, hx0, hne, ?_, ?_⟩, hmul⟩
  · intro y hy _ hyne hsub
    obtain ⟨k, rfl⟩ := hmul y hy hsub
    have hk : k ≠ 0 := by rintro rfl; exact hyne (by simp)
    ext t; simp [Function.mem_support, hk]
  · intro d hd
    apply isUnit_of_dvd_one
    rw [← hbez]
    exact Finset.dvd_sum fun t _ => Dvd.dvd.mul_left (hd t) _

/-- Consequently `x` is the least semi-positive T-invariant on its support. -/
theorem minB_eq_of_le {x : List ℤ} {c : MinCert} (h : M.minB x c = true)
    {y : M.toLNet.T → ℤ} (hy : M.toLNet.IsTInvariant y) (hy0 : ∀ t, 0 ≤ y t) (hyne : y ≠ 0)
    (hle : ∀ t, y t ≤ M.vecT x t) : y = M.vecT x :=
  have hs := minB_sound h
  eq_of_le_of_multiple hs.1.nonneg hs.1.ne_zero hs.2 hy hy0 hyne hle

end MatNet
end Cert
end Pflow
