import PflowLeanVerify.Bridge
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Place/transition nets: firing sequences

Generic, independent of the RNS example.

The net itself is **not redefined here**: it is pflow-lean Core's labelled
P/T net `Pflow.LNet` (`pre post : T → P → ℕ`, `LNet.Enabled`, `LNet.fire`),
and reachability is Core's `RReach N.MStep`. This file adds what Core does not
have: explicit firing sequences, their algebra (append, determinism), the
bridge `RReach N.MStep m₀ m ↔ ∃ σ, N.FireSeq m₀ σ m`, and the state equation
`m' = m + C · #σ`.
-/

namespace Pflow
namespace LNet

variable {Λ : Type} (N : LNet Λ)

/-- `N.FireSeq m σ m'`: the transitions of `σ`, fired in order from `m`, are each
enabled when fired, and the last marking is `m'`. -/
inductive FireSeq : N.Marking → List N.T → N.Marking → Prop
  | nil (m : N.Marking) : FireSeq m [] m
  | cons {t : N.T} {m m' : N.Marking} {σ : List N.T} :
      N.Enabled t m → FireSeq (N.fire t m) σ m' → FireSeq m (t :: σ) m'

/-- `m` is reachable from `m₀` by some firing sequence. -/
def Reachable (m₀ m : N.Marking) : Prop := ∃ σ, N.FireSeq m₀ σ m

/-- The incidence entry `C p t = post t p - pre t p`, as an integer. -/
def delta (t : N.T) (p : N.P) : ℤ := (N.post t p : ℤ) - N.pre t p

variable {N}

@[simp] theorem fireSeq_nil_iff {m m' : N.Marking} : N.FireSeq m [] m' ↔ m = m' := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .nil m

theorem fireSeq_cons_iff {t : N.T} {σ : List N.T} {m m' : N.Marking} :
    N.FireSeq m (t :: σ) m' ↔ N.Enabled t m ∧ N.FireSeq (N.fire t m) σ m' := by
  constructor
  · rintro (_ | ⟨he, hs⟩); exact ⟨he, hs⟩
  · rintro ⟨he, hs⟩; exact .cons he hs

theorem fireSeq_singleton_iff {t : N.T} {m m' : N.Marking} :
    N.FireSeq m [t] m' ↔ N.Enabled t m ∧ m' = N.fire t m := by
  rw [fireSeq_cons_iff, fireSeq_nil_iff, eq_comm]

/-- Firing sequences compose: `σ ++ τ` fires iff `σ` fires and then `τ`. -/
theorem fireSeq_append_iff {σ τ : List N.T} {m m'' : N.Marking} :
    N.FireSeq m (σ ++ τ) m'' ↔ ∃ m', N.FireSeq m σ m' ∧ N.FireSeq m' τ m'' := by
  induction σ generalizing m with
  | nil => simp
  | cons t σ ih =>
    simp only [List.cons_append, fireSeq_cons_iff, ih]
    constructor
    · rintro ⟨he, m', h1, h2⟩; exact ⟨m', ⟨he, h1⟩, h2⟩
    · rintro ⟨m', ⟨he, h1⟩, h2⟩; exact ⟨he, m', h1, h2⟩

theorem FireSeq.append {σ τ : List N.T} {m m' m'' : N.Marking}
    (h₁ : N.FireSeq m σ m') (h₂ : N.FireSeq m' τ m'') : N.FireSeq m (σ ++ τ) m'' :=
  fireSeq_append_iff.mpr ⟨m', h₁, h₂⟩

/-- The marking a firing sequence reaches is determined by the start and the sequence. -/
theorem FireSeq.determ {σ : List N.T} {m m₁ m₂ : N.Marking}
    (h₁ : N.FireSeq m σ m₁) (h₂ : N.FireSeq m σ m₂) : m₁ = m₂ := by
  induction h₁ with
  | nil => exact fireSeq_nil_iff.mp h₂
  | cons _ _ ih => exact ih (fireSeq_cons_iff.mp h₂).2

theorem Reachable.refl (m : N.Marking) : N.Reachable m m := ⟨[], .nil m⟩

theorem Reachable.trans {m₁ m₂ m₃ : N.Marking} (h₁ : N.Reachable m₁ m₂)
    (h₂ : N.Reachable m₂ m₃) : N.Reachable m₁ m₃ :=
  let ⟨σ, hσ⟩ := h₁; let ⟨τ, hτ⟩ := h₂; ⟨σ ++ τ, hσ.append hτ⟩

/-- A sequence ending in `t` fires iff its prefix fires and `t` is then enabled. -/
theorem fireSeq_concat_iff {σ : List N.T} {t : N.T} {m m'' : N.Marking} :
    N.FireSeq m (σ ++ [t]) m'' ↔ ∃ m', N.FireSeq m σ m' ∧ N.Enabled t m' ∧ m'' = N.fire t m' := by
  simp [fireSeq_append_iff, fireSeq_singleton_iff]

/-- **Bridge to Core.** Reachability by firing sequences is Core's `RReach` of the
unguarded step relation `N.MStep`. -/
theorem rreach_iff_reachable {m₀ m : N.Marking} :
    RReach N.MStep m₀ m ↔ N.Reachable m₀ m := by
  constructor
  · intro h
    induction h with
    | refl => exact Reachable.refl _
    | step _ hs ih =>
      obtain ⟨t, he, -, -, rfl⟩ := hs
      obtain ⟨σ, hσ⟩ := ih
      exact ⟨σ ++ [t], fireSeq_concat_iff.mpr ⟨_, hσ, he, rfl⟩⟩
  · rintro ⟨σ, hσ⟩
    induction σ using List.reverseRecOn generalizing m with
    | nil => rw [← fireSeq_nil_iff.mp hσ]; exact .refl
    | append_singleton σ t ih =>
      obtain ⟨m', h', he, rfl⟩ := fireSeq_concat_iff.mp hσ
      exact .step (ih h') ⟨t, he, rfl, rfl, rfl⟩

/-- Firing an enabled transition adds its incidence column (in `ℤ`). -/
theorem fire_cast {t : N.T} {m : N.Marking} (he : N.Enabled t m) (p : N.P) :
    ((N.fire t m p : ℕ) : ℤ) = m p + N.delta t p := by
  have := he p
  simp only [LNet.fire, delta]
  omega

/-- A transition with no arc on `p` leaves `p` unchanged. -/
theorem fire_of_zero {t : N.T} {p : N.P} (h0 : N.pre t p = 0) (h1 : N.post t p = 0)
    (m : N.Marking) : N.fire t m p = m p := by
  simp [LNet.fire, h0, h1]

/-- **State equation.** After a firing sequence `σ`, every place holds its initial
count plus the sum of the incidence entries of the transitions fired:
`m' = m + C · #σ`. -/
theorem FireSeq.state_eq {σ : List N.T} {m m' : N.Marking} (h : N.FireSeq m σ m')
    (p : N.P) : (m' p : ℤ) = m p + (σ.map fun t => N.delta t p).sum := by
  induction h with
  | nil => simp
  | cons he _ ih => rw [ih, fire_cast he]; simp [add_assoc]

/-- **Parikh determinism.** Two firing sequences from the same marking that are
permutations of each other (the same Parikh vector) reach the same marking. -/
theorem FireSeq.eq_of_perm {σ τ : List N.T} {m m₁ m₂ : N.Marking}
    (h₁ : N.FireSeq m σ m₁) (h₂ : N.FireSeq m τ m₂) (hp : σ.Perm τ) : m₁ = m₂ := by
  funext p
  have e₁ := h₁.state_eq p
  have e₂ := h₂.state_eq p
  rw [(hp.map _).sum_eq] at e₁
  omega

end LNet
end Pflow
