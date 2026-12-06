import PflowLeanVerify.PetriNet.Iso
import PflowLeanVerify.Certificate.TInvariant
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Transport of certified facts along net isomorphisms

Generic, independent of the RNS example.

A certificate is checked against a concrete encoding of a net (places and
transitions numbered `0 … n-1`); the theorems one wants are about a net written
with its own place and transition types (such as `RNS.net`). `LNet.Iso`
(`PetriNet/Iso.lean`) is a renaming of places and transitions that preserves
every arc weight, and already transports firing and reachability. This file
adds the transport of the reachable set's cardinality, P-invariants,
T-invariants, Parikh vectors and minimal T-invariants.
-/

namespace Pflow
namespace LNet

open Finset

namespace Iso

variable {Λ Λ' : Type} {N : LNet Λ} {N' : LNet Λ'} (e : N.Iso N')

theorem mapM_injective : Function.Injective e.mapM := fun m₁ m₂ h => by
  simpa using congrArg e.symm.mapM h

theorem delta_eq (t : N.T) (p : N.P) : N'.delta (e.eT t) (e.eP p) = N.delta t p := by
  simp [delta, e.pre_eq, e.post_eq]

theorem card_reach (m₀ : N.Marking) :
    Nat.card {m' // N'.Reachable (e.mapM m₀) m'} = Nat.card {m // N.Reachable m₀ m} :=
  (Nat.card_congr (e.reachEquiv m₀)).symm

/-! ### Invariants -/

theorem isPInvariant_iff [Fintype N.P] [Fintype N'.P] (y : N.P → ℤ) :
    N'.IsPInvariant (y ∘ e.eP.symm) ↔ N.IsPInvariant y := by
  have key : ∀ t, ∑ p', (y ∘ e.eP.symm) p' * N'.delta (e.eT t) p' =
      ∑ p, y p * N.delta t p := fun t => by
    rw [← e.eP.sum_comp]; simp [e.delta_eq]
  constructor
  · intro h t; rw [← key]; exact h _
  · intro h t'; obtain ⟨t, rfl⟩ := e.eT.surjective t'; rw [key]; exact h t

theorem dot_mapM [Fintype N.P] [Fintype N'.P] (y : N.P → ℤ) (m : N.Marking) :
    N'.dot (y ∘ e.eP.symm) (e.mapM m) = N.dot y m := by
  simp only [dot, ← e.eP.sum_comp]; simp

/-- Parikh vectors move along the transition renaming. -/
theorem parikh_map [DecidableEq N.T] [DecidableEq N'.T] (σ : List N.T) :
    N'.parikh (σ.map e.eT) = N.parikh σ ∘ e.eT.symm := by
  funext t'
  obtain ⟨t, rfl⟩ := e.eT.surjective t'
  simp [parikh, List.count_map_of_injective _ _ e.eT.injective]

variable [Fintype N.T] [Fintype N'.T]

theorem isTInvariant_iff (x : N.T → ℤ) :
    N'.IsTInvariant (x ∘ e.eT.symm) ↔ N.IsTInvariant x := by
  have key : ∀ p, ∑ t', (x ∘ e.eT.symm) t' * N'.delta t' (e.eP p) =
      ∑ t, x t * N.delta t p := fun p => by
    rw [← e.eT.sum_comp]; simp [e.delta_eq]
  constructor
  · intro h p; rw [← key]; exact h _
  · intro h p'; obtain ⟨p, rfl⟩ := e.eP.surjective p'; rw [key]; exact h p

theorem isTInvariant_iff' (x : N'.T → ℤ) :
    N'.IsTInvariant x ↔ N.IsTInvariant (x ∘ e.eT) := by
  rw [← e.isTInvariant_iff]
  have : (x ∘ e.eT) ∘ e.eT.symm = x := by funext t'; simp
  rw [this]

/-- Minimal T-invariants move along an isomorphism. -/
theorem isMinimalTInvariant {x : N.T → ℤ} (h : N.IsMinimalTInvariant x) :
    N'.IsMinimalTInvariant (x ∘ e.eT.symm) where
  inv := (e.isTInvariant_iff x).mpr h.inv
  nonneg t' := h.nonneg _
  ne_zero hc := h.ne_zero (funext fun t => by simpa using congrFun hc (e.eT t))
  supp_min y hy hy0 hyne hsub := by
    have hy' : N.IsTInvariant (y ∘ e.eT) := (e.isTInvariant_iff' y).mp hy
    have hsub' : Function.support (y ∘ e.eT) ⊆ Function.support x := by
      intro t ht
      have := hsub (show e.eT t ∈ Function.support y from ht)
      simpa [Function.mem_support] using this
    have heq := h.supp_min (y ∘ e.eT) hy' (fun t => hy0 _)
      (fun hc => hyne (funext fun t' => by simpa using congrFun hc (e.eT.symm t'))) hsub'
    ext t'
    have := Set.ext_iff.mp heq (e.eT.symm t')
    simpa [Function.mem_support] using this
  canonical d hd := h.canonical d fun t => by simpa using hd (e.eT t)

/-- The "every invariant on the support is a multiple" property moves too. -/
theorem multiple {x : N.T → ℤ}
    (h : ∀ y : N.T → ℤ, N.IsTInvariant y →
      Function.support y ⊆ Function.support x → ∃ k : ℤ, y = k • x) :
    ∀ y : N'.T → ℤ, N'.IsTInvariant y →
      Function.support y ⊆ Function.support (x ∘ e.eT.symm) →
      ∃ k : ℤ, y = k • (x ∘ e.eT.symm) := by
  intro y hy hsub
  have hsub' : Function.support (y ∘ e.eT) ⊆ Function.support x := by
    intro t ht
    have := hsub (show e.eT t ∈ Function.support y from ht)
    simpa [Function.mem_support] using this
  obtain ⟨k, hk⟩ := h (y ∘ e.eT) ((e.isTInvariant_iff' y).mp hy) hsub'
  refine ⟨k, funext fun t' => ?_⟩
  simpa using congrFun hk (e.eT.symm t')

end Iso
end LNet
end Pflow
