import PflowLeanVerify.PetriNet.Basic
import Mathlib.Logic.Relation

/-!
# Independence and Mazurkiewicz trace equivalence

Generic, independent of the RNS example.

Two transitions are **independent** when their arc supports are disjoint: no
place is touched (as input or output) by both. Independent transitions commute
as functions on markings (`fire_comm`, with no enabledness hypothesis), neither
can enable or disable the other (`enabled_fire_iff`), and so swapping two
adjacent independent transitions in a firing sequence preserves both that the
sequence fires and where it ends (`fireSeq_swap_iff`). Closing under such swaps
gives Mazurkiewicz trace equivalence, and equivalent sequences fire to the same
marking (`TraceEquiv.fireSeq_iff`).
-/

namespace Pflow
namespace LNet

variable {Λ : Type} (N : LNet Λ)

/-- `t` and `u` touch disjoint sets of places: `(•t ∪ t•) ∩ (•u ∪ u•) = ∅`. -/
def Indep (t u : N.T) : Prop :=
  ∀ p, (N.pre t p = 0 ∧ N.post t p = 0) ∨ (N.pre u p = 0 ∧ N.post u p = 0)

/-- One swap of adjacent independent transitions. -/
inductive SwapStep : List N.T → List N.T → Prop
  | swap (l r : List N.T) {t u : N.T} :
      N.Indep t u → SwapStep (l ++ t :: u :: r) (l ++ u :: t :: r)

/-- Mazurkiewicz trace equivalence: the equivalence closure of `SwapStep`. -/
def TraceEquiv : List N.T → List N.T → Prop := Relation.EqvGen N.SwapStep

variable {N}

theorem Indep.symm {t u : N.T} (h : N.Indep t u) : N.Indep u t :=
  fun p => (h p).symm

/-- **Commutation.** Independent transitions commute as maps on markings. -/
theorem fire_comm {t u : N.T} (h : N.Indep t u) (m : N.Marking) :
    N.fire u (N.fire t m) = N.fire t (N.fire u m) := by
  funext p
  rcases h p with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [LNet.fire, h0, h1, Nat.sub_zero, Nat.add_zero]
  · simp only [LNet.fire, h0, h1, Nat.sub_zero, Nat.add_zero]

/-- Firing `t` neither enables nor disables an independent `u`. -/
theorem enabled_fire_iff {t u : N.T} (h : N.Indep t u) (m : N.Marking) :
    N.Enabled u (N.fire t m) ↔ N.Enabled u m := by
  refine forall_congr' fun p => ?_
  rcases h p with ⟨h0, h1⟩ | ⟨h0, _⟩
  · rw [fire_of_zero h0 h1]
  · simp [h0]

/-- **Diamond.** If `t u` fires from `m` and `t, u` are independent, so does `u t`,
to the same marking. -/
theorem fireSeq_pair_swap {t u : N.T} (h : N.Indep t u) {m m' : N.Marking} :
    N.FireSeq m [t, u] m' → N.FireSeq m [u, t] m' := by
  simp only [fireSeq_cons_iff, fireSeq_nil_iff]
  rintro ⟨ht, hu, rfl⟩
  refine ⟨(enabled_fire_iff h m).mp hu, (enabled_fire_iff h.symm m).mpr ht, ?_⟩
  rw [fire_comm h]

/-- Swapping adjacent independent transitions anywhere in a sequence. -/
theorem fireSeq_swap_iff {t u : N.T} (h : N.Indep t u) (l r : List N.T)
    {m m' : N.Marking} :
    N.FireSeq m (l ++ t :: u :: r) m' ↔ N.FireSeq m (l ++ u :: t :: r) m' := by
  have key : ∀ {t u : N.T}, N.Indep t u → ∀ {m m' : N.Marking},
      N.FireSeq m (t :: u :: r) m' → N.FireSeq m (u :: t :: r) m' := by
    intro t u h m m' hs
    obtain ⟨ht, hu, hr⟩ := by simpa only [fireSeq_cons_iff] using hs
    refine fireSeq_cons_iff.mpr ⟨(enabled_fire_iff h m).mp hu,
      fireSeq_cons_iff.mpr ⟨(enabled_fire_iff h.symm m).mpr ht, ?_⟩⟩
    rwa [← fire_comm h]
  simp only [fireSeq_append_iff]
  exact ⟨fun ⟨m₁, h₁, h₂⟩ => ⟨m₁, h₁, key h h₂⟩, fun ⟨m₁, h₁, h₂⟩ => ⟨m₁, h₁, key h.symm h₂⟩⟩

theorem SwapStep.symm {σ τ : List N.T} (h : N.SwapStep σ τ) : N.SwapStep τ σ := by
  obtain ⟨l, r, hi⟩ := h
  exact .swap l r hi.symm

theorem SwapStep.fireSeq_iff {σ τ : List N.T} (h : N.SwapStep σ τ) {m m' : N.Marking} :
    N.FireSeq m σ m' ↔ N.FireSeq m τ m' := by
  obtain ⟨l, r, hi⟩ := h
  exact fireSeq_swap_iff hi l r

theorem SwapStep.perm {σ τ : List N.T} (h : N.SwapStep σ τ) : σ.Perm τ := by
  obtain ⟨l, r, -⟩ := h
  exact List.Perm.append_left l (List.Perm.swap _ _ _)

/-- **Trace equivalence preserves firing.** Sequences equal up to swapping
independent neighbours fire from the same markings to the same markings. -/
theorem TraceEquiv.fireSeq_iff {σ τ : List N.T} (h : N.TraceEquiv σ τ)
    {m m' : N.Marking} : N.FireSeq m σ m' ↔ N.FireSeq m τ m' := by
  induction h with
  | rel _ _ hs => exact hs.fireSeq_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Trace-equivalent sequences have the same Parikh vector. -/
theorem TraceEquiv.perm {σ τ : List N.T} (h : N.TraceEquiv σ τ) : σ.Perm τ := by
  induction h with
  | rel _ _ hs => exact hs.perm
  | refl => exact List.Perm.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end LNet
end Pflow
