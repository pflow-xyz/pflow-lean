import PflowLeanVerify.PetriNet.Basic

/-!
# Net isomorphisms

Generic, independent of any example. Two nets are isomorphic when there are
bijections of places and of transitions that preserve every arc weight. Then
firing, firing sequences and reachability are transported, and the reachable
sets are in bijection (`Iso.reachEquiv`). This is how a theorem about a
parametric family is applied to a net written down independently.
-/

namespace Pflow
namespace LNet

variable {Λ Λ' : Type}

/-- A net isomorphism: bijections of places and transitions preserving arcs. -/
structure Iso (N : LNet Λ) (M : LNet Λ') where
  eP : N.P ≃ M.P
  eT : N.T ≃ M.T
  pre_eq : ∀ t p, M.pre (eT t) (eP p) = N.pre t p
  post_eq : ∀ t p, M.post (eT t) (eP p) = N.post t p

namespace Iso

variable {N : LNet Λ} {M : LNet Λ'} (e : Iso N M)

/-- Transport a marking along the place bijection. -/
def mapM (m : N.Marking) : M.Marking := fun q => m (e.eP.symm q)

@[simp] theorem mapM_apply (m : N.Marking) (p : N.P) : e.mapM m (e.eP p) = m p := by
  simp [mapM]

/-- The inverse isomorphism. -/
def symm : Iso M N where
  eP := e.eP.symm
  eT := e.eT.symm
  pre_eq t p := by rw [← e.pre_eq]; simp
  post_eq t p := by rw [← e.post_eq]; simp

@[simp] theorem symm_mapM_mapM (m : N.Marking) : e.symm.mapM (e.mapM m) = m := by
  funext p; simp [mapM, symm]

@[simp] theorem mapM_symm_mapM (m : M.Marking) : e.mapM (e.symm.mapM m) = m := by
  funext p; simp [mapM, symm]

theorem enabled_iff {t : N.T} {m : N.Marking} :
    M.Enabled (e.eT t) (e.mapM m) ↔ N.Enabled t m := by
  constructor
  · intro h p
    simpa [e.pre_eq] using h (e.eP p)
  · intro h q
    obtain ⟨p, rfl⟩ := e.eP.surjective q
    simpa [e.pre_eq] using h p

theorem fire_mapM (t : N.T) (m : N.Marking) :
    M.fire (e.eT t) (e.mapM m) = e.mapM (N.fire t m) := by
  funext q
  obtain ⟨p, rfl⟩ := e.eP.surjective q
  simp [LNet.fire, e.pre_eq, e.post_eq]

theorem fireSeq_map {σ : List N.T} {m m' : N.Marking} (h : N.FireSeq m σ m') :
    M.FireSeq (e.mapM m) (σ.map e.eT) (e.mapM m') := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (e.enabled_iff.mpr he) (by rw [e.fire_mapM]; exact ih)

theorem reachable_map {m₀ m : N.Marking} (h : N.Reachable m₀ m) :
    M.Reachable (e.mapM m₀) (e.mapM m) :=
  let ⟨_, hσ⟩ := h; ⟨_, e.fireSeq_map hσ⟩

theorem reachable_iff {m₀ m : N.Marking} :
    M.Reachable (e.mapM m₀) (e.mapM m) ↔ N.Reachable m₀ m :=
  ⟨fun h => by simpa using e.symm.reachable_map h, e.reachable_map⟩

/-- Some transition is enabled at `m` iff some is enabled at its image. -/
theorem exists_enabled_iff {m : N.Marking} :
    (∃ u, M.Enabled u (e.mapM m)) ↔ ∃ t, N.Enabled t m := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, rfl⟩ := e.eT.surjective u
    exact ⟨t, e.enabled_iff.mp hu⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, e.enabled_iff.mpr ht⟩

/-- The reachable sets of isomorphic nets are in bijection. -/
def reachEquiv (m₀ : N.Marking) :
    {m // N.Reachable m₀ m} ≃ {m // M.Reachable (e.mapM m₀) m} where
  toFun m := ⟨e.mapM m.1, e.reachable_map m.2⟩
  invFun m := ⟨e.symm.mapM m.1, by
    have := e.symm.reachable_map m.2
    rwa [symm_mapM_mapM] at this⟩
  left_inv m := Subtype.ext (e.symm_mapM_mapM m.1)
  right_inv m := Subtype.ext (e.mapM_symm_mapM m.1)

end Iso

end LNet
end Pflow
