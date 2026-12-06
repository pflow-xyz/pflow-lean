import PflowLeanVerify.Certificate.MatNet

/-!
# P- and T-invariant certificates, and firing-run witnesses

Generic, independent of the RNS example.

* **P-invariant certificate**: an integer vector `y` over places. `pinvB` checks
  `yᵀ C = 0`; `pinvB_sound` turns `pinvB M y = true` into
  `M.toLNet.IsPInvariant (M.vecP y)`, and `pinvB_conserved` into the
  conservation law on reachable markings (via `PetriNet/Invariant.lean`'s
  `dot_reachable`).
* **T-invariant certificate**: an integer vector `x` over transitions. `tinvB`
  checks `C x = 0`; `tinvB_sound` gives `IsTInvariant`, and `tinvB_cycle`
  the state-equation consequence: a firing sequence with Parikh vector `x`
  returns to where it started.
* **Run witness**: a list of transition indices. `runB` fires it from a list
  marking; `runB_sound` gives a `FireSeq` in `toLNet` with the same Parikh
  vector (`parikh_ofIdx`). Together with `tinvB` this shows a T-invariant is
  *realised* by an actual cycle.

Every check is a `Bool`, evaluated by `decide`.
-/

namespace Pflow
namespace Cert

open Finset LNet

namespace MatNet

variable (M : MatNet)

/-- The incidence entry `C p t` read off the rows, on raw indices. -/
def cE (t p : ℕ) : ℤ := ((M.post.getD t []).getD p 0 : ℤ) - (M.pre.getD t []).getD p 0

/-- P-invariant check: `Σ_p y p * C p t = 0` for every `t`. -/
def pinvB (y : List ℤ) : Bool :=
  (List.range M.nt).all fun t =>
    ((List.range M.np).map fun p => y.getD p 0 * M.cE t p).sum == 0

/-- T-invariant check: `Σ_t x t * C p t = 0` for every `p`. -/
def tinvB (x : List ℤ) : Bool :=
  (List.range M.np).all fun p =>
    ((List.range M.nt).map fun t => x.getD t 0 * M.cE t p).sum == 0

variable {M}

theorem delta_eq_cE (t : M.toLNet.T) (p : M.toLNet.P) : M.toLNet.delta t p = M.cE t p := rfl

/-- **P-invariant soundness.** -/
theorem pinvB_sound {y : List ℤ} (h : M.pinvB y = true) :
    M.toLNet.IsPInvariant (M.vecP y) := by
  intro t
  have := List.all_eq_true.mp h t (List.mem_range.mpr t.isLt)
  rw [beq_iff_eq, sum_range_eq_sum_fin] at this
  simpa [vecP, delta_eq_cE] using this

/-- A checked P-invariant is conserved on every reachable marking. -/
theorem pinvB_conserved {y : List ℤ} (h : M.pinvB y = true) {m₀ m : M.toLNet.Marking}
    (hm : M.toLNet.Reachable m₀ m) : M.toLNet.dot (M.vecP y) m = M.toLNet.dot (M.vecP y) m₀ :=
  dot_reachable (pinvB_sound h) hm

/-- **T-invariant soundness.** -/
theorem tinvB_sound {x : List ℤ} (h : M.tinvB x = true) :
    M.toLNet.IsTInvariant (M.vecT x) := by
  intro p
  have := List.all_eq_true.mp h p (List.mem_range.mpr p.isLt)
  rw [beq_iff_eq, sum_range_eq_sum_fin] at this
  simpa [vecT, delta_eq_cE] using this

/-- A firing sequence whose Parikh vector is a checked T-invariant is a cycle. -/
theorem tinvB_cycle {x : List ℤ} (h : M.tinvB x = true) {σ : List M.toLNet.T}
    {m m' : M.toLNet.Marking} (hσ : M.toLNet.FireSeq m σ m')
    (hp : M.toLNet.parikh σ = M.vecT x) : m' = m :=
  hσ.eq_of_isTInvariant (hp ▸ tinvB_sound h)

/-! ## Run witnesses -/

variable (M)

/-- Fire the transitions with indices `σ` in order from the list marking `l`;
`none` if an index is out of range or a transition is not enabled. -/
def runB : List ℕ → List ℕ → Option (List ℕ)
  | l, [] => some l
  | l, t :: σ =>
    if t < M.nt && allLe (M.pre.getD t []) l then
      runB (fireRow l (M.pre.getD t []) (M.post.getD t [])) σ
    else none

/-- Check: `σ` fires from `l` to `l'`, and transition `t` occurs `x t` times. -/
def runParikhB (l : List ℕ) (σ : List ℕ) (l' : List ℕ) (x : List ℤ) : Bool :=
  M.wf && l.length == M.np && M.runB l σ == some l' &&
    (List.range M.nt).all fun t => (σ.count t : ℤ) == x.getD t 0

variable {M}

/-- A run can be checked piece by piece. -/
theorem runB_append : ∀ (l : List ℕ) (σ₁ σ₂ : List ℕ),
    M.runB l (σ₁ ++ σ₂) = (M.runB l σ₁).bind fun l' => M.runB l' σ₂
  | l, [], σ₂ => by simp [runB]
  | l, t :: σ₁, σ₂ => by
    simp only [List.cons_append, runB]
    split
    · exact runB_append _ σ₁ σ₂
    · rfl

theorem runB_append_of {l l₁ l₂ : List ℕ} {σ₁ σ₂ : List ℕ} (h₁ : M.runB l σ₁ = some l₁)
    (h₂ : M.runB l₁ σ₂ = some l₂) : M.runB l (σ₁ ++ σ₂) = some l₂ := by
  rw [runB_append, h₁, Option.bind_some, h₂]

/-- `runParikhB` from its parts, so that each part can be checked separately. -/
theorem runParikhB_of {l σ l' : List ℕ} {x : List ℤ} (hwf : M.wf = true)
    (hl : l.length = M.np) (hr : M.runB l σ = some l')
    (hc : ((List.range M.nt).all fun t => (σ.count t : ℤ) == x.getD t 0) = true) :
    M.runParikhB l σ l' x = true := by
  simp only [runParikhB, hwf, hl, hr, hc, beq_self_eq_true, Bool.and_self]

theorem runB_sound (hwf : M.wf = true) : ∀ {l l' : List ℕ} {σ : List ℕ}, l.length = M.np →
    M.runB l σ = some l' →
    ∃ τ : List M.toLNet.T, τ.map Fin.val = σ ∧ M.toLNet.FireSeq (M.ofList l) τ (M.ofList l') ∧
      l'.length = M.np
  | l, l', [], hl, h => by
    simp only [runB, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil _, hl⟩
  | l, l', t :: σ, hl, h => by
    simp only [runB] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      let t' : M.toLNet.T := ⟨t, hc.1⟩
      have hl2 := length_fireRow' hwf t' hl
      obtain ⟨τ, hτ, hf, hl'⟩ := runB_sound hwf hl2 h
      refine ⟨t' :: τ, by simp [hτ, t'], .cons ((enabled_iff_allLe hwf t' hl).mpr hc.2) ?_, hl'⟩
      rwa [fire_eq_fireRow hwf t' hl]
    · exact absurd h (by simp)

theorem count_map_val {n : ℕ} (τ : List (Fin n)) (t : Fin n) :
    (τ.map Fin.val).count (t : ℕ) = τ.count t := by
  induction τ with
  | nil => rfl
  | cons a τ ih => simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, Fin.val_inj]

/-- **Realisation.** A checked run is a firing sequence of `toLNet` with Parikh
vector `x`. -/
theorem runParikhB_sound {l σ l' : List ℕ} {x : List ℤ} (h : M.runParikhB l σ l' x = true) :
    ∃ τ : List M.toLNet.T, M.toLNet.FireSeq (M.ofList l) τ (M.ofList l') ∧
      M.toLNet.parikh τ = M.vecT x := by
  simp only [runParikhB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hwf, hl⟩, hr⟩, hc⟩ := h
  obtain ⟨τ, hτ, hf, -⟩ := runB_sound hwf hl hr
  refine ⟨τ, hf, funext fun t => ?_⟩
  have := hc t t.isLt
  rw [← hτ, count_map_val] at this
  simpa [parikh, vecT] using this

end MatNet
end Cert
end Pflow
