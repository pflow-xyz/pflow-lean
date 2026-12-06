import PflowLeanVerify.PetriNet.Trace

/-!
# Partial-order reduction: persistent sets

Generic, independent of any example.

**Scheme.** Persistent (stubborn) sets in the sense of Godefroid, with the
structural independence `LNet.Indep` (disjoint arc supports) of `Trace.lean`.
A *reduction* is any function `S : N.Marking → Set N.T`; the reduced system
fires, at a marking `m`, only the enabled transitions that lie in `S m`
(`RedFireSeq`, `RedReachable`). The conditions are hypotheses (Props), checked
only at markings reachable from the start, never algorithms:

* `Persistent (S m) m`: every transition of every firing sequence from `m` that
  avoids `S m` is independent of every transition of `S m`. (It is enough to
  check the transitions that can actually occur on such a sequence.)
* `KeyFor W (S m) m`, for a set `W` of transitions: either `S m` contains every
  transition enabled at `m` (it is *fully expanded*), or it contains an enabled
  transition from `W`. For `W = univ` this is the classic nonemptiness condition
  (`keyFor_univ_of_nonempty`).

**What is preserved, exactly.** Call `m` `W`-quiescent (`Quiescent W m`) when no
transition of `W` is enabled at `m`. Then (`exists_red_traceEquiv`): every full
firing sequence `σ` from `m₀` to a `W`-quiescent `m` has a Mazurkiewicz
trace-equivalent reordering `τ` (`TraceEquiv σ τ`, so the same Parikh vector)
that is a *reduced* firing sequence from `m₀` to the same `m`. Hence
(`redReachable_iff_of_quiescent`) the reduced and the full system reach the same
`W`-quiescent markings. With `W = univ` the `W`-quiescent markings are the
deadlocks (`redReachable_iff_of_deadlock`): the classic stubborn-set theorem.

Nothing more is claimed: in particular markings that are not `W`-quiescent
(e.g. arbitrary intermediate markings) are in general **not** preserved, and no
claim is made about home markings or liveness.

`minRankSet rank m` (fire only the enabled transitions of least rank) is a
generic way to build a reduction; it always satisfies the nonemptiness
condition (`minRankSet_nonempty`), but persistence depends on the net.
-/

namespace Pflow
namespace LNet

variable {Λ : Type} (N : LNet Λ)

/-! ## Definitions -/

/-- `S` is **persistent** at `m`: along any firing sequence from `m` that uses no
transition of `S`, every transition fired is independent of all of `S`. -/
def Persistent (S : Set N.T) (m : N.Marking) : Prop :=
  ∀ (w : List N.T) (m' : N.Marking), N.FireSeq m w m' → (∀ u ∈ w, u ∉ S) →
    ∀ u ∈ w, ∀ t ∈ S, N.Indep u t

/-- No transition of `W` is enabled at `m`. -/
def Quiescent (W : Set N.T) (m : N.Marking) : Prop := ∀ t ∈ W, ¬ N.Enabled t m

/-- No transition at all is enabled at `m`. -/
def Deadlock (m : N.Marking) : Prop := ∀ t, ¬ N.Enabled t m

/-- The key condition for `W`: `S` is fully expanded at `m`, or it contains a
transition of `W` that is enabled at `m`. -/
def KeyFor (W S : Set N.T) (m : N.Marking) : Prop :=
  (∀ u, N.Enabled u m → u ∈ S) ∨ ∃ t ∈ S, N.Enabled t m ∧ t ∈ W

/-- A **reduced firing sequence**: each transition fired is enabled and lies in the
reduction's set at the marking where it is fired. -/
inductive RedFireSeq (S : N.Marking → Set N.T) : N.Marking → List N.T → N.Marking → Prop
  | nil (m : N.Marking) : RedFireSeq S m [] m
  | cons {t : N.T} {m m' : N.Marking} {σ : List N.T} :
      t ∈ S m → N.Enabled t m → RedFireSeq S (N.fire t m) σ m' → RedFireSeq S m (t :: σ) m'

/-- `m` is reachable from `m₀` in the reduced system. -/
def RedReachable (S : N.Marking → Set N.T) (m₀ m : N.Marking) : Prop :=
  ∃ σ, N.RedFireSeq S m₀ σ m

/-- The enabled transitions of least rank: a generic way to build a reduction. -/
def minRankSet (rank : N.T → ℕ) (m : N.Marking) : Set N.T :=
  {t | N.Enabled t m ∧ ∀ u, N.Enabled u m → rank t ≤ rank u}

variable {N}

/-! ## The reduced system is a subsystem -/

theorem RedFireSeq.fireSeq {S : N.Marking → Set N.T} {m m' : N.Marking} {σ : List N.T}
    (h : N.RedFireSeq S m σ m') : N.FireSeq m σ m' := by
  induction h with
  | nil => exact .nil _
  | cons _ he _ ih => exact .cons he ih

theorem RedReachable.reachable {S : N.Marking → Set N.T} {m₀ m : N.Marking}
    (h : N.RedReachable S m₀ m) : N.Reachable m₀ m :=
  let ⟨_, hσ⟩ := h; ⟨_, hσ.fireSeq⟩

theorem RedReachable.refl (S : N.Marking → Set N.T) (m : N.Marking) : N.RedReachable S m m :=
  ⟨[], .nil m⟩

theorem RedFireSeq.append {S : N.Marking → Set N.T} {m m' m'' : N.Marking} {σ τ : List N.T}
    (h₁ : N.RedFireSeq S m σ m') (h₂ : N.RedFireSeq S m' τ m'') :
    N.RedFireSeq S m (σ ++ τ) m'' := by
  induction h₁ with
  | nil => exact h₂
  | cons hs he _ ih => exact .cons hs he (ih h₂)

theorem RedReachable.trans {S : N.Marking → Set N.T} {m₁ m₂ m₃ : N.Marking}
    (h₁ : N.RedReachable S m₁ m₂) (h₂ : N.RedReachable S m₂ m₃) : N.RedReachable S m₁ m₃ :=
  let ⟨σ, hσ⟩ := h₁; let ⟨τ, hτ⟩ := h₂; ⟨σ ++ τ, hσ.append hτ⟩

/-- An invariant of the reduced steps holds along every reduced firing sequence. -/
theorem RedFireSeq.invariant {S : N.Marking → Set N.T} (I : N.Marking → Prop)
    (hI : ∀ m t, I m → t ∈ S m → N.Enabled t m → I (N.fire t m)) {m m' : N.Marking}
    {σ : List N.T} (h : N.RedFireSeq S m σ m') (hm : I m) : I m' := by
  induction h with
  | nil => exact hm
  | cons hs he _ ih => exact ih (hI _ _ hm hs he)

/-- One reduced step. -/
theorem RedReachable.step {S : N.Marking → Set N.T} {m₀ m : N.Marking} {t : N.T}
    (h : N.RedReachable S m₀ m) (hs : t ∈ S m) (he : N.Enabled t m) :
    N.RedReachable S m₀ (N.fire t m) :=
  h.trans ⟨[t], .cons hs he (.nil _)⟩

/-! ## Trace-equivalence lemmas -/

theorem SwapStep.cons {σ τ : List N.T} (a : N.T) (h : N.SwapStep σ τ) :
    N.SwapStep (a :: σ) (a :: τ) := by
  obtain ⟨l, r, hi⟩ := h
  exact .swap (a :: l) r hi

/-- Trace equivalence is a congruence for prefixing a transition. -/
theorem TraceEquiv.cons {σ τ : List N.T} (a : N.T) (h : N.TraceEquiv σ τ) :
    N.TraceEquiv (a :: σ) (a :: τ) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (hs.cons a)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem TraceEquiv.refl' (σ : List N.T) : N.TraceEquiv σ σ := .refl _

theorem TraceEquiv.trans' {σ τ υ : List N.T} (h₁ : N.TraceEquiv σ τ) (h₂ : N.TraceEquiv τ υ) :
    N.TraceEquiv σ υ := .trans _ _ _ h₁ h₂

/-- A transition independent of every transition of `w` moves in front of `w`. -/
theorem traceEquiv_move_front {s : N.T} (v : List N.T) :
    ∀ (w : List N.T), (∀ u ∈ w, N.Indep u s) → N.TraceEquiv (w ++ s :: v) (s :: (w ++ v))
  | [], _ => .refl _
  | a :: w, hw => by
    have ih := traceEquiv_move_front v w fun u hu => hw u (List.mem_cons_of_mem _ hu)
    refine (ih.cons a).trans' ?_
    exact .rel _ _ (.swap [] (w ++ v) (hw a List.mem_cons_self))

/-! ## Enabledness along independent sequences -/

/-- Firing a sequence of transitions all independent of `t` does not change
whether `t` is enabled. -/
theorem enabled_iff_of_fireSeq_indep {t : N.T} {m m' : N.Marking} {w : List N.T}
    (h : N.FireSeq m w m') (hw : ∀ u ∈ w, N.Indep u t) : N.Enabled t m ↔ N.Enabled t m' := by
  induction h with
  | nil => exact Iff.rfl
  | @cons u m _ σ _ _ ih =>
    rw [← ih fun u hu => hw u (List.mem_cons_of_mem _ hu)]
    exact (enabled_fire_iff (hw u List.mem_cons_self) m).symm

/-- Split a list at the first element of `S`. -/
theorem exists_first_mem (S : Set N.T) :
    ∀ σ : List N.T, (∃ x ∈ σ, x ∈ S) →
      ∃ w s v, σ = w ++ s :: v ∧ s ∈ S ∧ ∀ u ∈ w, u ∉ S
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: σ, ⟨x, hx, hxS⟩ => by
    by_cases ha : a ∈ S
    · exact ⟨[], a, σ, rfl, ha, by simp⟩
    · have hx' : x ∈ σ := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd hxS ha
        · exact h
      obtain ⟨w, s, v, rfl, hs, hw⟩ := exists_first_mem S σ ⟨x, hx', hxS⟩
      refine ⟨a :: w, s, v, rfl, hs, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      exacts [ha, hw u h]

/-! ## The reduction theorem -/

/-- One reduction step: if `σ` fires from `m` to a `W`-quiescent marking and is
not empty, then some transition `s ∈ S m` can be moved to the front of `σ`. -/
theorem exists_front_of_persistent {S : Set N.T} {W : Set N.T} {m m' : N.Marking}
    {σ : List N.T} (hP : N.Persistent S m) (hK : N.KeyFor W S m)
    (h : N.FireSeq m σ m') (hq : N.Quiescent W m') (hne : σ ≠ []) :
    ∃ s ρ, s ∈ S ∧ N.TraceEquiv σ (s :: ρ) := by
  have hmem : ∃ x ∈ σ, x ∈ S := by
    by_contra hno
    push Not at hno
    rcases hK with hfull | ⟨t, htS, hte, htW⟩
    · obtain ⟨u, σ', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact hno u List.mem_cons_self (hfull u (fireSeq_cons_iff.mp h).1)
    · have hind : ∀ u ∈ σ, N.Indep u t := fun u hu => hP σ m' h hno u hu t htS
      exact hq t htW ((enabled_iff_of_fireSeq_indep h hind).mp hte)
  obtain ⟨w, s, v, rfl, hs, hw⟩ := exists_first_mem S σ hmem
  obtain ⟨m₁, hw₁, -⟩ := fireSeq_append_iff.mp h
  have hind : ∀ u ∈ w, N.Indep u s := fun u hu => hP w m₁ hw₁ hw u hu s hs
  exact ⟨s, w ++ v, hs, traceEquiv_move_front v w hind⟩

/-- **Partial-order reduction theorem (persistent sets).** Suppose that at every
marking reachable from `m₀`, `S` is persistent and satisfies the key condition for
`W`. Then every firing sequence `σ` from `m₀` to a `W`-quiescent marking `m` is
trace-equivalent to a reduced firing sequence `τ` from `m₀` to `m`. -/
theorem exists_red_traceEquiv {S : N.Marking → Set N.T} {W : Set N.T} {m₀ : N.Marking}
    (hP : ∀ m, N.Reachable m₀ m → N.Persistent (S m) m)
    (hK : ∀ m, N.Reachable m₀ m → N.KeyFor W (S m) m)
    {σ : List N.T} {m : N.Marking} (h : N.FireSeq m₀ σ m) (hq : N.Quiescent W m) :
    ∃ τ, N.TraceEquiv σ τ ∧ N.RedFireSeq S m₀ τ m := by
  suffices key : ∀ (len : ℕ) (m₁ : N.Marking) (σ : List N.T), σ.length = len →
      N.Reachable m₀ m₁ → N.FireSeq m₁ σ m → ∃ τ, N.TraceEquiv σ τ ∧ N.RedFireSeq S m₁ τ m from
    key _ m₀ σ rfl (Reachable.refl _) h
  intro len
  induction len with
  | zero =>
    intro m₁ σ hl _ hσ
    obtain rfl := List.length_eq_zero_iff.mp hl
    obtain rfl := fireSeq_nil_iff.mp hσ
    exact ⟨[], .refl _, .nil _⟩
  | succ len ih =>
    intro m₁ σ hl hr hσ
    have hne : σ ≠ [] := by rintro rfl; simp at hl
    obtain ⟨s, ρ, hs, he⟩ := exists_front_of_persistent (hP m₁ hr) (hK m₁ hr) hσ hq hne
    obtain ⟨hse, hρ⟩ := fireSeq_cons_iff.mp ((TraceEquiv.fireSeq_iff he).mp hσ)
    have hlen : ρ.length = len := by
      have := (TraceEquiv.perm he).length_eq
      simp only [List.length_cons] at this
      omega
    obtain ⟨τ, hτ, hred⟩ := ih (N.fire s m₁) ρ hlen (hr.trans ⟨[s], .cons hse (.nil _)⟩) hρ
    exact ⟨s :: τ, he.trans' (hτ.cons s), .cons hs hse hred⟩

/-- **The reduced system reaches exactly the reachable `W`-quiescent markings.** -/
theorem redReachable_iff_of_quiescent {S : N.Marking → Set N.T} {W : Set N.T}
    {m₀ m : N.Marking}
    (hP : ∀ m, N.Reachable m₀ m → N.Persistent (S m) m)
    (hK : ∀ m, N.Reachable m₀ m → N.KeyFor W (S m) m) (hq : N.Quiescent W m) :
    N.RedReachable S m₀ m ↔ N.Reachable m₀ m := by
  refine ⟨RedReachable.reachable, fun ⟨σ, hσ⟩ => ?_⟩
  obtain ⟨τ, -, hτ⟩ := exists_red_traceEquiv hP hK hσ hq
  exact ⟨τ, hτ⟩

/-! ## Deadlocks: the classic stubborn-set theorem -/

theorem quiescent_univ_iff {m : N.Marking} : N.Quiescent Set.univ m ↔ N.Deadlock m := by
  simp [Quiescent, Deadlock]

/-- The classic nonemptiness condition gives the key condition for `W = univ`. -/
theorem keyFor_univ_of_nonempty {S : Set N.T} {m : N.Marking}
    (h : (∃ u, N.Enabled u m) → ∃ t ∈ S, N.Enabled t m) : N.KeyFor Set.univ S m := by
  by_cases hen : ∃ u, N.Enabled u m
  · obtain ⟨t, htS, hte⟩ := h hen
    exact .inr ⟨t, htS, hte, Set.mem_univ _⟩
  · push Not at hen
    exact .inl fun u hu => absurd hu (hen u)

/-- **Stubborn-set theorem for deadlocks.** If at every reachable marking `S` is
persistent and contains an enabled transition whenever some transition is
enabled, then every firing sequence to a deadlock is trace-equivalent to a
reduced one. -/
theorem exists_red_traceEquiv_of_deadlock {S : N.Marking → Set N.T} {m₀ : N.Marking}
    (hP : ∀ m, N.Reachable m₀ m → N.Persistent (S m) m)
    (hN : ∀ m, N.Reachable m₀ m → (∃ u, N.Enabled u m) → ∃ t ∈ S m, N.Enabled t m)
    {σ : List N.T} {m : N.Marking} (h : N.FireSeq m₀ σ m) (hd : N.Deadlock m) :
    ∃ τ, N.TraceEquiv σ τ ∧ N.RedFireSeq S m₀ τ m :=
  exists_red_traceEquiv hP (fun m hm => keyFor_univ_of_nonempty (hN m hm)) h
    (quiescent_univ_iff.mpr hd)

/-- **The reduced system reaches exactly the reachable deadlocks.** -/
theorem redReachable_iff_of_deadlock {S : N.Marking → Set N.T} {m₀ m : N.Marking}
    (hP : ∀ m, N.Reachable m₀ m → N.Persistent (S m) m)
    (hN : ∀ m, N.Reachable m₀ m → (∃ u, N.Enabled u m) → ∃ t ∈ S m, N.Enabled t m)
    (hd : N.Deadlock m) : N.RedReachable S m₀ m ↔ N.Reachable m₀ m :=
  redReachable_iff_of_quiescent hP (fun m hm => keyFor_univ_of_nonempty (hN m hm))
    (quiescent_univ_iff.mpr hd)

/-! ## Helpers for building reductions -/

/-- A fully expanded set is persistent: no nonempty firing sequence avoids it. -/
theorem persistent_of_forall_enabled_mem {S : Set N.T} {m : N.Marking}
    (h : ∀ u, N.Enabled u m → u ∈ S) : N.Persistent S m := by
  intro w m' hw hav u hu
  obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  exact absurd (h a (fireSeq_cons_iff.mp hw).1) (hav a List.mem_cons_self)

/-- `minRankSet` contains an enabled transition whenever one is enabled. -/
theorem minRankSet_nonempty (rank : N.T → ℕ) {m : N.Marking} (h : ∃ u, N.Enabled u m) :
    ∃ t ∈ N.minRankSet rank m, N.Enabled t m := by
  classical
  have hex : ∃ r, ∃ u, N.Enabled u m ∧ rank u = r :=
    let ⟨u, hu⟩ := h; ⟨_, u, hu, rfl⟩
  obtain ⟨t, hte, htr⟩ := Nat.find_spec hex
  refine ⟨t, ⟨hte, fun u hu => ?_⟩, hte⟩
  rw [htr]
  exact Nat.find_min' hex ⟨u, hu, rfl⟩

/-- If exactly the transition `t` is enabled, `minRankSet` is fully expanded. -/
theorem mem_minRankSet_of_unique (rank : N.T → ℕ) {m : N.Marking} {t : N.T}
    (hte : N.Enabled t m) (huniq : ∀ u, N.Enabled u m → u = t) :
    t ∈ N.minRankSet rank m :=
  ⟨hte, fun u hu => by rw [huniq u hu]⟩

end LNet
end Pflow
