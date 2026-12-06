import PflowLeanVerify.Certificate.Invariant
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

/-!
# Reachable-set certificates

Generic, independent of the RNS example.

A **reachable-set certificate** (`ReachCert`) for a net and an initial marking
`m0` claims that an explicit list of markings is exactly the reachable set. It
carries two witnesses, so that the checker never searches:

* `states`: the markings, strictly increasing in the lexicographic order
  `ltB` (so they are pairwise distinct, checked in one pass);
* `tree`: for each state, `(depth, parent, transition)`. A depth-0 state is
  `m0`; any other state is the result of firing `transition` at `parent`,
  whose depth is smaller. This is a spanning tree of reachability, so every
  listed state is reachable (`reachable_of_mem`);
* `succ`: for each state, the indices of the states that firing each *enabled*
  transition produces, in transition order. This proves the list is closed
  under firing (`mem_of_reachable`).

`digits b k n` decodes a marking written as one natural number in base `b`
(least significant place first), a compact way for an engine to ship a large
state list. It needs no lemmas: the checker runs on the decoded lists.

`reachB` checks all of it. Soundness (`reachB_sound`): the reachable markings
are exactly the listed ones, and (`reachB_card`) there are `states.length` of
them.
-/

namespace Pflow
namespace Cert

open LNet

/-- A reachable-set certificate (see the module docstring). -/
structure ReachCert where
  states : List (List ℕ)
  tree : List (ℕ × ℕ × ℕ)
  succ : List (List ℕ)

namespace MatNet

variable (M : MatNet)

/-- One spanning-tree entry is justified. -/
def treeOkB (m0 : List ℕ) (states : List (List ℕ)) (tree : List (ℕ × ℕ × ℕ))
    (e : List ℕ × (ℕ × ℕ × ℕ)) : Bool :=
  if e.2.1 = 0 then e.1 == m0 else
    match states[e.2.2.1]?, tree[e.2.2.1]? with
    | some sp, some ep =>
      decide (ep.1 < e.2.1) && decide (e.2.2.2 < M.nt) &&
        allLe (M.pre.getD e.2.2.2 []) sp &&
        fireRow sp (M.pre.getD e.2.2.2 []) (M.post.getD e.2.2.2 []) == e.1
    | _, _ => false

/-- One successor entry: walking the transitions' `(pre, post)` rows, each
transition enabled at `s` consumes the next index `j`, and `states[j]` must be
the marking firing produces. -/
def succOkB (states : List (List ℕ)) (s : List ℕ) : List (List ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | r :: rs, js =>
    if allLe r.1 s then
      match js with
      | [] => false
      | j :: js =>
        (match states[j]? with
          | some s' => s' == fireRow s r.1 r.2
          | none => false) && succOkB states s rs js
    else succOkB states s rs js

/-- `n` as `k` digits in base `b`, least significant first. -/
def digits (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % b :: digits b k (n / b)

/-- The reachable-set checker. -/
def reachB (m0 : List ℕ) (c : ReachCert) : Bool :=
  M.wf && m0.length == M.np && c.states.all (·.length == M.np) && sortedB c.states &&
    c.states.contains m0 &&
    c.tree.length == c.states.length && (c.states.zip c.tree).all (M.treeOkB m0 c.states c.tree) &&
    c.succ.length == c.states.length &&
    (c.states.zip c.succ).all fun e => succOkB c.states e.1 (M.pre.zip M.post) e.2

variable {M}

theorem reachB_spec {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true) :
    M.wf = true ∧ m0.length = M.np ∧ (∀ s ∈ c.states, s.length = M.np) ∧
      sortedB c.states = true ∧ m0 ∈ c.states ∧ c.tree.length = c.states.length ∧
      (∀ e ∈ c.states.zip c.tree, M.treeOkB m0 c.states c.tree e = true) ∧
      c.succ.length = c.states.length ∧
      (∀ e ∈ c.states.zip c.succ, succOkB c.states e.1 (M.pre.zip M.post) e.2 = true) := by
  simp only [reachB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Index access into a zip. -/
theorem zip_mem {α β : Type} {l₁ : List α} {l₂ : List β} {i : ℕ} (h₁ : i < l₁.length)
    (h₂ : i < l₂.length) : (l₁[i], l₂[i]) ∈ l₁.zip l₂ := by
  have : i < (l₁.zip l₂).length := by simp [h₁, h₂]
  rw [← List.getElem_zip (h := this)]
  exact List.getElem_mem _

/-! ### Closure: every reachable marking is listed -/

theorem succOkB_spec {states : List (List ℕ)} {s : List ℕ} :
    ∀ {rows : List (List ℕ × List ℕ)} {js : List ℕ}, succOkB states s rows js = true →
      ∀ i (hi : i < rows.length), allLe rows[i].1 s = true →
        ∃ s' ∈ states, s' = fireRow s rows[i].1 rows[i].2
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | r :: rs, js, h, i, hi, hen => by
    simp only [succOkB] at h
    split at h
    · rename_i hr
      split at h
      · exact absurd h (by simp)
      · rename_i j js
        rw [Bool.and_eq_true] at h
        cases i with
        | zero =>
          split at h
          · rename_i s' hget
            exact ⟨s', List.mem_of_getElem? hget, beq_iff_eq.mp h.1⟩
          · exact absurd h.1 (by simp)
        | succ i => exact succOkB_spec h.2 i (by simpa using hi) (by simpa using hen)
    · rename_i hr
      cases i with
      | zero => exact absurd hen (by simpa using hr)
      | succ i => exact succOkB_spec h i (by simpa using hi) (by simpa using hen)

theorem closed_step {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true)
    {s : List ℕ} (hs : s ∈ c.states) (t : M.toLNet.T) (he : M.toLNet.Enabled t (M.ofList s)) :
    ∃ s' ∈ c.states, M.toLNet.fire t (M.ofList s) = M.ofList s' := by
  obtain ⟨hwf, -, hlen, -, -, -, -, hsl, hsucc⟩ := reachB_spec h
  obtain ⟨hpl, hpol, -, -⟩ := wf_spec hwf
  have hsn := hlen s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have hi' : i < c.succ.length := hsl ▸ hi
  have hok := hsucc _ (zip_mem hi hi')
  have ht1 : (t : ℕ) < M.pre.length := by rw [hpl]; exact t.isLt
  have ht2 : (t : ℕ) < M.post.length := by rw [hpol]; exact t.isLt
  have ht3 : (t : ℕ) < (M.pre.zip M.post).length := by simp [ht1, ht2]
  have hen := (enabled_iff_allLe hwf t hsn).mp he
  rw [List.getD_eq_getElem _ [] ht1] at hen
  obtain ⟨s', hs', e⟩ := succOkB_spec hok t ht3 (by simpa using hen)
  refine ⟨s', hs', ?_⟩
  rw [fire_eq_fireRow hwf t hsn, e, List.getD_eq_getElem _ [] ht1, List.getD_eq_getElem _ [] ht2]
  simp

theorem mem_of_reachable {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true)
    {m : M.toLNet.Marking} (hm : M.toLNet.Reachable (M.ofList m0) m) :
    ∃ s ∈ c.states, m = M.ofList s := by
  obtain ⟨σ, hσ⟩ := hm
  have key : ∀ {m₁ m₂ : M.toLNet.Marking} {σ : List M.toLNet.T}, M.toLNet.FireSeq m₁ σ m₂ →
      ∀ s ∈ c.states, m₁ = M.ofList s → ∃ s' ∈ c.states, m₂ = M.ofList s' := by
    intro m₁ m₂ σ hσ
    induction hσ with
    | nil m => exact fun s hs e => ⟨s, hs, e⟩
    | cons he _ ih =>
      intro s hs e
      subst e
      obtain ⟨s', hs', e'⟩ := closed_step h hs _ he
      exact ih s' hs' e'
  exact key hσ m0 (reachB_spec h).2.2.2.2.1 rfl

/-! ### Spanning tree: every listed marking is reachable -/

theorem reachable_of_mem {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true)
    {s : List ℕ} (hs : s ∈ c.states) : M.toLNet.Reachable (M.ofList m0) (M.ofList s) := by
  obtain ⟨hwf, -, hlen, -, -, htl, htree, -, -⟩ := reachB_spec h
  have main : ∀ d, ∀ i (hi : i < c.states.length) (hi' : i < c.tree.length),
      c.tree[i].1 = d → M.toLNet.Reachable (M.ofList m0) (M.ofList c.states[i]) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi hi' hd
      have hok := htree _ (zip_mem hi hi')
      simp only [treeOkB, hd] at hok
      split at hok
      · rw [beq_iff_eq.mp hok]; exact Reachable.refl _
      · split at hok
        · rename_i sp ep hsp hep
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
          obtain ⟨⟨⟨hlt, htn⟩, hen⟩, hfire⟩ := hok
          obtain ⟨hpi, rfl⟩ := List.getElem?_eq_some_iff.mp hsp
          obtain ⟨hpi', rfl⟩ := List.getElem?_eq_some_iff.mp hep
          have hpar := ih _ hlt _ hpi hpi' rfl
          let t : M.toLNet.T := ⟨_, htn⟩
          have hspl := hlen _ (List.getElem_mem hpi)
          refine hpar.trans ⟨[t], .cons ((enabled_iff_allLe hwf t hspl).mpr hen) ?_⟩
          rw [fire_eq_fireRow hwf t hspl, hfire]
          exact .nil _
        · exact absurd hok (by simp)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  exact main _ i hi (htl ▸ hi) rfl

/-! ### Soundness -/

/-- **Reachable-set soundness.** The reachable markings are exactly the listed
ones. -/
theorem reachB_sound {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true)
    (m : M.toLNet.Marking) :
    M.toLNet.Reachable (M.ofList m0) m ↔ ∃ s ∈ c.states, m = M.ofList s :=
  ⟨mem_of_reachable h, fun ⟨_, hs, e⟩ => e ▸ reachable_of_mem h hs⟩

/-- **The number of reachable markings is the length of the list.** -/
theorem reachB_card {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true) :
    Nat.card {m // M.toLNet.Reachable (M.ofList m0) m} = c.states.length := by
  classical
  obtain ⟨-, -, hlen, hsort, -⟩ := reachB_spec h
  have hnd : (c.states.map M.ofList).Nodup :=
    (nodup_of_sortedB hsort).map_on fun a ha b hb e => ofList_inj (hlen a ha) (hlen b hb) e
  have e : {m // M.toLNet.Reachable (M.ofList m0) m} ≃ {m // m ∈ (c.states.map M.ofList).toFinset} :=
    Equiv.subtypeEquivRight fun m => by
      rw [reachB_sound h, List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩, fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd, List.length_map]

/-- A Boolean property of every listed state holds at every reachable marking. -/
theorem reachB_forall {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true)
    {q : List ℕ → Bool} (hq : c.states.all q = true) {m : M.toLNet.Marking}
    (hm : M.toLNet.Reachable (M.ofList m0) m) : ∃ s, m = M.ofList s ∧ q s = true := by
  obtain ⟨s, hs, rfl⟩ := mem_of_reachable h hm
  exact ⟨s, rfl, List.all_eq_true.mp hq s hs⟩

/-- Some transition is enabled at a list marking (checked on the `pre` rows). -/
def liveB (s : List ℕ) : Bool := M.pre.any fun r => allLe r s

/-- **Deadlock freedom from a certificate.** If some transition is enabled at
every listed state, then at every reachable marking. -/
theorem reachB_deadlock_free {m0 : List ℕ} {c : ReachCert} (h : M.reachB m0 c = true)
    (hq : c.states.all M.liveB = true) {m : M.toLNet.Marking}
    (hm : M.toLNet.Reachable (M.ofList m0) m) : ∃ t, M.toLNet.Enabled t m := by
  obtain ⟨hwf, -, hlen, -⟩ := reachB_spec h
  obtain ⟨s, hs, rfl⟩ := mem_of_reachable h hm
  obtain ⟨r, hr, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hq s hs)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hi' : i < M.nt := (wf_spec hwf).1 ▸ hi
  refine ⟨⟨i, hi'⟩, (enabled_iff_allLe hwf _ (hlen s hs)).mpr ?_⟩
  rwa [List.getD_eq_getElem _ [] hi]

end MatNet
end Cert
end Pflow
