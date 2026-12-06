import PflowLeanVerify.Certificate.Iso
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# A concrete, computable encoding of a finite net

Generic, independent of the RNS example.

`MatNet` is what an engine emits: `np` places and `nt` transitions, numbered from
`0`, and the arc weights as two `nt × np` matrices of naturals, one row per
transition (`pre`, `post`). `MatNet.toLNet` reads it as a pflow-lean Core net
with `P = Fin np`, `T = Fin nt`, so every theorem of `PetriNet/` applies to it,
and `LNet.Iso` (`Certificate/Iso.lean`) moves results to a net written with its
own types.

Markings are lists of naturals (`ofList l p = l[p]`, `0` past the end). The
Boolean helpers walk rows structurally (`allLe`, `fireRow`, `ltB`), so the
kernel evaluates them in time linear in the row length; the lemmas here connect
each to its meaning in `toLNet`.
-/

namespace Pflow
namespace Cert

open Finset

/-- A finite P/T net as matrices: `pre` and `post` have one row per transition,
each row one entry per place. -/
structure MatNet where
  np : ℕ
  nt : ℕ
  pre : List (List ℕ)
  post : List (List ℕ)
  deriving Repr

namespace MatNet

variable (M : MatNet)

/-- The net as a pflow-lean Core `LNet` on `Fin np` / `Fin nt`. -/
abbrev toLNet : LNet (Fin M.nt) where
  P := Fin M.np
  T := Fin M.nt
  pre t p := (M.pre.getD t []).getD p 0
  post t p := (M.post.getD t []).getD p 0
  label := id


/-- Shape check: `nt` rows in each matrix, each of length `np`. -/
def wf : Bool :=
  M.pre.length == M.nt && M.post.length == M.nt &&
    M.pre.all (·.length == M.np) && M.post.all (·.length == M.np)

/-- A list read as a marking. -/
def ofList (l : List ℕ) : M.toLNet.Marking := fun p => l.getD p 0

/-- An integer vector over places. -/
def vecP (y : List ℤ) : M.toLNet.P → ℤ := fun p => y.getD p 0

/-- An integer vector over transitions. -/
def vecT (x : List ℤ) : M.toLNet.T → ℤ := fun t => x.getD t 0

theorem toLNet_pre (t : M.toLNet.T) (p : M.toLNet.P) :
    M.toLNet.pre t p = (M.pre.getD t []).getD p 0 := rfl
theorem toLNet_post (t : M.toLNet.T) (p : M.toLNet.P) :
    M.toLNet.post t p = (M.post.getD t []).getD p 0 := rfl

theorem wf_spec {M : MatNet} (h : M.wf = true) :
    M.pre.length = M.nt ∧ M.post.length = M.nt ∧
      (∀ r ∈ M.pre, r.length = M.np) ∧ (∀ r ∈ M.post, r.length = M.np) := by
  simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end MatNet

/-! ## Row helpers -/

/-- `a ≤ b` entrywise (on the common prefix). -/
def allLe : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => decide (a ≤ b) && allLe as bs
  | _, _ => true

/-- `m - a + b` entrywise: firing a transition with rows `a` (pre), `b` (post). -/
def fireRow : List ℕ → List ℕ → List ℕ → List ℕ
  | m :: ms, a :: as, b :: bs => (m - a + b) :: fireRow ms as bs
  | _, _, _ => []

/-- Strict lexicographic order on lists of naturals. -/
def ltB : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && ltB as bs)

/-- Strictly increasing in `ltB`. -/
def sortedB : List (List ℕ) → Bool
  | a :: b :: l => ltB a b && sortedB (b :: l)
  | _ => true

theorem allLe_iff : ∀ {as bs : List ℕ}, as.length = bs.length →
    (allLe as bs = true ↔ ∀ i, as.getD i 0 ≤ bs.getD i 0)
  | [], [], _ => by simp [allLe]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [allLe, Bool.and_eq_true, decide_eq_true_eq, allLe_iff h]
    constructor
    · rintro ⟨h1, h2⟩ (_ | i)
      · simpa using h1
      · simpa using h2 i
    · intro H
      exact ⟨by simpa using H 0, fun i => by simpa using H (i + 1)⟩

theorem length_fireRow : ∀ {m a b : List ℕ}, a.length = m.length → b.length = m.length →
    (fireRow m a b).length = m.length
  | [], _, _, _, _ => by simp [fireRow]
  | _ :: _, a :: _, b :: _, ha, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    simp [fireRow, length_fireRow ha hb]

theorem getD_fireRow : ∀ {m a b : List ℕ}, a.length = m.length → b.length = m.length →
    ∀ i, (fireRow m a b).getD i 0 = m.getD i 0 - a.getD i 0 + b.getD i 0
  | [], [], [], _, _, i => by simp [fireRow]
  | _ :: _, a :: _, b :: _, ha, hb, i => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    cases i with
    | zero => simp [fireRow]
    | succ i => simpa [fireRow] using getD_fireRow ha hb i

theorem ltB_irrefl : ∀ a : List ℕ, ltB a a = false
  | [] => rfl
  | a :: as => by simp [ltB, ltB_irrefl as]

theorem ltB_trans : ∀ {a b c : List ℕ}, ltB a b = true → ltB b c = true → ltB a c = true
  | [], [], _, h, _ => by simp [ltB] at h
  | [], _ :: _, [], _, h => by simp [ltB] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [ltB] at h
  | _ :: _, _ :: _, [], _, h => by simp [ltB] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [ltB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, ltB_trans h1 h2⟩

theorem sortedB_head : ∀ {a : List ℕ} {l : List (List ℕ)}, sortedB (a :: l) = true →
    ∀ c ∈ l, ltB a c = true
  | _, [], _, _, hc => by simp at hc
  | a, b :: l, h, c, hc => by
    simp only [sortedB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ltB_trans h.1 (sortedB_head h.2 c hc)

theorem nodup_of_sortedB : ∀ {l : List (List ℕ)}, sortedB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: l, h => by
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_sortedB ?_⟩
    · have := sortedB_head h a ha; rw [ltB_irrefl] at this; exact absurd this (by simp)
    · simp only [sortedB, Bool.and_eq_true] at h; exact h.2

/-- Two lists of the same length that agree at every index are equal. -/
theorem eq_of_getD_eq {l₁ l₂ : List ℕ} (h : l₁.length = l₂.length)
    (H : ∀ i < l₁.length, l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  apply List.ext_getElem h
  intro i h₁ h₂
  have := H i h₁
  rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this

/-- `Σ_{i < n} f i` as a list sum is the `Fin n` sum. -/
theorem sum_range_eq_sum_fin (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
                 simp

/-! ## Rows as the semantics of `toLNet` -/

namespace MatNet

variable {M : MatNet}

theorem row_length (h : M.wf = true) (t : M.toLNet.T) :
    (M.pre.getD t []).length = M.np ∧ (M.post.getD t []).length = M.np := by
  obtain ⟨hl1, hl2, hr1, hr2⟩ := wf_spec h
  have ht1 : (t : ℕ) < M.pre.length := by rw [hl1]; exact t.isLt
  have ht2 : (t : ℕ) < M.post.length := by rw [hl2]; exact t.isLt
  rw [List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2]
  exact ⟨hr1 _ (List.getElem_mem _), hr2 _ (List.getElem_mem _)⟩

theorem getD_of_length {l : List ℕ} (hl : l.length = M.np) {i : ℕ} (hi : M.np ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_default]; omega

/-- Enabling in `toLNet` is `allLe` on the transition's `pre` row. -/
theorem enabled_iff_allLe (h : M.wf = true) (t : M.toLNet.T) {l : List ℕ}
    (hl : l.length = M.np) :
    M.toLNet.Enabled t (M.ofList l) ↔ allLe (M.pre.getD t []) l = true := by
  have hr := (row_length h t).1
  rw [allLe_iff (hr.trans hl.symm)]
  constructor
  · intro H i
    by_cases hi : i < M.np
    · exact H ⟨i, hi⟩
    · rw [getD_of_length hr (by omega)]; exact Nat.zero_le _
  · intro H p; exact H p

/-- Firing in `toLNet` is `fireRow` on the transition's rows. -/
theorem fire_eq_fireRow (h : M.wf = true) (t : M.toLNet.T) {l : List ℕ}
    (hl : l.length = M.np) :
    M.toLNet.fire t (M.ofList l) = M.ofList (fireRow l (M.pre.getD t []) (M.post.getD t [])) := by
  have hr := row_length h t
  funext p
  simp only [LNet.fire, ofList]
  rw [getD_fireRow (hr.1.trans hl.symm) (hr.2.trans hl.symm)]

theorem length_fireRow' (h : M.wf = true) (t : M.toLNet.T) {l : List ℕ}
    (hl : l.length = M.np) :
    (fireRow l (M.pre.getD t []) (M.post.getD t [])).length = M.np := by
  have hr := row_length h t
  rw [length_fireRow (hr.1.trans hl.symm) (hr.2.trans hl.symm), hl]

/-- `ofList` is injective on lists of length `np`. -/
theorem ofList_inj {l₁ l₂ : List ℕ} (h₁ : l₁.length = M.np) (h₂ : l₂.length = M.np)
    (h : M.ofList l₁ = M.ofList l₂) : l₁ = l₂ :=
  eq_of_getD_eq (h₁.trans h₂.symm) fun i hi => congrFun h ⟨i, h₁ ▸ hi⟩

/-- The incidence entry of `toLNet`, read off the rows. -/
theorem delta_eq (t : M.toLNet.T) (p : M.toLNet.P) :
    M.toLNet.delta t p = ((M.post.getD t []).getD p 0 : ℤ) - (M.pre.getD t []).getD p 0 := rfl

end MatNet
end Cert
end Pflow
