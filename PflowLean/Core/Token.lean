import PflowLean.Core.Reach

/-!
# Core: tokens are Σ types; the counting marking is a view

Core Lean 4 only (no mathlib, no Std/Batteries).

**Design rule.** Anything declared as a token is a Σ type: the place it sits
in, paired with its data and the evidence that the data satisfies the place's
schema/guard,

  `LNet.Token N C = Σ p : N.P, { d : C.D p // C.Ok p d }`,

not a bare `Nat` with proofs off to the side. A token marking is the list
(a finite multiset, up to `List.Perm`) of the tokens present, `LNet.TMarking`.

Plain black tokens are the degenerate case: `LNet.black`, data `Unit` and
schema `True`, so a black token is just its place.

The counting marking `LNet.Marking = N.P → Nat` that the rest of the library
works on is **derived**: `LNet.count` forgets data and evidence. The
P-invariant theory (`y·C = 0`, `wsum_reach`) is stated on counts and carries
over to every token-level run (`LNet.wsum_treach`), whatever the token data.
For black tokens nothing is lost: two black markings with the same counts are
the same multiset (`LNet.black_perm_iff`), and every counting step lifts to a
token step (`LNet.black_lift`).

A token-level firing is a `Binding`: which tokens are consumed, what stays,
and which tokens are produced, kept as data so a service can return it. What
the produced data is (a transition's computation over the consumed data) is
left open here, so data-carrying nets fit without changing this layer.

Prior work: libpetri (https://github.com/debe/libpetri, Apache-2.0) proves the
same colour-erasure soundness, `proposition_one` (α(R(N)) ⊆ R(N̂)), over
Mathlib. This file is an independent core-Lean proof and copies no code.
See `PRIOR-WORK.md`.
-/

namespace Pflow

variable {Λ : Type}

/-- What a token at each place is: its data type `D p`, and the schema or
guard `Ok p d` that data must satisfy to sit in `p`. -/
structure LNet.Colour (N : LNet Λ) where
  D : N.P → Type
  Ok : (p : N.P) → D p → Prop

/-- Black tokens: no data (`Unit`), no condition (`True`). -/
abbrev LNet.black (N : LNet Λ) : N.Colour := ⟨fun _ => Unit, fun _ _ => True⟩

/-- **A token**: the place it sits in, its data, and the evidence that the
data satisfies the place's schema. -/
abbrev LNet.Token (N : LNet Λ) (C : N.Colour) := Σ p : N.P, { d : C.D p // C.Ok p d }

/-- A token marking: the tokens present, as a list read up to order. -/
abbrev LNet.TMarking (N : LNet Λ) (C : N.Colour) := List (N.Token C)

/-- The black token at `p`. -/
abbrev LNet.blackAt (N : LNet Λ) (p : N.P) : N.Token N.black := ⟨p, ⟨(), trivial⟩⟩

section Count

variable (N : LNet Λ) {C : N.Colour} [DecidableEq N.P]

/-- **The counting view**: how many tokens sit in each place. -/
def LNet.count (ts : N.TMarking C) : N.Marking :=
  fun p => (ts.filter fun x => decide (x.1 = p)).length

theorem LNet.count_nil (p : N.P) : N.count ([] : N.TMarking C) p = 0 := rfl

theorem LNet.count_append (a b : N.TMarking C) (p : N.P) :
    N.count (a ++ b) p = N.count a p + N.count b p := by
  simp [LNet.count, List.filter_append]

theorem LNet.count_cons (x : N.Token C) (ts : N.TMarking C) (p : N.P) :
    N.count (x :: ts) p = (if x.1 = p then 1 else 0) + N.count ts p := by
  unfold LNet.count
  by_cases h : x.1 = p <;> simp [h] <;> omega

theorem LNet.count_perm {a b : N.TMarking C} (h : a.Perm b) : N.count a = N.count b := by
  funext p
  exact (h.filter _).length_eq

/-- A token-level firing of `t` at `ts`: `ts` is, up to order, the consumed
tokens followed by the rest; `pre t` tokens are consumed and `post t` produced
on each place. Data, not a proposition: it says *which* tokens. -/
structure LNet.Binding (t : N.T) (ts : N.TMarking C) where
  consumed : N.TMarking C
  rest : N.TMarking C
  produced : N.TMarking C
  split : ts.Perm (consumed ++ rest)
  hpre : ∀ p, N.count consumed p = N.pre t p
  hpost : ∀ p, N.count produced p = N.post t p

/-- The token marking after the firing. -/
def LNet.Binding.result {N : LNet Λ} {C : N.Colour} [DecidableEq N.P] {t : N.T}
    {ts : N.TMarking C} (b : N.Binding t ts) : N.TMarking C :=
  b.rest ++ b.produced

/-- A token step: some transition with this label fires under some binding. -/
def LNet.TStep (ts : N.TMarking C) (a : Λ) (ts' : N.TMarking C) : Prop :=
  ∃ t, ∃ b : N.Binding t ts, N.label t = a ∧ ts' = b.result

variable {N}

/-- A binding of `t` shows `t` enabled in the counting view. -/
theorem LNet.Binding.enabled {t : N.T} {ts : N.TMarking C} (b : N.Binding t ts) :
    N.Enabled t (N.count ts) := by
  intro p
  rw [N.count_perm b.split, N.count_append, b.hpre]
  omega

/-- **Counting commutes with firing**: the counts after a token firing are
the counting firing of the counts before. -/
theorem LNet.Binding.count_result {t : N.T} {ts : N.TMarking C} (b : N.Binding t ts) :
    N.count b.result = N.fire t (N.count ts) := by
  funext p
  show N.count (b.rest ++ b.produced) p = N.count ts p - N.pre t p + N.post t p
  rw [N.count_append, N.count_perm b.split, N.count_append, b.hpre, b.hpost]
  omega

/-- Every token-level run is a counting run. -/
theorem LNet.count_treach {ts₀ ts : N.TMarking C} (h : RReach (N.TStep) ts₀ ts) :
    RReach N.MStep (N.count ts₀) (N.count ts) := by
  induction h with
  | refl => exact .refl
  | step _ hs ih =>
    obtain ⟨t, b, hl, rfl⟩ := hs
    exact .step ih ⟨t, b.enabled, rfl, hl, b.count_result⟩

/-- **P-invariants hold on token runs**, whatever the tokens carry: the
counting-view weighted sum is conserved. -/
theorem LNet.wsum_treach (L : List N.P) (y : N.P → Int) (Ts : List N.T)
    (hTs : ∀ t, t ∈ Ts) (hinv : IsInvariant L (N.toNet Ts) y)
    {ts₀ ts : N.TMarking C} (h : RReach (N.TStep) ts₀ ts) :
    N.wsum L y (N.count ts) = N.wsum L y (N.count ts₀) :=
  N.wsum_reach (fun _ _ => true) L y Ts hTs hinv (N.count_treach h)

end Count

/-! ## Black tokens: the counting view loses nothing -/

section Black

variable {N : LNet Λ} [DecidableEq N.P]

/-- `m p` black tokens on each place of `Ps`. -/
def LNet.blackTokens (N : LNet Λ) (Ps : List N.P) (m : N.Marking) : N.TMarking N.black :=
  Ps.flatMap fun p => List.replicate (m p) (N.blackAt p)

omit [DecidableEq N.P] in
/-- Two black tokens are equal exactly when they sit in the same place. -/
theorem LNet.black_eq_iff (x y : N.Token N.black) : x = y ↔ x.1 = y.1 := by
  obtain ⟨p, ⟨u, hu⟩⟩ := x
  obtain ⟨q, ⟨v, hv⟩⟩ := y
  cases u; cases v
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; rfl

theorem LNet.count_black (ts : N.TMarking N.black) (x : N.Token N.black) :
    ts.count x = N.count ts x.1 := by
  unfold LNet.count
  rw [List.count, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro y _
  have := N.black_eq_iff y x
  by_cases h : y.1 = x.1 <;> simp_all

/-- **Black markings are their counts**: equal counts, same multiset. -/
theorem LNet.black_perm_iff (a b : N.TMarking N.black) : a.Perm b ↔ N.count a = N.count b := by
  constructor
  · exact N.count_perm
  · intro h
    rw [List.perm_iff_count]
    intro x
    rw [N.count_black, N.count_black, h]

theorem LNet.count_blackTokens (Ps : List N.P) (hnd : Ps.Nodup) (m : N.Marking) (p : N.P) :
    N.count (N.blackTokens Ps m) p = if p ∈ Ps then m p else 0 := by
  induction Ps with
  | nil => rfl
  | cons q qs ih =>
    have hq : q ∉ qs := (List.nodup_cons.mp hnd).1
    have ih := ih (List.nodup_cons.mp hnd).2
    have hsplit : N.blackTokens (q :: qs) m =
        List.replicate (m q) (N.blackAt q) ++ N.blackTokens qs m := rfl
    rw [hsplit, N.count_append, ih]
    have hrep : N.count (List.replicate (m q) (N.blackAt q)) p = if q = p then m q else 0 := by
      unfold LNet.count
      rw [List.filter_replicate]
      by_cases h : q = p <;> simp [h]
    rw [hrep]
    by_cases h : q = p
    · subst h; simp [hq]
    · have : p ≠ q := fun e => h e.symm
      simp [h, this]

/-- On a complete, duplicate-free list of places, `blackTokens` is a
right inverse of `count`. -/
theorem LNet.count_blackTokens_eq (Ps : List N.P) (hnd : Ps.Nodup) (hPs : ∀ p, p ∈ Ps)
    (m : N.Marking) : N.count (N.blackTokens Ps m) = m := by
  funext p
  rw [N.count_blackTokens Ps hnd, if_pos (hPs p)]

/-- **Every counting step lifts to a black token step**: the binding consumes
`pre t` black tokens and produces `post t`, and is returned as data. -/
def LNet.blackBinding (Ps : List N.P) (hnd : Ps.Nodup) (hPs : ∀ p, p ∈ Ps)
    {t : N.T} (ts : N.TMarking N.black) (he : N.Enabled t (N.count ts)) :
    N.Binding t ts where
  consumed := N.blackTokens Ps (N.pre t)
  rest := N.blackTokens Ps fun p => N.count ts p - N.pre t p
  produced := N.blackTokens Ps (N.post t)
  split := by
    rw [N.black_perm_iff]
    funext p
    rw [N.count_append, N.count_blackTokens_eq Ps hnd hPs, N.count_blackTokens_eq Ps hnd hPs]
    have := he p
    omega
  hpre p := by rw [N.count_blackTokens_eq Ps hnd hPs]
  hpost p := by rw [N.count_blackTokens_eq Ps hnd hPs]

theorem LNet.black_lift (Ps : List N.P) (hnd : Ps.Nodup) (hPs : ∀ p, p ∈ Ps)
    {ts : N.TMarking N.black} {a : Λ} {m' : N.Marking} (h : N.MStep (N.count ts) a m') :
    ∃ ts', N.TStep ts a ts' ∧ N.count ts' = m' := by
  obtain ⟨t, he, _, hl, rfl⟩ := h
  let b := N.blackBinding Ps hnd hPs ts he
  exact ⟨b.result, ⟨t, b, hl, rfl⟩, b.count_result⟩

end Black

end Pflow
