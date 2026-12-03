import PflowLean.Core.Finite
import PflowLean.Core.Token

/-!
# Core: certificate lemmas

Core Lean 4 only (no mathlib, no Std/Batteries).

Small lemmas that turn a *checkable fact about the incidence matrix or a finite
list* into a statement about **every reachable marking**.  They are what a
generated certificate file (the `pflow_lean` tool of pflow.xyz) calls; each
side condition is a closed `decide`.

* **Invariant bounds.**  If `y` is a P-invariant (`y·C = 0`, `IsInvariant`),
  `c ≤ y` pointwise on the places and `y·m₀ ≤ K`, then `c·m ≤ K` on every
  reachable `m` (`LNet.reach_wsum_le`); with `y ≥ 0` and `y p ≥ 1` this bounds
  the place `p` (`LNet.reach_le_of_invariant`).
* **Firing-sequence witnesses.**  `FinNet.runB w` fires a list of transitions
  from the initial marking.  If the marking it reaches satisfies a Boolean
  test, some reachable marking does (`FinNet.exists_reach_of_witnessB`): a
  concrete counterexample, checked by `decide`.  Witnesses are data
  (`FinNet.Run`, `FinNet.Witness`, subtypes), not `∃`: the trace and the
  marking can be read back out of the proof term, and the marking as
  Σ-typed black tokens (`FinNet.Run.tokens`, `Core/Token.lean`).
-/

namespace Pflow

theorem sumOver_le {P : Type} (L : List P) {g h : P → Int}
    (H : ∀ p, p ∈ L → g p ≤ h p) : sumOver L g ≤ sumOver L h := by
  induction L with
  | nil => exact Int.le_refl _
  | cons p L ih =>
    simp only [sumOver_cons]
    exact Int.add_le_add (H p List.mem_cons_self) (ih fun q hq => H q (List.mem_cons_of_mem _ hq))

/-- One term of a sum of non-negative terms is at most the sum. -/
theorem single_le_sumOver {P : Type} (L : List P) {g : P → Int} {p : P} (hp : p ∈ L)
    (H : ∀ q, q ∈ L → 0 ≤ g q) : g p ≤ sumOver L g := by
  induction L with
  | nil => cases hp
  | cons q L ih =>
    simp only [sumOver_cons]
    have hq := H q List.mem_cons_self
    have hrest : 0 ≤ sumOver L g := by
      have := sumOver_le L (g := fun _ => (0 : Int)) (h := g)
        (fun r hr => H r (List.mem_cons_of_mem _ hr))
      rwa [sumOver_zero] at this
    cases List.mem_cons.mp hp with
    | inl h => subst h; exact Int.le_add_of_nonneg_right hrest
    | inr h =>
      have := ih h fun r hr => H r (List.mem_cons_of_mem _ hr)
      exact Int.le_trans this (Int.le_add_of_nonneg_left hq)

section Bounds

variable {Λ : Type} (N : LNet Λ)

theorem LNet.wsum_le_of_dominates (L : List N.P) (c y : N.P → Int)
    (hd : ∀ p, p ∈ L → c p ≤ y p) (m : N.Marking) :
    N.wsum L c m ≤ N.wsum L y m :=
  sumOver_le L fun p hp =>
    Int.mul_le_mul_of_nonneg_right (hd p hp) (Int.natCast_nonneg _)

/-- **A P-invariant dominating `c` bounds `c·m` on every reachable marking.** -/
theorem LNet.reach_wsum_le (g : N.Guard) (L : List N.P) (y c : N.P → Int)
    (Ts : List N.T) (hTs : ∀ t, t ∈ Ts) (hinv : IsInvariant L (N.toNet Ts) y)
    (hd : ∀ p, p ∈ L → c p ≤ y p) {m₀ : N.Marking} {K : Int}
    (hinit : N.wsum L y m₀ ≤ K) {m : N.Marking} (hm : RReach (N.GStep g) m₀ m) :
    N.wsum L c m ≤ K := by
  have h := N.wsum_reach g L y Ts hTs hinv hm
  have := N.wsum_le_of_dominates L c y hd m
  omega

/-- **A semi-positive P-invariant with `y p ≥ 1` bounds the place `p`.** -/
theorem LNet.reach_le_of_invariant (g : N.Guard) (L : List N.P) (y : N.P → Int)
    (Ts : List N.T) (hTs : ∀ t, t ∈ Ts) (hinv : IsInvariant L (N.toNet Ts) y)
    (p : N.P) (hp : p ∈ L) (hy : ∀ q, q ∈ L → 0 ≤ y q) (hyp : 1 ≤ y p)
    {m₀ : N.Marking} {K : Int} (hinit : N.wsum L y m₀ ≤ K)
    {m : N.Marking} (hm : RReach (N.GStep g) m₀ m) : (m p : Int) ≤ K := by
  have h := N.wsum_reach g L y Ts hTs hinv hm
  have h1 : y p * (m p : Int) ≤ N.wsum L y m :=
    single_le_sumOver L (g := fun q => y q * (m q : Int)) hp
      fun q hq => Int.mul_nonneg (hy q hq) (Int.natCast_nonneg _)
  have h2 : (1 : Int) * (m p : Int) ≤ y p * (m p : Int) :=
    Int.mul_le_mul_of_nonneg_right hyp (Int.natCast_nonneg _)
  omega

end Bounds

namespace FinNet

variable {Λ : Type} (X : FinNet Λ)

/-- Fire the transitions `w` in order from `m`; `none` if one is not enabled. -/
def runB : List X.N.T → X.N.Marking → Option X.N.Marking
  | [], m => some m
  | t :: w, m =>
    if X.Ps.all (fun p => decide (X.N.pre t p ≤ m p)) = true
    then runB w (X.N.fire t m) else none

theorem reach_of_runB : ∀ {w : List X.N.T} {m₁ m : X.N.Marking},
    X.runB w m₁ = some m → RReach X.N.MStep m₁ m
  | [], m₁, m, h => by
    simp only [runB, Option.some.injEq] at h
    subst h; exact .refl
  | t :: w, m₁, m, h => by
    simp only [runB] at h
    split at h
    · rename_i he
      have hen : X.N.Enabled t m₁ := fun p => by
        simp only [List.all_eq_true, decide_eq_true_eq] at he
        exact he p (X.hPs p)
      exact rreach_trans (RReach.refl.step (a := X.N.label t) ⟨t, hen, rfl, rfl, rfl⟩)
        (reach_of_runB h)
    · cases h

/-! ### Witnesses are data

A witness the tool hands back (a firing sequence, the marking it reaches, a
counterexample or deadlock marking) is a `structure` in `Type`, not an `∃`:
its fields can be computed and read back.  The `∃` statements are corollaries
(`Witness.exists`), so a pure property claim stays in `Prop`. -/

/-- A firing sequence from the initial marking and the marking it reaches. -/
structure Run where
  trace : List X.N.T
  marking : X.N.Marking
  runs : X.runB trace X.m0 = some marking

/-- The marking a run reaches is reachable. -/
theorem Run.reachable {X : FinNet Λ} (r : X.Run) : RReach X.N.MStep X.m0 r.marking :=
  X.reach_of_runB r.runs

/-- A run whose final marking passes the Boolean test `q`: a counterexample
(when `q` says "violates") or a reachability witness (when `q` says "matches"). -/
structure Witness (q : X.N.Marking → Bool) extends X.Run where
  holds : q marking = true

/-- The marking reached by `w` from the initial marking passes the test `q`. -/
def witnessB (w : List X.N.T) (q : X.N.Marking → Bool) : Bool :=
  match X.runB w X.m0 with
  | some m => q m
  | none => false

/-- **A concrete firing sequence is a witness**, built from a `decide`-checked
Bool: the trace and the marking stay readable. -/
def Witness.ofCheck {X : FinNet Λ} {q : X.N.Marking → Bool} (w : List X.N.T)
    (h : X.witnessB w q = true) : X.Witness q :=
  match e : X.runB w X.m0, h with
  | some m, h => ⟨⟨w, m, e⟩, by simpa only [witnessB, e] using h⟩
  | none, h => by simp only [witnessB, e] at h; cases h

/-- The witnessed marking is reachable and passes `q`, as a subtype. -/
def Witness.toSubtype {X : FinNet Λ} {q : X.N.Marking → Bool} (W : X.Witness q) :
    { m : X.N.Marking // RReach X.N.MStep X.m0 m ∧ q m = true } :=
  ⟨W.marking, W.reachable, W.holds⟩

/-- The `Prop` corollary: some reachable marking passes `q`. -/
theorem Witness.exists {X : FinNet Λ} {q : X.N.Marking → Bool} (W : X.Witness q) :
    ∃ m, RReach X.N.MStep X.m0 m ∧ q m = true :=
  ⟨W.marking, W.reachable, W.holds⟩

theorem exists_reach_of_witnessB {w : List X.N.T} {q : X.N.Marking → Bool}
    (h : X.witnessB w q = true) : ∃ m, RReach X.N.MStep X.m0 m ∧ q m = true :=
  (Witness.ofCheck w h).exists

/-- No transition is enabled at `m`. -/
def deadlockedB (m : X.N.Marking) : Bool :=
  X.Ts.all fun t => !(X.Ps.all fun p => decide (X.N.pre t p ≤ m p))

theorem not_enabled_of_deadlockedB {m : X.N.Marking} (h : X.deadlockedB m = true) :
    ∀ t, ¬ X.N.Enabled t m := by
  intro t he
  simp only [deadlockedB, List.all_eq_true] at h
  have h1 := h t (X.hTs t)
  have hall : X.Ps.all (fun p => decide (X.N.pre t p ≤ m p)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact fun p _ => he p
  rw [hall] at h1
  cases h1

/-- The marking a run reaches, as black tokens: the token-level (Σ) view of
the witness, whose counts are the marking (`Run.count_tokens`). -/
def Run.tokens {X : FinNet Λ} (r : X.Run) : X.N.TMarking X.N.black :=
  X.N.blackTokens X.Ps r.marking

theorem Run.count_tokens {X : FinNet Λ} [DecidableEq X.N.P] (r : X.Run) (hnd : X.Ps.Nodup) :
    X.N.count r.tokens = r.marking :=
  X.N.count_blackTokens_eq X.Ps hnd X.hPs r.marking

/-- A reachable deadlock, as data: the trace, the dead marking, and the proof
that no transition is enabled there. -/
def Witness.deadlock {X : FinNet Λ} (W : X.Witness X.deadlockedB) :
    { m : X.N.Marking // RReach X.N.MStep X.m0 m ∧ ∀ t, ¬ X.N.Enabled t m } :=
  ⟨W.marking, W.reachable, X.not_enabled_of_deadlockedB W.holds⟩

end FinNet

end Pflow
