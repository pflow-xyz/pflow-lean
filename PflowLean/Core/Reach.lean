import PflowLean.Core.Net

/-!
# Core: reachability, P-invariant conservation, finite successor lists

Core Lean 4 only (no mathlib, no Std/Batteries).

* `RReach`: reachability in any labelled transition system.
* `LNet.GStep` / `LNet.MStep`: the (optionally guarded) step relation of a net.
* `LNet.wsum_reach`: **a P-invariant `y` (`y·C = 0`, `IsInvariant`) is
  conserved on every reachable marking.**  The theorem the `pflow_lean` tool's
  invariant certificates rest on.
* `closedB` / `covers_of_closed`: a list of markings that is closed under the
  successor function and contains the start covers every reachable marking;
  this is the decision procedure for finite reachability.
* `LNet.next`: a net's successors as a list, computed on complete lists of
  its transitions and places (`LNet.gStep_eq_next`).
-/

namespace Pflow

universe u

variable {Λ : Type}

section LTS

variable {S : Type u}

/-- Reachability in an arbitrary labelled transition system. -/
inductive RReach (s : S → Λ → S → Prop) (x₀ : S) : S → Prop
  | refl : RReach s x₀ x₀
  | step {x y : S} {a : Λ} : RReach s x₀ x → s x a y → RReach s x₀ y

end LTS

/-- A guard per transition: a Boolean predicate on the marking (the shape of
a CEL guard over the state). -/
abbrev LNet.Guard (N : LNet Λ) := N.T → N.Marking → Bool

/-- A guarded step: some transition with this label is arc-enabled, its guard
is true, and it fires. -/
def LNet.GStep (N : LNet Λ) (g : N.Guard) (m : N.Marking) (a : Λ) (m' : N.Marking) :
    Prop :=
  ∃ t, N.Enabled t m ∧ g t m = true ∧ N.label t = a ∧ m' = N.fire t m

/-- The unguarded step (every guard `true`): layer 2's `Conf.Step` on a fixed net. -/
abbrev LNet.MStep (N : LNet Λ) := N.GStep fun _ _ => true

/-! ## P-invariants -/

/-- The weighted sum `Σ_{p ∈ L} y p * m p`. -/
def LNet.wsum (N : LNet Λ) (L : List N.P) (y : N.P → Int) (m : N.Marking) : Int :=
  sumOver L fun p => y p * (m p : Int)

/-- Firing an enabled transition adds its incidence column to the weighted sum. -/
theorem LNet.wsum_fire (N : LNet Λ) (L : List N.P) (y : N.P → Int) {t : N.T}
    {m : N.Marking} (he : N.Enabled t m) :
    N.wsum L y (N.fire t m) =
      N.wsum L y m + sumOver L fun p => y p * ((N.post t p : Int) - N.pre t p) := by
  unfold LNet.wsum
  rw [← sumOver_add]
  apply sumOver_congr
  intro p
  have := he p
  show y p * ((m p - N.pre t p + N.post t p : Nat) : Int) = _
  rw [← Int.mul_add]
  congr 1
  omega

/-- **P-invariants are conserved on the net.**  If `y` is a P-invariant of the
net (`IsInvariant`, layer 1's `InvariantLift`, over a complete list `Ts` of
transitions), its weighted sum is the same at every reachable marking. -/
theorem LNet.wsum_reach (N : LNet Λ) (g : N.Guard) (L : List N.P) (y : N.P → Int)
    (Ts : List N.T) (hTs : ∀ t, t ∈ Ts) (hinv : IsInvariant L (N.toNet Ts) y)
    {m₀ m : N.Marking} (hm : RReach (N.GStep g) m₀ m) :
    N.wsum L y m = N.wsum L y m₀ := by
  induction hm with
  | refl => rfl
  | step _ hs ih =>
    obtain ⟨t, he, -, -, rfl⟩ := hs
    rw [N.wsum_fire L y he, ih]
    have := hinv ⟨fun p => (N.pre t p : Int), fun p => (N.post t p : Int)⟩
      (List.mem_map.mpr ⟨t, hTs t, rfl⟩)
    simp only [Trans.col] at this
    rw [this, Int.add_zero]

/-! ## Finite successor lists -/

/-- The transition relation given by a successor list. -/
def Next {S : Type} (next : S → List (Λ × S)) : S → Λ → S → Prop :=
  fun x a y => (a, y) ∈ next x

/-! ### Checking the cover -/

/-- The list is closed under the successor function. -/
def closedB {S : Type} [DecidableEq S] (next : S → List (Λ × S)) (l : List S) : Bool :=
  l.all fun x => (next x).all fun p => decide (p.2 ∈ l)

/-- A closed list containing the start covers every reachable state. -/
theorem covers_of_closed {S : Type} [DecidableEq S] {next : S → List (Λ × S)} {l : List S}
    {x₀ : S} (h0 : x₀ ∈ l) (hc : closedB next l = true) :
    ∀ x, RReach (Next next) x₀ x → x ∈ l := by
  intro x hx
  induction hx with
  | refl => exact h0
  | step _ hs ih =>
    simp only [closedB, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc _ ih _ hs

/-! ### Nets as finite successor lists -/

/-- Equality of markings, decided on a complete list of places. -/
def LNet.markingDecEq (N : LNet Λ) (Ps : List N.P) (hPs : ∀ p, p ∈ Ps) :
    DecidableEq N.Marking := fun m m' =>
  if h : ∀ p, p ∈ Ps → m p = m' p then isTrue (funext fun p => h p (hPs p))
  else isFalse fun e => h fun _ _ => e ▸ rfl

/-- The guarded net's successors: enabledness checked on the place list. -/
def LNet.next (N : LNet Λ) (g : N.Guard) (Ts : List N.T) (Ps : List N.P)
    (m : N.Marking) : List (Λ × N.Marking) :=
  (Ts.filter fun t => decide (∀ p, p ∈ Ps → N.pre t p ≤ m p) && g t m).map
    fun t => (N.label t, N.fire t m)

theorem LNet.gStep_iff_next (N : LNet Λ) (g : N.Guard) {Ts : List N.T} {Ps : List N.P}
    (hTs : ∀ t, t ∈ Ts) (hPs : ∀ p, p ∈ Ps) (m : N.Marking) (a : Λ) (m' : N.Marking) :
    N.GStep g m a m' ↔ (a, m') ∈ N.next g Ts Ps m := by
  simp only [LNet.next, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨t, he, hg, rfl, rfl⟩
    exact ⟨t, ⟨hTs t, fun p _ => he p, hg⟩, rfl, rfl⟩
  · rintro ⟨t, ⟨-, he, hg⟩, rfl, rfl⟩
    exact ⟨t, fun p => he p (hPs p), hg, rfl, rfl⟩

theorem LNet.gStep_eq_next (N : LNet Λ) (g : N.Guard) {Ts : List N.T} {Ps : List N.P}
    (hTs : ∀ t, t ∈ Ts) (hPs : ∀ p, p ∈ Ps) :
    N.GStep g = Next (N.next g Ts Ps) :=
  funext fun m => funext fun a => funext fun m' => propext (N.gStep_iff_next g hTs hPs m a m')

end Pflow
