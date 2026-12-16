import PflowLean.Core.Certify

/-!
# Core: read arcs, inhibitor arcs and capacities

Core Lean 4 only (no mathlib, no Std/Batteries).

`ANet` is a labelled net (`LNet`, `Core/Net.lean`) with three more kinds of
constraint, each a weight per transition and place (a capacity per place):

* a **read arc** (test arc; in pflow.xyz a transition→place arc with
  `inhibitTransition: true`) of weight `w`: the transition is enabled only when
  `p` holds at least `w` tokens, and firing leaves `p` alone;
* an **inhibitor arc** (a place→transition arc with `inhibitTransition: true`)
  of weight `w > 0`: the transition is enabled only when `p` holds fewer than
  `w` tokens (`w = 1`: `p` is empty).  Weight `0` means no arc;
* a **capacity** `c > 0` on `p`: a transition that produces into `p` is enabled
  only when the marking it reaches holds at most `c` there
  (`m p - pre t p + post t p ≤ c`).  Capacity `0` means none.

These are go-pflow's rules (`reachability.Graph.isEnabled`), which the
pflow.xyz engine and its JS simulator share.  Firing is `LNet.fire`: consume
`pre`, produce `post`.  None of the three moves a token, so none appears in the
incidence matrix: `A.toNet Ts` is the underlying `LNet`'s.

## What is here

* `ANet.gStep_toLNet` / `ANet.reach_toLNet`: the extra arcs only **restrict**
  enabling and leave the firing delta unchanged, so every step of an `ANet` is
  a step of its `LNet`, and every reachable marking of the `ANet` is reachable
  in the `LNet`.
* **`ANet.wsum_reach`: a P-invariant `y` (`y·C = 0`) is conserved on every
  reachable marking of the `ANet`.**  So are its bounds (`ANet.reach_wsum_le`,
  `ANet.reach_le_of_invariant`).  This is what lets the `pflow_lean` tool
  certify invariants of nets with read and inhibitor arcs with no enumeration.
* `ANet.reach_le_cap`: a capacity bounds its place on every reachable marking,
  when the initial marking respects it.
* `ANet.ofLNet` / `ANet.gStep_ofLNet`: an `LNet` is an `ANet` with no extra
  arcs, with the same steps.
* `FinANet`: the finite presented form (`FinNet` for `ANet`), whose
  enumeration (`closed`, `forall_reach`, `deadlock_free`) and firing-sequence
  witnesses (`runB`, `Witness`, `deadlockedB`) decide the **extended**
  enabling rule (`ANet.enabledB`), so they stay sound for these nets.  The
  names match `FinNet`'s, so a certificate file reads the same for both.
-/

namespace Pflow

variable {Λ : Type}

/-- A labelled net with read arcs, weighted inhibitor arcs and capacities.
`rd t p`: read-arc weight (0 for none); `inh t p`: inhibitor weight (0 for
none); `cap p`: capacity (0 for none). -/
structure ANet (Λ : Type) extends LNet Λ where
  rd : T → P → Nat
  inh : T → P → Nat
  cap : P → Nat

/-- An `LNet` as an `ANet` with no read arcs, inhibitors or capacities. -/
def ANet.ofLNet (N : LNet Λ) : ANet Λ :=
  { toLNet := N, rd := fun _ _ => 0, inh := fun _ _ => 0, cap := fun _ => 0 }

namespace ANet

variable (A : ANet Λ)

/-- The enabling condition at one place: enough tokens for the input arcs and
the read arc, fewer than the inhibitor's weight, and room under the capacity. -/
abbrev EnabledAt (t : A.T) (m : A.Marking) (p : A.P) : Prop :=
  A.pre t p ≤ m p ∧ A.rd t p ≤ m p ∧ (A.inh t p = 0 ∨ m p < A.inh t p) ∧
    (A.cap p = 0 ∨ A.post t p = 0 ∨ m p - A.pre t p + A.post t p ≤ A.cap p)

/-- Enabling: the condition holds at every place. -/
def Enabled (t : A.T) (m : A.Marking) : Prop := ∀ p, A.EnabledAt t m p

/-- Enabling, decided on a list of places. -/
def enabledB (Ps : List A.P) (t : A.T) (m : A.Marking) : Bool :=
  Ps.all fun p => decide (A.EnabledAt t m p)

theorem enabledB_iff {Ps : List A.P} (hPs : ∀ p, p ∈ Ps) (t : A.T) (m : A.Marking) :
    A.enabledB Ps t m = true ↔ A.Enabled t m := by
  simp only [enabledB, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h p => h p (hPs p), fun h p _ => h p⟩

/-- A guarded step: some transition with this label is enabled (all arc kinds),
its guard is true, and it fires. -/
def GStep (g : A.Guard) (m : A.Marking) (a : Λ) (m' : A.Marking) : Prop :=
  ∃ t, A.Enabled t m ∧ g t m = true ∧ A.label t = a ∧ m' = A.fire t m

/-- The unguarded step. -/
abbrev MStep := A.GStep fun _ _ => true

variable {A}

/-- **The extra arcs only restrict enabling.** -/
theorem Enabled.toLNet {t : A.T} {m : A.Marking} (h : A.Enabled t m) :
    A.toLNet.Enabled t m :=
  fun p => (h p).1

variable (A)

/-- Every step of an `ANet` is a step of its `LNet`, with the same firing delta. -/
theorem gStep_toLNet (g : A.Guard) {m : A.Marking} {a : Λ} {m' : A.Marking}
    (h : A.GStep g m a m') : A.toLNet.GStep g m a m' :=
  let ⟨t, he, hg, hl, hf⟩ := h
  ⟨t, he.toLNet, hg, hl, hf⟩

theorem _root_.Pflow.RReach.mono {S : Type} {s s' : S → Λ → S → Prop}
    (h : ∀ x a y, s x a y → s' x a y) {x₀ x : S} (hr : RReach s x₀ x) : RReach s' x₀ x := by
  induction hr with
  | refl => exact .refl
  | step _ hs ih => exact ih.step (h _ _ _ hs)

/-- Every marking reachable in the `ANet` is reachable in its `LNet`. -/
theorem reach_toLNet (g : A.Guard) {m₀ m : A.Marking} (hm : RReach (A.GStep g) m₀ m) :
    RReach (A.toLNet.GStep g) m₀ m :=
  hm.mono fun _ _ _ => A.gStep_toLNet g

/-- **P-invariants are conserved on a net with read arcs, inhibitor arcs and
capacities.**  `y·C = 0` (over the `LNet`'s columns, to which the extra arcs
contribute nothing) makes `y·m` the same at every reachable marking. -/
theorem wsum_reach (g : A.Guard) (L : List A.P) (y : A.P → Int)
    (Ts : List A.T) (hTs : ∀ t, t ∈ Ts) (hinv : IsInvariant L (A.toNet Ts) y)
    {m₀ m : A.Marking} (hm : RReach (A.GStep g) m₀ m) :
    A.wsum L y m = A.wsum L y m₀ :=
  A.toLNet.wsum_reach g L y Ts hTs hinv (A.reach_toLNet g hm)

/-- A P-invariant dominating `c` bounds `c·m` on every reachable marking. -/
theorem reach_wsum_le (g : A.Guard) (L : List A.P) (y c : A.P → Int)
    (Ts : List A.T) (hTs : ∀ t, t ∈ Ts) (hinv : IsInvariant L (A.toNet Ts) y)
    (hd : ∀ p, p ∈ L → c p ≤ y p) {m₀ : A.Marking} {K : Int}
    (hinit : A.wsum L y m₀ ≤ K) {m : A.Marking} (hm : RReach (A.GStep g) m₀ m) :
    A.wsum L c m ≤ K :=
  A.toLNet.reach_wsum_le g L y c Ts hTs hinv hd hinit (A.reach_toLNet g hm)

/-- A semi-positive P-invariant with `y p ≥ 1` bounds the place `p`. -/
theorem reach_le_of_invariant (g : A.Guard) (L : List A.P) (y : A.P → Int)
    (Ts : List A.T) (hTs : ∀ t, t ∈ Ts) (hinv : IsInvariant L (A.toNet Ts) y)
    (p : A.P) (hp : p ∈ L) (hy : ∀ q, q ∈ L → 0 ≤ y q) (hyp : 1 ≤ y p)
    {m₀ : A.Marking} {K : Int} (hinit : A.wsum L y m₀ ≤ K)
    {m : A.Marking} (hm : RReach (A.GStep g) m₀ m) : (m p : Int) ≤ K :=
  A.toLNet.reach_le_of_invariant g L y Ts hTs hinv p hp hy hyp hinit (A.reach_toLNet g hm)

/-- **A capacity bounds its place** on every reachable marking, when the
initial marking respects it. -/
theorem reach_le_cap (g : A.Guard) (p : A.P) (hc : A.cap p ≠ 0) {m₀ m : A.Marking}
    (h0 : m₀ p ≤ A.cap p) (hm : RReach (A.GStep g) m₀ m) : m p ≤ A.cap p := by
  induction hm with
  | refl => exact h0
  | step _ hs ih =>
    obtain ⟨t, he, -, -, rfl⟩ := hs
    obtain ⟨hpre, -, -, hcap⟩ := he p
    show _ - A.pre t p + A.post t p ≤ A.cap p
    rcases hcap with h | h | h
    · exact absurd h hc
    · rw [h]; omega
    · exact h

/-- An `LNet` and the `ANet` with no extra arcs have the same steps. -/
theorem gStep_ofLNet (N : LNet Λ) (g : N.Guard) : (ANet.ofLNet N).GStep g = N.GStep g := by
  funext m a m'
  apply propext
  constructor
  · exact (ANet.ofLNet N).gStep_toLNet g
  · rintro ⟨t, he, hg, hl, hf⟩
    refine ⟨t, fun p => ⟨he p, Nat.zero_le _, Or.inl rfl, Or.inl rfl⟩, hg, hl, hf⟩

/-! ## Finite successor lists -/

/-- The guarded net's successors: the extended enabling rule, decided on the
place list. -/
def next (g : A.Guard) (Ts : List A.T) (Ps : List A.P) (m : A.Marking) :
    List (Λ × A.Marking) :=
  (Ts.filter fun t => A.enabledB Ps t m && g t m).map fun t => (A.label t, A.fire t m)

theorem gStep_iff_next (g : A.Guard) {Ts : List A.T} {Ps : List A.P}
    (hTs : ∀ t, t ∈ Ts) (hPs : ∀ p, p ∈ Ps) (m : A.Marking) (a : Λ) (m' : A.Marking) :
    A.GStep g m a m' ↔ (a, m') ∈ A.next g Ts Ps m := by
  simp only [next, List.mem_map, List.mem_filter, Bool.and_eq_true, Prod.mk.injEq]
  constructor
  · rintro ⟨t, he, hg, rfl, rfl⟩
    exact ⟨t, ⟨hTs t, (A.enabledB_iff hPs t m).mpr he, hg⟩, rfl, rfl⟩
  · rintro ⟨t, ⟨-, he, hg⟩, rfl, rfl⟩
    exact ⟨t, (A.enabledB_iff hPs t m).mp he, hg, rfl, rfl⟩

theorem gStep_eq_next (g : A.Guard) {Ts : List A.T} {Ps : List A.P}
    (hTs : ∀ t, t ∈ Ts) (hPs : ∀ p, p ∈ Ps) :
    A.GStep g = Next (A.next g Ts Ps) :=
  funext fun m => funext fun a => funext fun m' => propext (A.gStep_iff_next g hTs hPs m a m')

end ANet

/-! ## Finite presented nets with read arcs, inhibitors and capacities -/

/-- `FinNet` for an `ANet`: complete lists of places and transitions, an
initial marking and a fuel bound for `explore`. -/
structure FinANet (Λ : Type) where
  N : ANet Λ
  Ps : List N.P
  Ts : List N.T
  hPs : ∀ p, p ∈ Ps
  hTs : ∀ t, t ∈ Ts
  m0 : N.Marking
  fuel : Nat

namespace FinANet

variable {Λ : Type} (X : FinANet Λ)

/-- Equality of markings, decided on the place list. -/
@[reducible] def decEq : DecidableEq X.N.Marking := X.N.markingDecEq X.Ps X.hPs

/-- The unguarded successor list, under the extended enabling rule. -/
def next : X.N.Marking → List (Λ × X.N.Marking) := X.N.next (fun _ _ => true) X.Ts X.Ps

/-- Successor markings. -/
def succ (m : X.N.Marking) : List X.N.Marking := (X.next m).map Prod.snd

/-- The explored markings. -/
def reach : List X.N.Marking :=
  @explore _ X.decEq X.succ X.fuel [X.m0] [X.m0]

/-- The explored list is closed under firing (evaluated by `decide`). -/
def closed : Bool := @closedB _ _ X.decEq X.next X.reach

theorem mstep_eq : X.N.MStep = Next X.next :=
  X.N.gStep_eq_next (fun _ _ => true) X.hTs X.hPs

/-- **Soundness:** every explored marking is reachable (no hypothesis). -/
theorem reachable_of_mem {m : X.N.Marking} (h : m ∈ X.reach) : RReach X.N.MStep X.m0 m := by
  refine @explore_sound _ X.decEq X.succ (RReach X.N.MStep X.m0) ?_ X.fuel _ _ ?_ ?_ m h
  · intro x hx y hy
    obtain ⟨⟨a, y'⟩, hy', rfl⟩ := List.mem_map.mp hy
    exact hx.step (a := a) (by rw [X.mstep_eq]; exact hy')
  · intro x hx; rw [List.mem_singleton.mp hx]; exact .refl
  · intro x hx; rw [List.mem_singleton.mp hx]; exact .refl

theorem m0_mem_reach : X.m0 ∈ X.reach := by
  unfold reach
  exact @explore_mono _ X.decEq X.succ X.m0 X.fuel _ _ List.mem_cons_self

/-- **Completeness:** a closed explored list contains every reachable marking. -/
theorem mem_of_reachable (hc : X.closed = true) {m : X.N.Marking}
    (h : RReach X.N.MStep X.m0 m) : m ∈ X.reach := by
  rw [X.mstep_eq] at h
  exact @covers_of_closed _ _ X.decEq X.next X.reach X.m0 X.m0_mem_reach hc m h

/-- **The explored list is exactly the reachable set**, once closed. -/
theorem reach_iff (hc : X.closed = true) (m : X.N.Marking) :
    RReach X.N.MStep X.m0 m ↔ m ∈ X.reach :=
  ⟨X.mem_of_reachable hc, X.reachable_of_mem⟩

/-- A Bool check over the explored list is a theorem about every reachable
marking. -/
theorem forall_reach (hc : X.closed = true) {q : X.N.Marking → Bool}
    (h : X.reach.all q = true) : ∀ m, RReach X.N.MStep X.m0 m → q m = true :=
  fun m hm => List.all_eq_true.mp h m (X.mem_of_reachable hc hm)

/-- Some transition is enabled at every explored marking. -/
def deadlockFreeB : Bool :=
  X.reach.all fun m => X.Ts.any fun t => X.N.enabledB X.Ps t m

/-- **No reachable deadlock**, under the extended enabling rule. -/
theorem deadlock_free (hc : X.closed = true) (h : X.deadlockFreeB = true) :
    ∀ m, RReach X.N.MStep X.m0 m → ∃ t, X.N.Enabled t m := by
  intro m hm
  have := X.forall_reach hc h m hm
  simp only [List.any_eq_true] at this
  obtain ⟨t, -, ht⟩ := this
  exact ⟨t, (X.N.enabledB_iff X.hPs t m).mp ht⟩

/-! ### Firing-sequence witnesses -/

/-- Fire the transitions `w` in order from `m`; `none` if one is not enabled
(under the extended rule). -/
def runB : List X.N.T → X.N.Marking → Option X.N.Marking
  | [], m => some m
  | t :: w, m => if X.N.enabledB X.Ps t m = true then runB w (X.N.fire t m) else none

theorem reach_of_runB : ∀ {w : List X.N.T} {m₁ m : X.N.Marking},
    X.runB w m₁ = some m → RReach X.N.MStep m₁ m
  | [], m₁, m, h => by
    simp only [runB, Option.some.injEq] at h
    subst h; exact .refl
  | t :: w, m₁, m, h => by
    simp only [runB] at h
    split at h
    · rename_i he
      have hen : X.N.Enabled t m₁ := (X.N.enabledB_iff X.hPs t m₁).mp he
      exact FinNet.rreach_trans (RReach.refl.step (a := X.N.label t) ⟨t, hen, rfl, rfl, rfl⟩)
        (reach_of_runB h)
    · cases h

/-- A firing sequence from the initial marking and the marking it reaches. -/
structure Run where
  trace : List X.N.T
  marking : X.N.Marking
  runs : X.runB trace X.m0 = some marking

theorem Run.reachable {X : FinANet Λ} (r : X.Run) : RReach X.N.MStep X.m0 r.marking :=
  X.reach_of_runB r.runs

/-- A run whose final marking passes the Boolean test `q`. -/
structure Witness (q : X.N.Marking → Bool) extends X.Run where
  holds : q marking = true

/-- The marking reached by `w` from the initial marking passes the test `q`. -/
def witnessB (w : List X.N.T) (q : X.N.Marking → Bool) : Bool :=
  match X.runB w X.m0 with
  | some m => q m
  | none => false

/-- **A concrete firing sequence is a witness**, built from a `decide`-checked
Bool: the trace and the marking stay readable. -/
def Witness.ofCheck {X : FinANet Λ} {q : X.N.Marking → Bool} (w : List X.N.T)
    (h : X.witnessB w q = true) : X.Witness q :=
  match e : X.runB w X.m0, h with
  | some m, h => ⟨⟨w, m, e⟩, by simpa only [witnessB, e] using h⟩
  | none, h => by simp only [witnessB, e] at h; cases h

def Witness.toSubtype {X : FinANet Λ} {q : X.N.Marking → Bool} (W : X.Witness q) :
    { m : X.N.Marking // RReach X.N.MStep X.m0 m ∧ q m = true } :=
  ⟨W.marking, W.reachable, W.holds⟩

theorem Witness.exists {X : FinANet Λ} {q : X.N.Marking → Bool} (W : X.Witness q) :
    ∃ m, RReach X.N.MStep X.m0 m ∧ q m = true :=
  ⟨W.marking, W.reachable, W.holds⟩

/-- No transition is enabled at `m` (under the extended rule). -/
def deadlockedB (m : X.N.Marking) : Bool :=
  X.Ts.all fun t => !X.N.enabledB X.Ps t m

theorem not_enabled_of_deadlockedB {m : X.N.Marking} (h : X.deadlockedB m = true) :
    ∀ t, ¬ X.N.Enabled t m := by
  intro t he
  simp only [deadlockedB, List.all_eq_true] at h
  have h1 := h t (X.hTs t)
  rw [(X.N.enabledB_iff X.hPs t m).mpr he] at h1
  cases h1

/-- A reachable deadlock, as data. -/
def Witness.deadlock {X : FinANet Λ} (W : X.Witness X.deadlockedB) :
    { m : X.N.Marking // RReach X.N.MStep X.m0 m ∧ ∀ t, ¬ X.N.Enabled t m } :=
  ⟨W.marking, W.reachable, X.not_enabled_of_deadlockedB W.holds⟩

end FinANet

end Pflow
