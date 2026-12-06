import PflowLeanVerify.PetriNet.Invariant
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Composition of nets: event links, read arcs, place fusion

Generic, independent of any example. This is the Lean reading of how a pflow
bundle is flattened (go-pflow `metamodel.Bundle.Flatten`): parts joined by
typed links between their ports.

* **Event links** fuse transitions (a rendezvous). `sync N π` is the
  synchronous product of a family of nets `N o`, `o : ι`: its transitions are
  an arbitrary type `T`, and `π o t : Option (N o).T` says which transition of
  part `o` (if any) takes part in `t`. A fused transition sums its members' arcs
  and is enabled only when every member is (`sync_enabled_iff`). A partial
  matching of `T₁` and `T₂` is the case `T = matched pairs ⊕ unmatched₁ ⊕
  unmatched₂`, with unmatched transitions local to their part.
* **Read arcs** (guard links, lower bound): `withReads N r` adds the self-loop
  `pre = post = r t p`. Inhibitor arcs (upper bound) are **not expressible** in
  Core's P/T `LNet` and are left out.
* **Place fusion** (token and data links): `fuse N f` along any map
  `f : N.P → Q`. A fused place `q` carries the sum of the arcs of its members
  `f⁻¹ q`, and a marking is pushed forward by summing (`push`), so the fused
  place's initial marking is the sum of its members'. A quotient of `P₁ ⊕ P₂` by
  a relation is the case `Q = Quot r`, `f = Quot.mk r`.
* `compose N π f r = withReads (fuse (sync N π) f) r`: the flattened bundle.

## What composition preserves

* **P-invariants.** `compose_isPInvariantOn`: if `ŷ : Q → ℤ`, pulled back along
  `f` to each part, is a P-invariant of that part, then `ŷ` is a P-invariant of
  the composite, so it is conserved on the composite's reachable markings. Per
  link kind: event links always preserve part invariants, because a fused
  transition's effect on part `o`'s places is exactly part `o`'s transition's
  effect (`sync_isPInvariant`, `sync_isPInvariantOn_lift`); read arcs always do
  (`withReads_isPInvariantOn_iff`); place fusion preserves `Y` when `Y` gives
  equal weights to places that are fused (`fuse_isPInvariant_extend`: `Y`
  factors through `f`), e.g. `y₁ + y₂` when the fused port places carry equal
  weights in `y₁` and `y₂`.
* **Behaviour, for event and guard links.** A composite firing sequence
  projects to a firing sequence of every part (`sync_fireSeq_proj`,
  `withReads_fireSeq`, `reachable_proj`), so every safety property of a part
  holds of the composite's projection (`safety_proj`).
* **Behaviour, for place fusion: not in general.** `FusionCounterexample` below: two
  closed parts, one place of each fused, and the composite reaches a marking
  whose projection to part 2 part 2 cannot reach, breaking part 2's own
  P-invariant. Fusion lets a part use (or lose) tokens of a place it shares, so
  it *adds* behaviour relative to the closed part. What does hold:
  - the unfused product embeds in the fused one (`fuse_fireSeq_push`);
  - every composite run projects to a run of the **open** part `openPart N f o`,
    which is part `o` plus environment transitions that may add or remove tokens
    on its port places, the places fused with something else
    (`fuse_sync_fireSeq_openPart`). So go-pflow's "composition refines" holds for
    token links relative to open ports, and holds outright for a part with no
    fused places (`reachable_proj_of_noPort`).
-/

namespace Pflow
namespace LNet

open Finset

/-! ## Changing the support of a P-invariant -/

section Support

variable {Λ : Type} {N : LNet Λ}

theorem IsPInvariantOn.congr {S : Finset N.P} {y z : N.P → ℤ} (h : N.IsPInvariantOn S y)
    (hyz : ∀ p ∈ S, y p = z p) : N.IsPInvariantOn S z := by
  intro t
  rw [← h t]
  exact sum_congr rfl fun p hp => by rw [hyz p hp]

/-- Enlarge the support by places of weight zero. -/
theorem IsPInvariantOn.mono {S S' : Finset N.P} {y : N.P → ℤ} (h : N.IsPInvariantOn S y)
    (hS : S ⊆ S') (hz : ∀ p ∈ S', p ∉ S → y p = 0) : N.IsPInvariantOn S' y := by
  intro t
  rw [← h t]
  exact (sum_subset hS fun p hp hn => by simp [hz p hp hn]).symm

/-- Shrink the support, dropping places of weight zero. -/
theorem IsPInvariantOn.anti {S S' : Finset N.P} {y : N.P → ℤ} (h : N.IsPInvariantOn S' y)
    (hS : S ⊆ S') (hz : ∀ p ∈ S', p ∉ S → y p = 0) : N.IsPInvariantOn S y := by
  intro t
  rw [← h t]
  exact sum_subset hS fun p hp hn => by simp [hz p hp hn]

theorem isPInvariantOn_zero (S : Finset N.P) : N.IsPInvariantOn S 0 := fun t => by simp

theorem IsPInvariantOn.add {S : Finset N.P} {y z : N.P → ℤ} (hy : N.IsPInvariantOn S y)
    (hz : N.IsPInvariantOn S z) : N.IsPInvariantOn S (y + z) := by
  intro t
  simp only [Pi.add_apply, add_mul, sum_add_distrib, hy t, hz t, add_zero]

end Support

/-! ## Event links: the synchronous product -/

section Sync

variable {ι : Type} {Λ : ι → Type} (N : (o : ι) → LNet (Λ o)) {T : Type}
  (π : (o : ι) → T → Option (N o).T)

/-- **Event links.** The synchronous product of the family `N`: places are the
disjoint union `Σ o, (N o).P`; a transition `t : T` involves the transition
`π o t` of each part `o` (none if `π o t = none`), and its arcs are the sum of
its members' arcs. -/
abbrev sync : LNet T where
  P := Σ o, (N o).P
  T := T
  pre t p := (π p.1 t).elim 0 fun u => (N p.1).pre u p.2
  post t p := (π p.1 t).elim 0 fun u => (N p.1).post u p.2
  label := id

/-- Projection of a marking of the disjoint union to part `o` (a restriction). -/
def proj (o : ι) (m : (Σ o, (N o).P) → ℕ) : (N o).Marking := fun x => m ⟨o, x⟩

variable {N π}

@[simp] theorem proj_apply (o : ι) (m : (Σ o, (N o).P) → ℕ) (x : (N o).P) :
    proj N o m x = m ⟨o, x⟩ := rfl

theorem sync_delta_some {t : T} {o : ι} {u : (N o).T} (h : π o t = some u) (x : (N o).P) :
    (sync N π).delta t ⟨o, x⟩ = (N o).delta u x := by
  simp [delta, h]

theorem sync_delta_none {t : T} {o : ι} (h : π o t = none) (x : (N o).P) :
    (sync N π).delta t ⟨o, x⟩ = 0 := by
  simp [delta, h]

/-- A fused transition is enabled iff each of its members is enabled in its part. -/
theorem sync_enabled_iff {t : T} {m : (sync N π).Marking} :
    (sync N π).Enabled t m ↔ ∀ o u, π o t = some u → (N o).Enabled u (proj N o m) := by
  constructor
  · intro he o u h x
    simpa [h] using he ⟨o, x⟩
  · rintro h ⟨o, x⟩
    cases hu : π o t with
    | none => simp [hu]
    | some u => simpa [hu] using h o u hu x

theorem sync_proj_fire_some {t : T} {o : ι} {u : (N o).T} (h : π o t = some u)
    (m : (sync N π).Marking) :
    proj N o ((sync N π).fire t m) = (N o).fire u (proj N o m) := by
  funext x
  simp [LNet.fire, h]

theorem sync_proj_fire_none {t : T} {o : ι} (h : π o t = none) (m : (sync N π).Marking) :
    proj N o ((sync N π).fire t m) = proj N o m := by
  funext x
  simp [LNet.fire, h]

/-- **Projection.** A firing sequence of the product projects to a firing sequence
of each part: the part fires its members of the composite transitions, in order. -/
theorem sync_fireSeq_proj {σ : List T} {m m' : (sync N π).Marking}
    (h : (sync N π).FireSeq m σ m') (o : ι) :
    (N o).FireSeq (proj N o m) (σ.filterMap (π o)) (proj N o m') := by
  induction h with
  | nil => exact .nil _
  | @cons t m _ σ he _ ih =>
    cases hu : π o t with
    | none =>
      rw [List.filterMap_cons_none hu]
      rwa [sync_proj_fire_none hu] at ih
    | some u =>
      rw [List.filterMap_cons_some hu]
      exact .cons (sync_enabled_iff.mp he o u hu) (by rwa [sync_proj_fire_some hu] at ih)

theorem sync_reachable_proj {m₀ m : (sync N π).Marking} (h : (sync N π).Reachable m₀ m)
    (o : ι) : (N o).Reachable (proj N o m₀) (proj N o m) :=
  let ⟨_, hσ⟩ := h; ⟨_, sync_fireSeq_proj hσ o⟩

/-- **Event links preserve part invariants** (support form, no finiteness): a
P-invariant `y` of part `o`, lifted to the product, is a P-invariant of the
product. No condition on the links: a fused transition's effect on part `o`'s
places is exactly its part-`o` member's effect. -/
theorem sync_isPInvariantOn_lift {o : ι} {S : Finset (N o).P} {y : (N o).P → ℤ}
    (hy : (N o).IsPInvariantOn S y) (Y : (Σ o, (N o).P) → ℤ) (hY : ∀ x ∈ S, Y ⟨o, x⟩ = y x) :
    (sync N π).IsPInvariantOn (S.map (Function.Embedding.sigmaMk o)) Y := by
  intro t
  rw [sum_map]
  cases hu : π o t with
  | none => simp [Function.Embedding.sigmaMk, sync_delta_none hu]
  | some u =>
    rw [← hy u]
    exact sum_congr rfl fun x hx => by
      simp [Function.Embedding.sigmaMk, sync_delta_some hu, hY x hx]

/-- **Event links preserve part invariants** (finite form): if every slice
`x ↦ Y ⟨o, x⟩` of `Y` is a P-invariant of part `o`, then `Y` is a P-invariant of
the product. Taking all slices but one zero gives the lift of a single part's
invariant; taking several gives their sum. -/
theorem sync_isPInvariant [Fintype ι] [∀ o, Fintype (N o).P] {Y : (Σ o, (N o).P) → ℤ}
    (hY : ∀ o, (N o).IsPInvariant fun x => Y ⟨o, x⟩) : (sync N π).IsPInvariant Y := by
  intro t
  show ∑ p : (Σ o, (N o).P), Y p * (sync N π).delta t p = 0
  rw [Fintype.sum_sigma]
  refine sum_eq_zero fun o _ => ?_
  cases hu : π o t with
  | none => simp [sync_delta_none hu]
  | some u => simpa [sync_delta_some hu] using hY o u

end Sync

/-! ## Read arcs (guard links) -/

section Reads

variable {Λ : Type}

/-- **Read arcs.** Add to transition `t` a read arc of weight `r t p` on place
`p`: the self-loop `pre = post = r t p`. It requires `r t p` tokens and consumes
none. -/
abbrev withReads (N : LNet Λ) (r : N.T → N.P → ℕ) : LNet Λ where
  P := N.P
  T := N.T
  pre t p := N.pre t p + r t p
  post t p := N.post t p + r t p
  label := N.label

variable {N : LNet Λ} {r : N.T → N.P → ℕ}

theorem withReads_delta (t : N.T) (p : N.P) : (withReads N r).delta t p = N.delta t p := by
  simp only [delta]
  push_cast
  omega

/-- **Read arcs preserve P-invariants**, in both directions: the incidence is unchanged. -/
theorem withReads_isPInvariantOn_iff {S : Finset N.P} {y : N.P → ℤ} :
    (withReads N r).IsPInvariantOn S y ↔ N.IsPInvariantOn S y := by
  simp only [IsPInvariantOn, withReads_delta]

theorem withReads_enabled {t : N.T} {m : N.Marking} (he : (withReads N r).Enabled t m) :
    N.Enabled t m :=
  fun p => le_trans (Nat.le_add_right _ _) (he p)

theorem withReads_fire {t : N.T} {m : N.Marking} (he : (withReads N r).Enabled t m) :
    (withReads N r).fire t m = N.fire t m := by
  funext p
  have := he p
  simp only [LNet.fire] at *
  omega

/-- **Read arcs remove behaviour**: a firing sequence with read arcs is one without. -/
theorem withReads_fireSeq {σ : List N.T} {m m' : N.Marking}
    (h : (withReads N r).FireSeq m σ m') : N.FireSeq m σ m' := by
  induction σ generalizing m with
  | nil => rw [(fireSeq_nil_iff (N := withReads N r)).mp h]; exact .nil _
  | cons t σ ih =>
    obtain ⟨he, hs⟩ := (fireSeq_cons_iff (N := withReads N r)).mp h
    exact .cons (withReads_enabled he) (ih (by rwa [withReads_fire he] at hs))

theorem withReads_reachable {m₀ m : N.Marking} (h : (withReads N r).Reachable m₀ m) :
    N.Reachable m₀ m :=
  let ⟨_, hσ⟩ := h; ⟨_, withReads_fireSeq hσ⟩

end Reads

/-! ## Reachability refinement for event and guard links -/

section Refine

variable {ι : Type} {Λ : ι → Type} {N : (o : ι) → LNet (Λ o)} {T : Type}
  {π : (o : ι) → T → Option (N o).T} {r : T → (Σ o, (N o).P) → ℕ}

/-- **Composition removes behaviour** (event and guard links): a marking reachable in
the composite projects to a marking reachable in each part, from the projected
initial marking. -/
theorem reachable_proj {m₀ m : (Σ o, (N o).P) → ℕ}
    (h : (withReads (sync N π) r).Reachable m₀ m) (o : ι) :
    (N o).Reachable (proj N o m₀) (proj N o m) :=
  sync_reachable_proj (withReads_reachable h) o

/-- **Safety transfers to the composite.** A set of markings that part `o` never
reaches is never reached by the composite's projection. -/
theorem safety_proj {m₀ m : (Σ o, (N o).P) → ℕ} (o : ι) (Bad : (N o).Marking → Prop)
    (hsafe : ∀ m', (N o).Reachable (proj N o m₀) m' → ¬ Bad m')
    (h : (withReads (sync N π) r).Reachable m₀ m) : ¬ Bad (proj N o m) :=
  hsafe _ (reachable_proj h o)

end Refine

/-! ## Place fusion (token and data links) -/

section Fuse

variable {Λ : Type} (N : LNet Λ) [Fintype N.P] {Q : Type} [DecidableEq Q] (f : N.P → Q)

/-- **Place fusion** along `f`: place `q` of the result is the fusion of the places
`f⁻¹ q`, and its arcs are the sums of theirs. -/
abbrev fuse : LNet Λ where
  P := Q
  T := N.T
  pre t q := ∑ p ∈ univ with f p = q, N.pre t p
  post t q := ∑ p ∈ univ with f p = q, N.post t p
  label := N.label

/-- Push a marking forward along `f`: a fused place holds the sum of its members. -/
def push (m : N.Marking) : Q → ℕ := fun q => ∑ p ∈ univ with f p = q, m p

variable {N f}

theorem fuse_delta (t : N.T) (q : Q) :
    (fuse N f).delta t q = ∑ p ∈ univ with f p = q, N.delta t p := by
  simp [delta, sum_sub_distrib]

theorem fuse_enabled_push {t : N.T} {m : N.Marking} (he : N.Enabled t m) :
    (fuse N f).Enabled t (push N f m) :=
  fun _ => sum_le_sum fun p _ => he p

theorem fuse_fire_push {t : N.T} {m : N.Marking} (he : N.Enabled t m) :
    (fuse N f).fire t (push N f m) = push N f (N.fire t m) := by
  funext q
  apply Nat.cast_injective (R := ℤ)
  rw [fire_cast (fuse_enabled_push he) q, fuse_delta]
  simp only [push, Nat.cast_sum, fire_cast he, sum_add_distrib]

/-- **The unfused net embeds in the fused one**: fusion only adds behaviour. -/
theorem fuse_fireSeq_push {σ : List N.T} {m m' : N.Marking} (h : N.FireSeq m σ m') :
    (fuse N f).FireSeq (push N f m) σ (push N f m') := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (fuse_enabled_push he) (by rwa [fuse_fire_push he])

theorem fuse_reachable_push {m₀ m : N.Marking} (h : N.Reachable m₀ m) :
    (fuse N f).Reachable (push N f m₀) (push N f m) :=
  let ⟨_, hσ⟩ := h; ⟨_, fuse_fireSeq_push hσ⟩

private theorem sum_fiber_mul (ŷ : Q → ℤ) (t : N.T) (q : Q) :
    ŷ q * ∑ p ∈ univ with f p = q, N.delta t p = ∑ p ∈ univ with f p = q, ŷ (f p) * N.delta t p := by
  rw [mul_sum]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

/-- **Place fusion preserves P-invariants whose weights factor through `f`**
(support form): if `ŷ ∘ f` is a P-invariant of `N`, then `ŷ` is one of the fused
net, on the fused places. -/
theorem fuse_isPInvariantOn {ŷ : Q → ℤ} (hy : N.IsPInvariant fun p => ŷ (f p)) :
    (fuse N f).IsPInvariantOn (univ.image f) ŷ := by
  intro t
  simp only [fuse_delta, sum_fiber_mul]
  rw [sum_fiberwise_of_maps_to fun p _ => mem_image_of_mem f (mem_univ p)]
  exact hy t

/-- **Place fusion preserves P-invariants whose weights factor through `f`**
(finite form). -/
theorem fuse_isPInvariant [Fintype Q] {ŷ : Q → ℤ} (hy : N.IsPInvariant fun p => ŷ (f p)) :
    (fuse N f).IsPInvariant ŷ := by
  intro t
  show ∑ q, ŷ q * (fuse N f).delta t q = 0
  simp only [fuse_delta, sum_fiber_mul]
  rw [sum_fiberwise]
  exact hy t

/-- **Equal weights on fused places.** If `Y` is a P-invariant of `N` and gives
equal weights to any two places that `f` fuses (`Function.FactorsThrough Y f`),
then `Y` descends to a P-invariant of the fused net. With `N` a product and
`Y = y₁ + y₂`, this is: place fusion preserves `y₁ + y₂` when the fused places
carry equal weights in `y₁` and `y₂`. -/
theorem fuse_isPInvariantOn_extend {Y : N.P → ℤ} (hY : N.IsPInvariant Y)
    (hf : Function.FactorsThrough Y f) :
    (fuse N f).IsPInvariantOn (univ.image f) (Function.extend f Y 0) :=
  fuse_isPInvariantOn (by simpa only [hf.extend_apply] using hY)

theorem fuse_isPInvariant_extend [Fintype Q] {Y : N.P → ℤ} (hY : N.IsPInvariant Y)
    (hf : Function.FactorsThrough Y f) : (fuse N f).IsPInvariant (Function.extend f Y 0) :=
  fuse_isPInvariant (by simpa only [hf.extend_apply] using hY)

/-- The fused marking's weighted sum is the unfused weighted sum of the pulled-back weights. -/
theorem dotOn_push (ŷ : Q → ℤ) (m : N.Marking) :
    (fuse N f).dotOn (univ.image f) ŷ (push N f m) = ∑ p, ŷ (f p) * m p := by
  simp only [dotOn, push, Nat.cast_sum, mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ.image f)
    fun p _ => mem_image_of_mem f (mem_univ p)]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

end Fuse

/-! ## The composite -/

section Compose

variable {ι : Type} {Λ : ι → Type} (N : (o : ι) → LNet (Λ o)) {T : Type}
  (π : (o : ι) → T → Option (N o).T) [Fintype ι] [∀ o, Fintype (N o).P]
  {Q : Type} [DecidableEq Q] (f : (Σ o, (N o).P) → Q) (r : T → Q → ℕ)

/-- **The flattened bundle**: parts `N`, event links `π`, place fusion `f`, read
arcs `r` (on the fused places). -/
abbrev compose : LNet T := withReads (fuse (sync N π) f) r

variable {N π f r}

/-- **Link preservation.** If `ŷ`, pulled back along the fusion to each part, is a
P-invariant of that part, then `ŷ` is a P-invariant of the composite. -/
theorem compose_isPInvariantOn {ŷ : Q → ℤ}
    (h : ∀ o, (N o).IsPInvariant fun x => ŷ (f ⟨o, x⟩)) :
    (compose N π f r).IsPInvariantOn (univ.image f) ŷ :=
  withReads_isPInvariantOn_iff.mpr (fuse_isPInvariantOn (sync_isPInvariant h))

/-- **Link preservation, from part invariants.** Slices `Y ⟨o, ·⟩` that are part
invariants and agree on fused places give a P-invariant of the composite. -/
theorem compose_isPInvariantOn_extend {Y : (Σ o, (N o).P) → ℤ}
    (hY : ∀ o, (N o).IsPInvariant fun x => Y ⟨o, x⟩) (hf : Function.FactorsThrough Y f) :
    (compose N π f r).IsPInvariantOn (univ.image f) (Function.extend f Y 0) :=
  withReads_isPInvariantOn_iff.mpr (fuse_isPInvariantOn_extend (sync_isPInvariant hY) hf)

/-- Hence conserved on every reachable marking of the composite. -/
theorem compose_dotOn_reachable {ŷ : Q → ℤ}
    (h : ∀ o, (N o).IsPInvariant fun x => ŷ (f ⟨o, x⟩)) {m₀ m : Q → ℕ}
    (hr : (compose N π f r).Reachable m₀ m) :
    (compose N π f r).dotOn (univ.image f) ŷ m = (compose N π f r).dotOn (univ.image f) ŷ m₀ :=
  dotOn_reachable (compose_isPInvariantOn h) hr

end Compose

/-! ## Computing fused arcs -/

section FiberSum

variable {ι : Type} {Λ : ι → Type} {N : (o : ι) → LNet (Λ o)} [Fintype ι]
  [∀ o, Fintype (N o).P] {Q : Type} [DecidableEq Q] {f : (Σ o, (N o).P) → Q}

/-- A fused place fed by one part: if, on the fiber of `q`, `g` vanishes off part
`o`, the fusion is injective on part `o`, and `g` on part `o` is `G` read through
the fusion (with `G q = 0` if `q` is not in part `o`'s image), then summing `g`
over the fiber of `q` gives `G q`. This is how a net is recognised as a
composite, arc by arc and place by place. -/
theorem sum_fiber_of_single (g : (Σ o, (N o).P) → ℕ) (o : ι) (q : Q)
    (hg : ∀ o' x, o' ≠ o → f ⟨o', x⟩ = q → g ⟨o', x⟩ = 0)
    (he : Function.Injective fun x => f ⟨o, x⟩)
    (G : Q → ℕ) (hG : ∀ x, g ⟨o, x⟩ = G (f ⟨o, x⟩))
    (hG0 : (∀ x, f ⟨o, x⟩ ≠ q) → G q = 0) :
    ∑ p ∈ univ with f p = q, g p = G q := by
  rw [sum_filter, Fintype.sum_sigma,
    sum_eq_single o (fun o' _ ho' => sum_eq_zero fun x _ => by
      by_cases hx : f ⟨o', x⟩ = q
      · simp [hg o' x ho' hx]
      · simp [hx]) (by simp)]
  by_cases hq : ∃ x, f ⟨o, x⟩ = q
  · obtain ⟨x₀, rfl⟩ := hq
    rw [sum_eq_single x₀ (fun x _ hx => if_neg fun h => hx (he h)) (by simp), if_pos rfl, hG]
  · push Not at hq
    rw [hG0 hq]
    exact sum_eq_zero fun x _ => if_neg (hq x)

end FiberSum

/-! ## Place fusion and projection: the open part -/

section OpenPart

variable {ι : Type} {Λ : ι → Type} (N : (o : ι) → LNet (Λ o)) {T : Type}
  (π : (o : ι) → T → Option (N o).T) [Fintype ι] [∀ o, Fintype (N o).P]
  [DecidableEq ι] [∀ o, DecidableEq (N o).P] {Q : Type} [DecidableEq Q]
  (f : (Σ o, (N o).P) → Q)

/-- `x` is a **port** of part `o`: some other place is fused with it. -/
def Port (o : ι) (x : (N o).P) : Prop := ∃ p, p ≠ ⟨o, x⟩ ∧ f p = f ⟨o, x⟩

/-- Arc weights on part `o`'s places, zero off its ports. -/
abbrev EnvVec (o : ι) : Type := {v : (N o).P → ℕ // ∀ x, ¬ Port N f o x → v x = 0}

/-- **The open part** `o`: part `o` with its port places open to the environment,
which may remove (`inr (inl v)`) or add (`inr (inr v)`) tokens on them. -/
def openPart (o : ι) : LNet Unit where
  P := (N o).P
  T := (N o).T ⊕ EnvVec N f o ⊕ EnvVec N f o
  pre
    | .inl u, x => (N o).pre u x
    | .inr (.inl v), x => v.1 x
    | .inr (.inr _), _ => 0
  post
    | .inl u, x => (N o).post u x
    | .inr (.inl _), _ => 0
    | .inr (.inr v), x => v.1 x
  label _ := ()

/-- Projection of a fused marking to part `o`: each place of `o` sees the whole
marking of the fused place it belongs to (not a restriction). -/
def projF (o : ι) (m : Q → ℕ) : (N o).Marking := fun x => m (f ⟨o, x⟩)

/-- The arcs `A t` of the places fused with `⟨o, x⟩`, other than `⟨o, x⟩` itself. -/
def others (A : T → (Σ o, (N o).P) → ℕ) (t : T) (o : ι) (x : (N o).P) : ℕ :=
  ∑ p ∈ (univ.filter fun p => f p = f ⟨o, x⟩).erase ⟨o, x⟩, A t p

variable {N π f}

theorem fiber_erase_eq_zero (g : (Σ o, (N o).P) → ℕ) {o : ι} {x : (N o).P}
    (hx : ¬ Port N f o x) :
    ∑ p ∈ (univ.filter fun p => f p = f ⟨o, x⟩).erase ⟨o, x⟩, g p = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hne, hp⟩ := mem_erase.mp hp
  exact absurd ⟨p, hne, (mem_filter.mp hp).2⟩ hx

theorem fiber_split (g : (Σ o, (N o).P) → ℕ) (o : ι) (x : (N o).P) :
    ∑ p ∈ univ with f p = f ⟨o, x⟩, g p =
      g ⟨o, x⟩ + ∑ p ∈ (univ.filter fun p => f p = f ⟨o, x⟩).erase ⟨o, x⟩, g p :=
  (add_sum_erase (univ.filter fun p => f p = f ⟨o, x⟩) g
    (mem_filter.mpr ⟨mem_univ _, rfl⟩)).symm

theorem others_eq_zero {A : T → (Σ o, (N o).P) → ℕ} {t : T} {o : ι} {x : (N o).P}
    (hx : ¬ Port N f o x) : others N f A t o x = 0 :=
  fiber_erase_eq_zero (A t) hx

theorem sum_fiber_split (A : T → (Σ o, (N o).P) → ℕ) (t : T) (o : ι) (x : (N o).P) :
    ∑ p ∈ univ with f p = f ⟨o, x⟩, A t p = A t ⟨o, x⟩ + others N f A t o x :=
  fiber_split (A t) o x

variable (N π f)

/-- The run of the open part that a composite transition `t` projects to: the
environment removes what the other members of `o`'s fused places consume, part
`o` fires its member of `t` (if any), and the environment adds what the others
produce. -/
def projT (o : ι) (t : T) : List (openPart N f o).T :=
  .inr (.inl ⟨others N f (sync N π).pre t o, fun _ hx => others_eq_zero hx⟩) ::
    (((π o t).map Sum.inl).toList ++
      [.inr (.inr ⟨others N f (sync N π).post t o, fun _ hx => others_eq_zero hx⟩)])

variable {N π f}

theorem fuse_sync_step_openPart {t : T} {m : Q → ℕ} (he : (fuse (sync N π) f).Enabled t m)
    (o : ι) :
    (openPart N f o).FireSeq (projF N f o m) (projT N π f o t)
      (projF N f o ((fuse (sync N π) f).fire t m)) := by
  have hen : ∀ x, (sync N π).pre t ⟨o, x⟩ + others N f (sync N π).pre t o x ≤ m (f ⟨o, x⟩) :=
    fun x => (sum_fiber_split _ t o x).symm.trans_le (he (f ⟨o, x⟩))
  have hfire : ∀ x, (fuse (sync N π) f).fire t m (f ⟨o, x⟩) =
      m (f ⟨o, x⟩) - ((sync N π).pre t ⟨o, x⟩ + others N f (sync N π).pre t o x) +
        ((sync N π).post t ⟨o, x⟩ + others N f (sync N π).post t o x) := fun x => by
    simp only [LNet.fire]
    rw [sum_fiber_split (sync N π).pre, sum_fiber_split (sync N π).post]
  unfold projT
  refine .cons (fun x => ?_) ?_
  · show others N f (sync N π).pre t o x ≤ m (f ⟨o, x⟩)
    exact le_trans (Nat.le_add_left _ _) (hen x)
  cases hu : π o t with
  | none =>
    have h0 : ∀ x, (sync N π).pre t ⟨o, x⟩ = 0 := fun x => by simp [hu]
    have h1 : ∀ x, (sync N π).post t ⟨o, x⟩ = 0 := fun x => by simp [hu]
    refine .cons (fun _ => Nat.zero_le _) (fireSeq_nil_iff.mpr ?_)
    funext x
    show m (f ⟨o, x⟩) - others N f (sync N π).pre t o x + 0 - 0 +
      others N f (sync N π).post t o x = (fuse (sync N π) f).fire t m (f ⟨o, x⟩)
    rw [hfire x, h0 x, h1 x]
    omega
  | some u =>
    have h0 : ∀ x, (sync N π).pre t ⟨o, x⟩ = (N o).pre u x := fun x => by simp [hu]
    have h1 : ∀ x, (sync N π).post t ⟨o, x⟩ = (N o).post u x := fun x => by simp [hu]
    refine .cons (fun x => ?_) (.cons (fun _ => Nat.zero_le _) (fireSeq_nil_iff.mpr ?_))
    · show (N o).pre u x ≤ m (f ⟨o, x⟩) - others N f (sync N π).pre t o x + 0
      have := hen x
      rw [h0 x] at this
      omega
    funext x
    show m (f ⟨o, x⟩) - others N f (sync N π).pre t o x + 0 - (N o).pre u x + (N o).post u x -
      0 + others N f (sync N π).post t o x = (fuse (sync N π) f).fire t m (f ⟨o, x⟩)
    have := hen x
    rw [h0 x] at this
    rw [hfire x, h0 x, h1 x]
    omega

/-- **Projection through place fusion, to the open part.** Every firing sequence of
the fused product projects to a firing sequence of the open part `o` (part `o`
plus environment moves on its ports). -/
theorem fuse_sync_fireSeq_openPart {σ : List T} {m m' : Q → ℕ}
    (h : (fuse (sync N π) f).FireSeq m σ m') (o : ι) :
    (openPart N f o).FireSeq (projF N f o m) (σ.flatMap (projT N π f o)) (projF N f o m') := by
  induction σ generalizing m with
  | nil =>
    rw [(fireSeq_nil_iff (N := fuse (sync N π) f)).mp h]
    exact .nil _
  | cons t σ ih =>
    obtain ⟨he, hs⟩ := (fireSeq_cons_iff (N := fuse (sync N π) f)).mp h
    rw [List.flatMap_cons]
    exact (fuse_sync_step_openPart he o).append (ih hs)

variable {r : T → Q → ℕ}

/-- **Composition refines, relative to open ports**: a marking reachable in the
composite (all link kinds) projects to one reachable in the open part. -/
theorem compose_reachable_openPart {m₀ m : Q → ℕ} (h : (compose N π f r).Reachable m₀ m)
    (o : ι) : (openPart N f o).Reachable (projF N f o m₀) (projF N f o m) :=
  let ⟨_, hσ⟩ := withReads_reachable h; ⟨_, fuse_sync_fireSeq_openPart hσ o⟩

omit [Fintype ι] [∀ o, Fintype (N o).P] [DecidableEq ι] [∀ o, DecidableEq (N o).P]
  [DecidableEq Q] in
/-- With no ports, the environment moves do nothing: the open part is the part. -/
theorem openPart_fireSeq_of_noPort {o : ι} (hp : ∀ x, ¬ Port N f o x) {σ : List (openPart N f o).T}
    {m m' : (N o).Marking} (h : (openPart N f o).FireSeq m σ m') :
    (N o).FireSeq m (σ.filterMap Sum.getLeft?) m' := by
  induction σ generalizing m with
  | nil =>
    rw [(fireSeq_nil_iff (N := openPart N f o)).mp h]
    exact .nil _
  | cons t σ ih =>
    obtain ⟨he, hs⟩ := (fireSeq_cons_iff (N := openPart N f o)).mp h
    rcases t with u | v | v
    · exact .cons he (ih hs)
    · have : (openPart N f o).fire (.inr (.inl v)) m = m := by
        funext x
        show m x - v.1 x + 0 = m x
        rw [v.2 x (hp x)]; rfl
      rw [this] at hs
      exact ih hs
    · have : (openPart N f o).fire (.inr (.inr v)) m = m := by
        funext x
        show m x - 0 + v.1 x = m x
        rw [v.2 x (hp x)]; rfl
      rw [this] at hs
      exact ih hs

/-- **A part with no fused places sees no place fusion**: a marking reachable in the
composite projects to one reachable in that part, even if other parts' places
are fused with each other. -/
theorem reachable_proj_of_noPort {o : ι} (hp : ∀ x, ¬ Port N f o x) {m₀ m : Q → ℕ}
    (h : (compose N π f r).Reachable m₀ m) :
    (N o).Reachable (projF N f o m₀) (projF N f o m) :=
  let ⟨_, hσ⟩ := compose_reachable_openPart h o; ⟨_, openPart_fireSeq_of_noPort hp hσ⟩

/-- For a part with no fused places, projecting the pushed-forward marking is
restricting it. -/
theorem projF_push_of_noPort {o : ι} (hp : ∀ x, ¬ Port N f o x) (m : (Σ o, (N o).P) → ℕ) :
    projF N f o (push (sync N π) f m) = proj N o m := by
  funext x
  show ∑ p ∈ univ with f p = f ⟨o, x⟩, m p = m ⟨o, x⟩
  rw [fiber_split m o x, fiber_erase_eq_zero m (hp x), add_zero]

end OpenPart

/-! ## Place fusion does not project to closed parts: a counterexample -/

namespace FusionCounterexample

/-- Part 1: one place `a` (marked), one transition `t₁` consuming it. -/
def N₁ : LNet Unit where
  P := Unit
  T := Unit
  pre _ _ := 1
  post _ _ := 0
  label _ := ()

/-- Part 2: places `b` (`false`, empty) and `c` (`true`, empty), one transition
`t₂ : b → c`. -/
def N₂ : LNet Unit where
  P := Bool
  T := Unit
  pre _ p := if p then 0 else 1
  post _ p := if p then 1 else 0
  label _ := ()

instance : Fintype N₂.P := inferInstanceAs (Fintype Bool)

def parts : Bool → LNet Unit
  | false => N₁
  | true => N₂

instance instFintypeP : ∀ o, Fintype (parts o).P
  | false => inferInstanceAs (Fintype Unit)
  | true => inferInstanceAs (Fintype Bool)

/-- No event links: `false` is `t₁`, `true` is `t₂`. -/
def π : (o : Bool) → Bool → Option (parts o).T
  | false, t => if t then none else some ()
  | true, t => if t then some () else none

/-- Fuse `a` with `b` (into the place `false`); `c` is the place `true`. -/
def f : (Σ o, (parts o).P) → Bool
  | ⟨false, _⟩ => false
  | ⟨true, p⟩ => p

/-- The composite. -/
abbrev C : LNet Bool := compose parts π f 0

/-- The parts' initial markings, side by side. -/
def m₀ : (Σ o, (parts o).P) → ℕ
  | ⟨false, _⟩ => 1
  | ⟨true, _⟩ => 0

/-- The composite's initial marking: the fused place `a ~ b` holds `1 + 0`. -/
def M₀ : Bool → ℕ := fun q => if q then 0 else 1

theorem push_m₀ : push (sync parts π) f m₀ = M₀ := by
  funext q; cases q <;> decide

/-- `b + c` is a P-invariant of part 2. -/
theorem part2_isPInvariant : N₂.IsPInvariantOn ({false, true} : Finset Bool) fun _ => 1 := by
  intro t
  cases t
  decide

/-- The composite fires `t₁` (part 1 consumes the shared token) ... -/
theorem reach_t₁ : C.Reachable M₀ (fun _ => 0) := by
  refine ⟨[false], fireSeq_singleton_iff.mpr ⟨fun q => ?_, ?_⟩⟩
  · cases q <;> decide
  · funext q; cases q <;> decide

/-- ... or `t₂` (part 2 uses part 1's token). -/
theorem reach_t₂ : C.Reachable M₀ (fun q => if q then 1 else 0) := by
  refine ⟨[true], fireSeq_singleton_iff.mpr ⟨fun q => ?_, ?_⟩⟩
  · cases q <;> decide
  · funext q; cases q <;> decide

/-- **Projection fails, from the projected initial marking.** After `t₁` the
composite's projection to part 2 is `b = c = 0`, which part 2 cannot reach from
its projection `b = 1, c = 0` of the initial marking: part 2's own invariant
`b + c` drops from 1 to 0. -/
theorem not_reachable_proj_t₁ :
    ¬ N₂.Reachable (projF parts f true M₀) (projF parts f true fun _ => 0) := by
  intro h
  have := dotOn_reachable part2_isPInvariant h
  revert this
  decide

/-- **Projection fails, from the part's own initial marking.** After `t₂` the
projection to part 2 is `b = 0, c = 1`, unreachable from part 2's initial
marking `b = c = 0`. -/
theorem not_reachable_proj_t₂ :
    ¬ N₂.Reachable (proj parts true m₀) (projF parts f true fun q => if q then 1 else 0) := by
  intro h
  have := dotOn_reachable part2_isPInvariant h
  revert this
  decide

/-- **Unequal weights break the link lemma.** Part 2's invariant `b + c` lifted to
the composite (weight 1 on `a ~ b` and on `c`) is not a P-invariant there: in
`y₁ + y₂` with `y₁ = 0`, the fused places `a` and `b` carry weights 0 and 1. -/
theorem not_isPInvariant_lift : ¬ C.IsPInvariantOn (univ.image f) fun _ => 1 := by
  intro h
  have := dotOn_reachable h reach_t₁
  revert this
  decide

end FusionCounterexample

end LNet
end Pflow
