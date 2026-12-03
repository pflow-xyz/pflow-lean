import PflowLean.Core.Net
import PflowLean.Core.Finite

/-!
# Tense equalities, part 1: labelled P/T nets and their transition system

Core Lean 4 only (no mathlib, no Std/Batteries).

## The tense reading

A running Petri net is a zipper `W(M) = 𝓛 × M × 𝓡` (Tense Type Theory):
the marking `M` is the hole (the present), the left context `𝓛` is the closed
past (what has fired), the right context `𝓡` is the open future (the guards that
decide what may fire next).  Atkey's QTT instantiated at the tropical
(max-plus) semiring is the quantitative reading of the left context.  This
file family gives each tense its own notion of "equal":

* **PAST = induction (left context): trace equivalence.**  Two configurations
  are equal when they have the same finite firing sequences.  `Trace` is an
  *inductive* predicate, so a trace is evidence built from the left.
* **FUTURE = coinduction (right context): bisimulation.**  Two configurations
  are equal when every step of one is matched by a step of the other, forever,
  with related results (both directions).  `Bisimilar` is the greatest such
  relation, presented as "there exists a bisimulation".
* **PRESENT = isomorphism (the hole).**  Two configurations are equal when the
  net plus marking agree up to relabelling of places and transitions.

Codegen slogan: **the net is the spec up to iso; a backend is correct up to
bisimulation.**  A bounded trace check (the codegen oracle) can only
approximate the PAST equality; it cannot establish the FUTURE one (see
`Tense/Counterexample.lean`).

Note on provenance: no `PflowQTT.lean` was reachable when this module was
written, so the net/marking types here are a minimal reconstruction (labelled
P/T net, `Nat` markings, the usual enabling/firing rule) living next to
`InvariantLift.lean`; `LNet.toNet` bridges back to its `Trans`/`Net` encoding.
-/

namespace Pflow
namespace Tense

variable {Λ : Type}

/-- A configuration: a net together with a marking of it (the zipper with its
hole; the whole `(net, marking)` pair is what the equalities compare). -/
structure Conf (Λ : Type) where
  N : LNet Λ
  m : N.Marking

/-- One labelled step. -/
def Conf.Step (c : Conf Λ) (a : Λ) (d : Conf Λ) : Prop :=
  ∃ t : c.N.T, c.N.Enabled t c.m ∧ c.N.label t = a ∧
    d = ⟨c.N, c.N.fire t c.m⟩

/-- PAST: finite firing sequences, inductively. -/
inductive Trace : Conf Λ → List Λ → Prop
  | nil (c : Conf Λ) : Trace c []
  | cons {c d : Conf Λ} {a : Λ} {w : List Λ} :
      c.Step a d → Trace d w → Trace c (a :: w)

theorem Trace.cons_iff {c : Conf Λ} {a : Λ} {w : List Λ} :
    Trace c (a :: w) ↔ ∃ d, c.Step a d ∧ Trace d w := by
  constructor
  · intro h
    cases h with
    | cons hs ht => exact ⟨_, hs, ht⟩
  · rintro ⟨d, hs, ht⟩
    exact Trace.cons hs ht

/-- The configuration a finite presented net denotes: a `Conf` at its initial
marking.  (The bridge from `Core`'s `FinNet` into the tense equalities.) -/
def _root_.Pflow.FinNet.toConf {Λ : Type} (X : FinNet Λ) : Conf Λ := ⟨X.N, X.m0⟩

end Tense
end Pflow
