import PflowLean.Core.InvariantLift

/-!
# Core: labelled place/transition nets

Core Lean 4 only (no mathlib, no Std/Batteries).

The definition every other module builds on: a labelled P/T net over the
label alphabet `Λ`, `ℕ`-valued markings, the enabling and firing rule, and the
bridge `LNet.toNet` to the integer incidence columns of `Core/InvariantLift`.

`pflow-xyz` models are exported to this type (one `LNet` per model, see
`Core/Finite.lean`); everything in `Tense/` is a theory *of* these nets.
-/

namespace Pflow

/-- A labelled place/transition net over the label alphabet `Λ`.
`pre t p` / `post t p` are the arc weights; `label t` is the observable action. -/
structure LNet (Λ : Type) where
  P : Type
  T : Type
  pre : T → P → Nat
  post : T → P → Nat
  label : T → Λ

variable {Λ : Type}

/-- A marking of `N`. -/
abbrev LNet.Marking (N : LNet Λ) := N.P → Nat

/-- Enabling: every place carries at least the pre-weight. -/
def LNet.Enabled (N : LNet Λ) (t : N.T) (m : N.Marking) : Prop :=
  ∀ p, N.pre t p ≤ m p

/-- Firing: consume `pre`, produce `post`. -/
def LNet.fire (N : LNet Λ) (t : N.T) (m : N.Marking) : N.Marking :=
  fun p => m p - N.pre t p + N.post t p

/-- Bridge to the `Trans`/`Net` encoding of `InvariantLift` (integer columns),
given an enumeration of the transitions. -/
def LNet.toNet (N : LNet Λ) (Ts : List N.T) : Net N.P :=
  Ts.map fun t => ⟨fun p => (N.pre t p : Int), fun p => (N.post t p : Int)⟩

end Pflow
