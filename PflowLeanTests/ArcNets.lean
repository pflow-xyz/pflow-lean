import PflowLean.Core
open Pflow

/-!
# Read arcs, inhibitor arcs and capacities (`Core/Arcs.lean`)

Three small nets, in the shapes `pflow_lean` generates for an `ANet`:

* a guard place with an inhibitor: a bad marking is reachable when the
  inhibitor is ignored (the `LNet` underneath) and unreachable when it is
  modelled (the `ANet`);
* a mutex whose `B` side has priority (an inhibitor from `wantB` to `enterA`):
  a P-invariant proves mutual exclusion with no enumeration, the enumeration
  proves it deadlock-free, and a firing sequence through the inhibitor is a
  witness;
* a read arc and a capacity that binds.
-/

namespace ArcNetsTest

/-! ## The inhibitor is what keeps `bad` unreachable -/

namespace Guarded

inductive P where
  | armed | blocked | bad | ok
  deriving DecidableEq, Repr

inductive T where
  | goBad | goOk
  deriving DecidableEq, Repr

def pre : T → P → Nat
  | .goBad, .armed => 1
  | .goOk, .armed => 1
  | _, _ => 0

def post : T → P → Nat
  | .goBad, .bad => 1
  | .goOk, .ok => 1
  | _, _ => 0

/-- `goBad` is inhibited while `blocked` holds a token. -/
def inh : T → P → Nat
  | .goBad, .blocked => 1
  | _, _ => 0

abbrev net : ANet T := ⟨⟨P, T, pre, post, id⟩, fun _ _ => 0, inh, fun _ => 0⟩
def Ps : List P := [.armed, .blocked, .bad, .ok]
def Ts : List T := [.goBad, .goOk]
theorem hPs : ∀ p, p ∈ Ps := by intro p; cases p <;> decide
theorem hTs : ∀ t, t ∈ Ts := by intro t; cases t <;> decide
def m0 : P → Nat
  | .armed => 1
  | .blocked => 1
  | _ => 0

abbrev X : FinANet T := ⟨net, Ps, Ts, hPs, hTs, m0, 3⟩

theorem closed : X.closed = true := by decide +kernel

/-- With the inhibitor modelled, `bad` is never marked (exhaustive). -/
theorem bad_unreachable : ∀ m, RReach X.N.MStep X.m0 m → decide (m .bad = 0) = true :=
  X.forall_reach closed (by decide +kernel)

/-- Ignoring the inhibitor (the plain `LNet` underneath) reaches `bad`. -/
abbrev Y : FinNet T := ⟨net.toLNet, Ps, Ts, hPs, hTs, m0, 3⟩
def ignored : Y.Witness (fun m => decide (m .bad = 1)) := .ofCheck [.goBad] (by decide +kernel)

/-- The same firing sequence is refused once the inhibitor counts. -/
example : X.witnessB [.goBad] (fun m => decide (m .bad = 1)) = false := by decide +kernel

end Guarded

/-! ## A mutex where `B` has priority -/

namespace Priority

inductive P where
  | idleA | wantA | critA | idleB | wantB | critB | lock
  deriving DecidableEq, Repr

inductive T where
  | reqA | enterA | exitA | reqB | enterB | exitB
  deriving DecidableEq, Repr

def pre : T → P → Nat
  | .reqA, .idleA => 1
  | .enterA, .wantA => 1
  | .enterA, .lock => 1
  | .exitA, .critA => 1
  | .reqB, .idleB => 1
  | .enterB, .wantB => 1
  | .enterB, .lock => 1
  | .exitB, .critB => 1
  | _, _ => 0

def post : T → P → Nat
  | .reqA, .wantA => 1
  | .enterA, .critA => 1
  | .exitA, .idleA => 1
  | .exitA, .lock => 1
  | .reqB, .wantB => 1
  | .enterB, .critB => 1
  | .exitB, .idleB => 1
  | .exitB, .lock => 1
  | _, _ => 0

/-- `A` may not enter while `B` is waiting. -/
def inh : T → P → Nat
  | .enterA, .wantB => 1
  | _, _ => 0

abbrev net : ANet T := ⟨⟨P, T, pre, post, id⟩, fun _ _ => 0, inh, fun _ => 0⟩
def Ps : List P := [.idleA, .wantA, .critA, .idleB, .wantB, .critB, .lock]
def Ts : List T := [.reqA, .enterA, .exitA, .reqB, .enterB, .exitB]
theorem hPs : ∀ p, p ∈ Ps := by intro p; cases p <;> decide
theorem hTs : ∀ t, t ∈ Ts := by intro t; cases t <;> decide
def m0 : P → Nat
  | .idleA => 1
  | .idleB => 1
  | .lock => 1
  | _ => 0

abbrev X : FinANet T := ⟨net, Ps, Ts, hPs, hTs, m0, 12⟩

def y : P → Int
  | .critA => 1 | .critB => 1 | .lock => 1 | _ => 0
theorem y_invariant : IsInvariant Ps (net.toNet Ts) y := isInvariant_of_invB (by decide +kernel)

/-- Mutual exclusion from the P-invariant `critA + critB + lock = 1`: no
enumeration, though `enterA` carries an inhibitor. -/
theorem mutex : ∀ m, RReach net.MStep m0 m → net.wsum Ps y m = 1 :=
  fun _ hm => (net.wsum_reach (fun _ _ => true) Ps y Ts hTs y_invariant hm).trans (by decide +kernel)

theorem closed : X.closed = true := by decide +kernel

theorem deadlock_free : ∀ m, RReach X.N.MStep X.m0 m → ∃ t, X.N.Enabled t m :=
  X.deadlock_free closed (by decide +kernel)

/-- `A` in its critical section while `B` waits: reachable, because `A`
entered before `B` asked. -/
def waits : X.Witness (fun m => decide (m .critA = 1 ∧ m .wantB = 1)) :=
  .ofCheck [.reqA, .enterA, .reqB] (by decide +kernel)

example : waits.trace = [.reqA, .enterA, .reqB] := rfl

/-- Asking first blocks `A`: the inhibitor refuses `enterA`. -/
example : X.runB [.reqB, .reqA, .enterA] X.m0 = none := by decide +kernel

end Priority

/-! ## A read arc and a binding capacity -/

namespace ReadCap

inductive P where
  | flag | src | dst
  deriving DecidableEq, Repr

inductive T where
  | move
  deriving DecidableEq, Repr

def pre : T → P → Nat
  | .move, .src => 1
  | _, _ => 0

def post : T → P → Nat
  | .move, .dst => 1
  | _, _ => 0

/-- `move` reads `flag`; `dst` holds at most 2. -/
def rd : T → P → Nat
  | .move, .flag => 1
  | _, _ => 0

def cap : P → Nat
  | .dst => 2
  | _ => 0

abbrev net : ANet T := ⟨⟨P, T, pre, post, id⟩, rd, fun _ _ => 0, cap⟩
def Ps : List P := [.flag, .src, .dst]
def Ts : List T := [.move]
theorem hPs : ∀ p, p ∈ Ps := by intro p; cases p <;> decide
theorem hTs : ∀ t, t ∈ Ts := by intro t; cases t <;> decide
def m0 : P → Nat
  | .flag => 1
  | .src => 5
  | _ => 0

abbrev X : FinANet T := ⟨net, Ps, Ts, hPs, hTs, m0, 4⟩

/-- The read arc leaves `flag` alone: `flag = 1` is a P-invariant. -/
def yflag : P → Int
  | .flag => 1 | _ => 0
theorem yflag_invariant : IsInvariant Ps (net.toNet Ts) yflag := isInvariant_of_invB (by decide +kernel)
theorem flag_kept : ∀ m, RReach net.MStep m0 m → net.wsum Ps yflag m = 1 :=
  fun _ hm => (net.wsum_reach (fun _ _ => true) Ps yflag Ts hTs yflag_invariant hm).trans (by decide +kernel)

/-- The capacity bounds `dst`, with no enumeration. -/
theorem dst_le : ∀ m, RReach net.MStep m0 m → m .dst ≤ 2 :=
  fun _ hm => net.reach_le_cap (fun _ _ => true) .dst (by decide) (by decide) hm

theorem closed : X.closed = true := by decide +kernel

/-- The capacity binds: `move` fires twice and then stops, `src` still full. -/
def stuck : X.Witness X.deadlockedB := .ofCheck [.move, .move] (by decide +kernel)
example : stuck.marking .src = 3 := by decide +kernel

end ReadCap

end ArcNetsTest
