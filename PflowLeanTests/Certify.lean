import PflowLean.Core
open Pflow

/-!
# Certificate lemmas on the mutex, the shapes `pflow_lean` generates

Imports only `PflowLean.Core`: a generated certificate needs nothing else.
-/

namespace CertifyTest

inductive P where
  | idleA | critA | lock | idleB | critB
  deriving DecidableEq, Repr

inductive T where
  | enterA | exitA | enterB | exitB
  deriving DecidableEq, Repr

def pre : T → P → Nat
  | .enterA, .idleA => 1
  | .enterA, .lock => 1
  | .exitA, .critA => 1
  | .enterB, .lock => 1
  | .enterB, .idleB => 1
  | .exitB, .critB => 1
  | _, _ => 0

def post : T → P → Nat
  | .enterA, .critA => 1
  | .exitA, .idleA => 1
  | .exitA, .lock => 1
  | .enterB, .critB => 1
  | .exitB, .lock => 1
  | .exitB, .idleB => 1
  | _, _ => 0

abbrev net : LNet T := ⟨P, T, pre, post, id⟩
def Ps : List P := [.idleA, .critA, .lock, .idleB, .critB]
def Ts : List T := [.enterA, .exitA, .enterB, .exitB]
theorem hPs : ∀ p, p ∈ Ps := by intro p; cases p <;> decide
theorem hTs : ∀ t, t ∈ Ts := by intro t; cases t <;> decide
def m0 : P → Nat
  | .idleA => 1
  | .lock => 1
  | .idleB => 1
  | _ => 0
def X : FinNet T := ⟨net, Ps, Ts, hPs, hTs, m0, 33⟩

def y1 : P → Int
  | .critA => 1 | .critB => 1 | .lock => 1 | _ => 0
theorem y1_invariant : IsInvariant Ps (net.toNet Ts) y1 :=
  isInvariant_of_invB (by decide)
def c0 : P → Int
  | .critA => 1 | .critB => 1 | _ => 0
theorem prop0 : ∀ m, RReach net.MStep m0 m → net.wsum Ps c0 m ≤ 1 :=
  fun _ hm => net.reach_wsum_le (fun _ _ => true) Ps y1 c0 Ts hTs y1_invariant (by decide) (by decide) hm

theorem bound_lock : ∀ m, RReach net.MStep m0 m → m .lock ≤ 1 := by
  intro m hm
  have h := net.reach_le_of_invariant (fun _ _ => true) Ps y1 Ts hTs y1_invariant .lock (by decide) (by decide) (by decide) (K := 1) (by decide) hm
  omega

theorem closed : X.closed = true := by decide
theorem exh0 : ∀ m, RReach X.N.MStep X.m0 m → (X.Ps.all fun p => decide (m p ≤ 1)) = true :=
  X.forall_reach closed (by decide)
theorem dlf : ∀ m, RReach X.N.MStep X.m0 m → ∃ t, X.N.Enabled t m := X.deadlock_free closed (by decide)

/-- A reachability witness is data: the trace and the marking read back. -/
def w0 : X.Witness (fun m => decide (m .critA = 1)) := .ofCheck [.enterA] (by decide)

example : w0.trace = [.enterA] := rfl
example : ∃ m, RReach X.N.MStep X.m0 m ∧ decide (m .critA = 1) = true := w0.exists

/-- A counterexample: without its lock the same two processes reach a marking
with both in the critical section (here: a firing sequence on the mutex that
does *not* do so is refused by `decide`, so only the real witness checks). -/
example : X.witnessB [.enterA, .enterB] (fun m => decide (m .critA + m .critB = 2)) = false := by
  decide

/-- The witness's marking as Σ-typed black tokens; its counts are the marking. -/
example : net.count w0.tokens = w0.marking :=
  @FinNet.Run.count_tokens _ X (inferInstanceAs (DecidableEq P)) w0.toRun (by decide : Ps.Nodup)
example : net.count w0.tokens .critA = 1 := by decide

/-- Data-carrying tokens fit the same layer: a token at `critA` carrying a
ticket number under 10 is a Σ value, data with its evidence. -/
abbrev tickets : net.Colour := ⟨fun _ => Nat, fun p d => p = .critA → d < 10⟩
def tok : net.Token tickets := ⟨.critA, ⟨(7 : Nat), fun _ => by decide⟩⟩
example : net.count [tok, tok] .critA = 2 := by decide

/-- P-invariants hold on every token-level run, whatever the tokens carry. -/
example (ts₀ ts : net.TMarking tickets) (h : RReach net.TStep ts₀ ts) :
    net.wsum Ps y1 (net.count ts) = net.wsum Ps y1 (net.count ts₀) :=
  net.wsum_treach Ps y1 Ts hTs y1_invariant h

/-- Every counting step lifts to a black token step (the binding is data). -/
example (ts : net.TMarking net.black) (a : T) (m' : net.Marking)
    (h : net.MStep (net.count ts) a m') : ∃ ts', net.TStep ts a ts' ∧ net.count ts' = m' :=
  net.black_lift Ps (by decide) hPs h

end CertifyTest
