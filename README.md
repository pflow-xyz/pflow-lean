# pflow-lean

Lean 4 proofs about Petri nets, with **no Mathlib** (core Lean only, toolchain
pinned in `lean-toolchain`). Extracted from the Lean project that ships with
[the pflow book](https://github.com/pflow-xyz/book-pflow-xyz), with its history.

| Import | What it is | Size |
|---|---|---|
| `PflowLean.Core` | **the small stable surface**: the labelled net `LNet`, incidence columns and P-invariants (`IsInvariant`, `y·C = 0`), `invariant_lift` (gluing), `LNet.wsum_reach` (an invariant is conserved on every reachable marking), and Σ-typed tokens with the counting marking as a derived view (`Core/Token.lean`), decidable finite reachability (`explore`, `closedB`, `FinNet.reach_iff`, `FinNet.forall_reach`, 1-safety, deadlock-freedom, home states, liveness), and certificate lemmas with witnesses as data (`Core/Certify.lean`), and read arcs, weighted inhibitor arcs and capacities (`Core/Arcs.lean`: `ANet`, whose steps are steps of its `LNet`, so `ANet.wsum_reach` carries every P-invariant over; `FinANet` decides the extended enabling rule for enumeration and witnesses) | ~1.3k lines, builds in seconds |
| `PflowLean.Tense` | the theory built on Core: trace equivalence, bisimilarity, isomorphism, the tropical/QTT zipper, composition, nesting, codegen correctness, canonical forms (the book's Chapter 24) | ~9k lines |
| `PflowLeanTests` | examples as tests: pflow.xyz models exported to Lean by `tools/pflow2lean.py`, plus the theorems the kernel re-checks. Not part of the library | `lake test` |
| `PflowLeanVerify` (in `verify/`, its own Lake package) | **the verification package: Core + Mathlib.** Core's notions restated in Mathlib's vocabulary (`Relation.ReflTransGen`, `Set`, `Set.Finite`, `Finset` sums, `Multiset`s of tokens), and the home for proofs that need Mathlib, such as reuse of libpetri or petri-nets-lean4 (`PRIOR-WORK.md`). Nothing in Core or Tense imports it | `cd verify && lake exe cache get && lake build` |

Core never imports Tense. Depending on it:

```toml
[[require]]
name = "PflowLean"
git = "https://github.com/pflow-xyz/pflow-lean"
rev = "v0.2.0"
```

```lean
import PflowLean.Core      -- or PflowLean.Tense for everything
```

## Build and test

The verification package (Mathlib) builds separately: `cd verify && lake exe cache get && lake build && lake test`.

```bash
lake build            # the library
lake test             # builds PflowLeanTests (the examples) as the test driver
lake build PflowLean.Core   # Core alone
grep -rn sorry PflowLean/   # expect: no output
```

## API choice: Core is Mathlib-free; Mathlib lives in `verify/`

`PflowLean` (Core and Tense) depends on nothing but core Lean. CI fails if any
of its files imports Mathlib, Batteries or Std, or if its lakefile or manifest
mentions Mathlib. Anything that needs Mathlib, including theorems reused from
Mathlib-based developments, goes in the separate Lake package in `verify/`
(`PflowLeanVerify`). That package requires Core from the same checkout and
Mathlib at the tag matching `lean-toolchain` (`v4.33.0`; bump the two
together). Its oleans are fetched with `lake exe cache get` and never built
from source.

pflow.xyz's `pflow_lean` builds each certificate file from templates. Each
part of a file says which package it needs. A file imports `PflowLean.Core`
alone unless some statement needs Mathlib: at present, the optional
restatements over `X.reachSet` (`mathlib: true`). In that case it imports
`PflowLeanVerify` instead. The server keeps one prebuilt copy of each and
checks a file in the copy its imports name.

## In `verify/`: a generic P/T net library and certificate checkers

`verify/PflowLeanVerify/PetriNet/` builds on Core's `LNet`, `Enabled`, `fire`,
`RReach`, `wsum` and `IsInvariant` without redefining them:

| Module | What it proves |
|---|---|
| `PetriNet/Basic` | firing sequences, their link to Core's `RReach`, and the state equation |
| `PetriNet/Invariant` | weighted P-invariants hold along every run |
| `PetriNet/Trace` | independence and Mazurkiewicz trace equivalence |
| `PetriNet/Iso` | net isomorphisms: firing and reachability carry over, reachable sets in bijection |
| `PetriNet/POR` | partial-order reduction: persistent sets are sound for deadlocks and quiescent markings |
| `PetriNet/Compose` | bundle composition: event links and read arcs preserve part invariants; place fusion does with equal weights on fused places; composite runs project to the parts |

`verify/PflowLeanVerify/Certificate/` holds generic checkers, each proved sound,
for certificates an engine can emit over a matrix-form net (`MatNet`): P- and
T-invariants, minimal T-invariants and exact reachable sets, with results
carried to a net written with its own types along an isomorphism. Nothing here uses `sorry` or `native_decide`; `#print axioms` shows
only `propext`, `Classical.choice` and `Quot.sound`.

These modules came from the rns-petri-lean development (residue-number-system
nets, barrier products, primorial counters), which keeps the examples.

## API choice: tokens are Σ types; the counting marking is a view

Anything declared as a token is a Σ type: the place it sits in, paired with its
data and the evidence that the data meets the place's schema or guard
(`Core/Token.lean`):

```lean
structure LNet.Colour (N : LNet Λ) where
  D  : N.P → Type                  -- what a token at p carries
  Ok : (p : N.P) → D p → Prop      -- the schema/guard it must satisfy
abbrev LNet.Token (N) (C : N.Colour) := Σ p : N.P, { d : C.D p // C.Ok p d }
abbrev LNet.TMarking (N) (C) := List (N.Token C)   -- read up to List.Perm
```

A token is never a bare `Nat` with its proofs kept somewhere else. Plain black
tokens are the degenerate case: `LNet.black` has data `Unit` and schema
`True`, so a black token is just its place.

The counting marking `LNet.Marking = N.P → Nat`, which the rest of Core and
Tense use, is **derived**. `LNet.count` forgets the data and the evidence:

| Lemma | Says |
|---|---|
| `LNet.Binding` | a token-level firing as **data**: the tokens consumed, the rest, and the tokens produced (`pre t` / `post t` per place) |
| `Binding.count_result` | counting commutes with firing: `count b.result = fire t (count ts)` |
| `LNet.count_treach` | every token-level run is a counting run |
| `LNet.wsum_treach` | **a P-invariant (`y·C = 0`) is conserved on every token-level run, whatever the tokens carry** |
| `LNet.black_perm_iff` | two black markings are the same multiset exactly when their counts agree |
| `LNet.blackBinding`, `LNet.black_lift` | every counting step lifts to a black token step, and the lift returns its binding |
| `FinNet.Run.tokens` | a witness's marking as black tokens, whose counts are the marking |

The invariant and finite-reachability proofs therefore stay on counts, where
`decide` is cheap, and they apply unchanged to token runs. A data-carrying net
supplies a `Colour` (per-place data types and schemas). What a transition
computes over the consumed data is still open: a `Binding` records which
tokens were consumed and produced, but nothing yet says how the produced data
is computed. Guards and data places therefore fit this layer without changing
it, but they are not modelled yet. `pflow_lean` refuses them.

Prior work: colour erasure as a sound abstraction of coloured runs is
mechanized in [libpetri](https://github.com/debe/libpetri)'s Lean development
(`proposition_one`, Apache-2.0, Mathlib-based). `count_treach` is the same
shape. See [PRIOR-WORK.md](PRIOR-WORK.md#mechanized-prior-work-libpetri-coloured-time-petri-nets-lean-4).

## API choice: witnesses are data, properties are `Prop`

A proof that *hands back something* returns it as data (`Type`): a firing
sequence and the marking it reaches (`FinNet.Run`), a counterexample or a
reachability witness (`FinNet.Witness q`: a run whose final marking passes the
Boolean test `q`), a reachable deadlock (`Witness.deadlock`, a subtype
`{m // RReach … m ∧ ∀ t, ¬ Enabled t m}`). Their fields can be computed and
read back out of the proof term, which is how a tool such as pflow.xyz's
`pflow_lean` returns the trace it certified. Each has a `Prop` corollary
(`Witness.exists`) for use in further proofs.

A claim about *every* reachable marking (an invariant is conserved, a place is
bounded, no deadlock is reachable) stays a `Prop`: there is nothing to return
but the fact. The `∃` that remain in `Tense/` are of that kind: they quantify
over relations (a bisimulation exists) or occur inside universal statements,
and are not witnesses a caller extracts.

## Certificate lemmas (`Core/Certify.lean`)

pflow.xyz's `pflow_lean` MCP tool writes a file per net that imports only
`PflowLean.Core` and uses these lemmas; every side condition is a closed
`decide +kernel`. `PflowLeanTests/Certify.lean` holds one of each shape.


| Lemma | Turns | into |
|---|---|---|
| `isInvariant_of_invB` | a `decide`-checked Bool `y·C = 0` | `IsInvariant` |
| `LNet.wsum_reach` | an invariant | `y·m = y·m₀` on every reachable `m` |
| `LNet.reach_wsum_le` | an invariant `y ≥ c` with `y·m₀ ≤ K` | `c·m ≤ K` on every reachable `m` |
| `LNet.reach_le_of_invariant` | a semi-positive invariant with `y p ≥ 1` | a bound on place `p` |
| `FinNet.forall_reach` | `closed` + a Bool over the explored list | a theorem about every reachable marking |
| `FinNet.Witness.ofCheck` | a `decide`-checked run of a trace | a `Witness` (data) |

## Licence

Lean sources and tools: MIT ([LICENSE](LICENSE)). Models (`models/`) and prose
documents: CC0 ([CC0-1.0.txt](CC0-1.0.txt)), as in the book repository.

## `PflowLean/Core/InvariantLift.lean` — P-invariants lift across pushout along places

This is roadmap item **P4** (`PROOF-ROADMAP.md`) and the statement Appendix E
rests on: "P-invariants of a component are still derivable from the
composite's incidence matrix."

### Statement, in the book's notation

Let `C₁` (places `P₁` × transitions `T₁`) and `C₂` (`P₂` × `T₂`) be incidence
matrices, `C[p, t] = post(t)(p) − pre(t)(p)`. A P-invariant is `y` with
`yᵀC = 0`. Let `f : P₁ ⊔ P₂ → Q` identify places (the pushout of the place sets
along the shared boundary). The glued net has places `Q`, transitions
`T₁ ⊔ T₂`, and incidence `C[q, t] = Σ_{p : f p = q} C_i[p, t]`.

**Theorem (`invariant_lift`).** If `y₁ᵀC₁ = 0`, `y₂ᵀC₂ = 0`, and `y : Q → ℤ`
satisfies `y(f(inl p)) = y₁(p)` and `y(f(inr p)) = y₂(p)` (agreement on
identified places), then `yᵀC = 0` for the glued net.

Proof: for a transition from `N₁`,
`Σ_q y(q) · Σ_{f p = q} C₁[p,t] = Σ_p y(f p) · C₁[p,t] = Σ_p y₁(p) · C₁[p,t] = 0`
by reindexing the sum along `f`; symmetrically for `N₂`.

### How the Lean maps to the notation

| Notation | Lean |
|---|---|
| place set `P`, enumerated | a type `P` plus a list `L : List P` |
| `Σ_{p ∈ P} g p` | `sumOver L g := (L.map g).sum` (over `Int`) |
| transition `t` with `pre(t)`, `post(t)` | `Trans P := { pre post : P → Int }` |
| column `C[·, t]` | `Trans.col t p := t.post p - t.pre p` |
| net, i.e. the columns of `C` | `Net P := List (Trans P)` |
| `yᵀC = 0` | `IsInvariant L N y := ∀ t ∈ N, sumOver L (fun p => y p * t.col p) = 0` |
| pushforward of a column along `f` | `Trans.push L f t` — `pre' q = Σ_{p, f p = q} pre p`, same for `post` |
| glued net | `glue L₁ L₂ f N₁ N₂ := N₁.push (f ∘ inl) ++ N₂.push (f ∘ inr)` |
| "f is the pushout of the place sets" | `M : List Q` with `M.Nodup` and `∀ s, f s ∈ M` (every glued place is hit; enumeration has no duplicates) |

The crux lemma is `sumOver_reindex` (sum over fibres of `f` = sum over the
domain), proved by induction on the domain list, using `sumOver_ite`
(`Σ_{q ∈ M} [a = q]·h q = h a` for `M` duplicate-free and containing `a`).
`IsInvariant_push` is the one-component half; `invariant_lift` is the
two-component gluing; `IsInvariant_append` lets it chain to any number of
components.

### The Settle corollary

The three-party settlement cycle from Appendix E / pflow-jl
(`ch_ab`, `ch_bc`, `ch_ca`, each with `send` and `settle`, boundary places
the balances `a, b, c`) is built *by the `glue` definition*, not by hand:
`settle := glue ch_ab ch_bc ++ push ch_ca` over `Q6 = {a, b, c, pab, pbc, pca}`.

- `channel_ones` — `x + y + pend` is conserved on one channel (`decide`).
- `settle_ones_lifted` — `a + b + c + p_ab + p_bc + p_ca` is conserved on the
  cycle, **obtained from `channel_ones` by the theorem**.
- `settle_ones_decide` — the same fact checked directly on the six concrete
  transitions by `decide`; `settle_length : settle.length = 6`.

The two routes agreeing is the point: the theorem predicts exactly what
`is_p_invariant(cycle, ones(Int, 6))` checks in `pflow-jl`.

### What is and is not proved

Proved (no `sorry` anywhere):
- the reindexing lemma and the lift theorem for gluing along an arbitrary
  place identification `f : P₁ ⊕ P₂ → Q` (surjectivity is the hypothesis
  `cov`; injectivity is *not* required, so arbitrary quotients of places are
  covered, and `f` being a bijection recovers the disjoint union);
- the Settle instance both by lifting and by brute force.

Not formalised:
- the **pushout universal property** — `f` is any place map, and nothing here
  says it is initial among such maps; the theorem does not need it;
- gluing along **transitions** (EventLinks) — only places are identified;
- marking-level statements — `yᵀC = 0` is structural; "`yᵀm` is constant on
  reachable markings" is the standard consequence but is not stated here;
- the converse / liveness non-lifting counterexample (roadmap "Later").

Encoding choices worth knowing: `pre`/`post` are `Int`-valued (not `Nat`) so
one sum type serves everywhere; a place type is *any* type with an explicit
enumeration list, so no Fintype machinery is needed. The invariant is
relative to the enumeration `L`; for the concrete types `Ch`, `Q6` the lists
are complete and duplicate-free (`Q6.all_nodup`, `Q6.all_cov`).

## `PflowLeanTests/` — an elementary net, end to end

A worked example of the whole chain on one concrete net: a two-process mutual
exclusion lock (five places, four transitions), authored as a pflow.xyz
JSON-LD model and carried into Lean by a generator, not by hand.

| File | What it is |
|---|---|
| `models/mutex.jsonld` | the model; `@id` is its sealed CID `z4EBG9jDEBvfZbMNz1LJGxtA8E24q9oGdJpi5TKNRhGXDfQoAoV` |
| `models/mutex-renamed.jsonld` | the same net with other ids, listed in another order (CID `z4EBG9j2sQYA…`) |
| `models/mutex-nolock.jsonld` | the two processes without the lock (CID `z4EBG9jD5kRL…`) |
| `models/*.props` | extra `pflow verify` properties per model (the mutex claim) |
| `models/*.verify.json` | go-pflow's `pflow verify --json` report for each model, committed as a receipt |
| `tools/gen-examples.sh` | the pipeline: seal → verify → export; `--check` fails on drift, `--seal` writes a new CID into `@id` |
| `tools/pflow2lean.py` | the exporter (Python stdlib); refuses anything not elementary: colours, inhibitor arcs, weights ≠ 1, a capacity other than 1 or unset; `--bits` emits the certificate form used for tic-tac-toe |
| `PflowLean/Core/Finite.lean` | hand-written, general: `FinNet`, BFS with a soundness proof, reachability from a closed cover, 1-safety, home state, liveness, and P/T = elementary-net semantics on 1-safe nets |
| `PflowLeanTests/MutexNets.lean` | **generated, do not edit**: the three nets and their per-model `decide` checks |
| `PflowLeanTests/Elementary.lean` | hand-written: the library's general theorems applied to the mutex |

### Regenerate

```bash
tools/gen-examples.sh            # needs Go and python3; fetches pinned tools via the Go proxy
~/.elan/bin/lake build
tools/gen-examples.sh --check    # expect: "no drift"
```

The pipeline uses pflow's own tooling, pinned: pflow-xyz `cmd/cidprobe` at
`91e78dfa` (the Go sealer behind pflow.xyz's CIDs; `public/seal-cid.mjs`
gives the same three CIDs) and go-pflow `v0.36.0` `pflow verify`. pflow's
analysis of the mutex: 3 reachable states; bounded; every place ≤ 1;
deadlock-free; L4-live; `mutex:critA,critB`; P-invariants
`critA + critB + lock = 1`, `critA + idleA = 1`, `critB + idleB = 1`. For the
lock-free net it refutes the mutex property (4 states). The exporter copies
the state counts and invariants into Lean, where the kernel re-checks each.

### What is proved

Every statement is about all markings reachable under layer 2's step
relation, not about a list. Generated per model (`MutexNets.lean`, by
`decide`): the explored list is closed (so it *is* the reachable set,
`FinNet.reach_iff`), its size matches pflow's count, 1-safety, 0/1 arc
weights, and each pflow invariant's `yᵀC = 0` and initial value. In
`Elementary.lean`:

- elementary: `elementary` (1-safe), `marking_is_set`, `enabled_iff_en` (P/T
  enabling is the condition/event rule), `fire_is_set_update`;
- invariants conserved, by layer 7's `LNet.wsum_reach` (`inv_lock`, `inv_A`,
  `inv_B`), and the lock invariant also lifted from one process component by
  L1's `invariant_lift` (`inv_lock_lifted`);
- `mutex` from the lock invariant with no enumeration, and
  `mutex_by_enumeration`; `deadlock_free`; `home` (reversible); `live` (L4);
  `nolock_violates_mutex`;
- layer 7: a three-state `lockBackend` is `Backend.Correct`, decided
  (`lock_correct`), with `lock_accepts_iff` and `lock_mutex` as the library's
  corollaries; a backend with one wrong step is decided incorrect
  (`bad_not_correct`); the mutex and the lock-free net are not bisimilar
  (`not_bisimilar_nolock`);
- layer 8: the renamed copy has a different pflow CID (`cids_differ`) and the
  same `canon`, computed (`canon_renamed`) and predicted from an explicit
  renaming (`canon_renamed'`); the computed equality proves the two
  isomorphic (`iso_renamed`), hence bisimilar and trace-equivalent; the
  lock-free net is not isomorphic (`not_iso_nolock`).

No `sorry`, no new axioms, no `native_decide`. Axioms reported by
`#print axioms`: `propext`, `Quot.sound`, and `Classical.choice` where layer
7's decision, layer 8's enumeration or the `simp` proof of `toSet_fire` brings
it in. Build cost: `MutexNets.lean` about 1 s, `Elementary.lean` about 7 s
(mostly the kernel comparing 2,880 orderings per side for `canon_renamed`).

Not covered, as the module docstring explains: pflow's CID is not `canon`;
capacities are outside `LNet` (this net is proved never to reach them);
guards; layer 6a/6b composition beyond L1's invariant lift; the backend is
hand-written, not emitted by a pflow-rs code generator.

## `PflowLeanTests/` — tic-tac-toe, with win detection

The second worked example is pflow.xyz's own tic-tac-toe model: 31 places
(per cell `pij` empty, `xij`, `oij`; `x_turn`, `o_turn`; `win_x`, `win_o`),
34 transitions (18 moves, 16 win claims), 200 arcs, all of weight 1, no
inhibitor arcs, no capacities, one colour. A win claim reads its line's three
cells and consumes the turn token.

| File | What it is |
|---|---|
| `models/tic-tac-toe.jsonld` | the model, from pflow-xyz `examples/landing/tic-tac-toe.jsonld` at `91e78dfa` (MIT); `@id` is its sealed CID `z4EBG9j1YQFZEQBpCn3ZjdpAuXpPnrKSDF5YXsW3q86znPztEoh`, which pflow.xyz's `pflow_get` also serves. The upstream file also carries an `author` record added when it was saved; the committed copy drops that one field, because the CID was sealed without it (with it, the sealer gives `z4EBG9j9Vonu…`) |
| `models/tic-tac-toe.auto.json` | which transitions pflow's game search fires first: `x_win_`, `o_win_` (pflow-xyz `internal/gamesearch`, option `auto`, at `91e78dfa`) |
| `PflowLeanTests/BitNet.lean` | hand-written, general: 1-safe nets as bit masks, kernel-checked reachability **certificates** (`BitNet.certOK`, `reach_iff`), the priority guard for `auto` transitions, and `#decide_range` / `#decide_count`, which split a big kernel check into one declaration per chunk |
| `PflowLeanTests/GameNets.lean` | **generated, do not edit** (`pflow2lean.py --bits`): the net, its certificate as authored (7,144 markings) and with `auto` priority (6,420), each checked in 64 chunks, and pflow's 12 P-invariants |
| `PflowLeanTests/TicTacToe.lean` | hand-written: the board, the legal positions, and the theorems below |

### Two readings, and what the net counts

As authored, nothing forces a win claim: the player to move may play on.
That net reaches **7,144 markings** (pflow's count; the kernel re-checks it,
`authored_reach`), and some are not tic-tac-toe positions: X completes a row,
O plays on, and O completes a row too (`authored_reaches_illegal`). pflow's
own game search reads the model with the claims as `auto` transitions, which
fire before anyone moves; here that is a priority guard on layer 7's
`GStep`. That reading reaches **6,420 markings**, and their boards are
**exactly the 5,478 legal positions** (`auto_boards_iff_legal`, with the
count `legal_count`). The other 942 markings are the won positions after
their claim has fired: the same board, `win_x` or `win_o` marked, no turn
token. pflow's search fires the lowest-numbered enabled claim, while the guard
here lets any enabled claim fire; claims of one player lead to the same
marking, so the reachable sets agree, but that is an observation, not a
theorem here.

### What is proved

- **Win detection, sound and complete** (any guard, so both readings): at a
  reachable marking some X claim is enabled iff the board has an X line and
  it is O's turn (`x_win_detect`, `o_win_detect`); at any marking, claim `L`
  is enabled iff its three cells and the turn place are marked
  (`x_win_enabled_iff`, `o_win_enabled_iff`). In the game-search reading,
  before a win, the turn condition is automatic: a claim is enabled iff
  there is a line (`auto_x_win_exact`, `auto_o_win_exact`).
- **Turns alternate and the game stops** (any guard, from pflow's
  P-invariants via `LNet.wsum_reach`, no enumeration): `one_safe`,
  `x_moves_alternate`, `o_moves_alternate`, `o_cannot_open`, `one_winner`,
  `no_move_after_win`.
- **Legal positions**: `legal` is the textbook rule on boards, independent
  of the net; `legal_count` (5,478, counted by the kernel over all 3^9
  boards); `auto_legal` (every reached board is legal), `auto_complete`
  (every legal board is reached), `auto_boards_iff_legal`, `auto_reach`
  (6,420).

No `sorry`, no `native_decide`, no new axioms: `#print axioms` on every headline
theorem reports `propext` and `Quot.sound`, plus `Classical.choice` for
`auto_x_win_exact`, `auto_o_win_exact`, `legal_count`, `auto_complete` and
`auto_boards_iff_legal` (from `simp`/`omega` lemmas). Build cost, cold, on
valoper: `GameNets.lean` about 200 s, `TicTacToe.lean` about 490 s (mostly
the 81 + 27 board chunks and 64 certificate chunks); peak memory about
2.2 GB, of which about 1.6 GB is loading `import Lean` (for the chunking
commands).

### How it scales

`Finite.lean`'s list search and one `decide` over everything do not reach
this net: kernel memory is held per declaration, and a single declaration
over a few thousand states ran out of 6 GB. So the exporter searches and
emits a certificate (each marking with its depth, parent and transition), the
kernel checks it in chunks that are separate declarations, and
`Cert.check_of_cut` joins them. The board checks split the same way
(`#decide_count`, `#decide_range`). `FNet.canon` is brute force and is not
attempted on this net.
