# Phase 65 — Combined plan: raise the zero-assumption `m` record **and** probe the three walls

## Context

Two programmes, merged at your request:

- **Track A (cycle record):** raise the largest `M` for which "no nontrivial cycle with `≤ M` circuits" holds with no `SieveFloor` hypothesis. Today `M = 26` (kernel-proved `2^27` sieve); `m ≤ 29` is proved only under `SieveFloor (2^28)`.
- **Track B (three walls):** Wall 1 (Erdős `2^H` in base 3 via Bridge 1), Wall 2 (all-roots Galois resultant via Bridge 2), Wall 3 (bidirectional `(2, 3)` transfer automaton via Bridge 3). Each touches an open problem, so the deliverable is a tested intermediate theorem or a machine-checked barrier.

Honest scope: `m ≤ 111` is not reachable here (it needs a `2^71` floor or new mathematics). I state a prediction for every speculative item so results can be judged against it. If a lab contradicts a prediction in the favourable direction, I stop and tell you before spending Lean effort, because priorities would change.

## Universal loop (every item that proposes a new mechanism)

1. Exact Python lab (`int` / `Fraction` / `sympy`, loop-free AST) under `simulations/`.
2. `BARRIER_LEDGER.md` check + four-foil table (`3n − 1` at 5/17, ghost `−5/7`, `5n + 1` at 13/17, pointwise).
3. ℕ-realizability triage of any LP infeasibility.
4. Formalise the winning side with a `> 2^27` witness, or a universally quantified barrier (`B-30+`) appended to the ledger in the same turn.

## Step 0 — Sync

Another session edited the tree after my Phase 64 work (`SignedBivariateCarryStokes.lean`, `OverflowTapeAncestorBridge.lean`, `CarryWangSystemV6.lean`, the v6 lab, docs). `git status` / diff, rebuild all three packages, re-run audits, re-read the four skills and the ledger. Nothing from that session is redone.

---

## Track A — cycle record

### A1. Solver first: `simulations/certificates/primitive_hercher_opt.py`
For each `m ∈ [1, 111]`: the sieve floor `X_req(m)` needed by (a) the current cascade, (b) + pairwise-distinctness repulsion, (c) + `mod 2^20` minimum filtering; and the largest `m₀` closable with no stream sieve. This table gates A3–A5.
*Prediction:* (b) and (c) change `X_req` negligibly — repulsion matters only when `r · 2^{a+1}` is comparable to `x_min ≥ 2^27`, and the `mod 2^20` filter restricts residues, not size.

### A2. Kernel floor `2^28` → unconditional `m ≤ 29` (the item with a known payoff)
- Generator `simulations/certificates/stream_sieve_268m_gen.py`: Python mirror of `fastStreamQ8_15`; must reproduce the 134M tree (168,807 leaves) before emitting anything. No generator for the existing sieves is in the repo, so this is new.
- `CollatzLean/StreamSieve268MA…`: `rfl` shards of ≤ 5,040 leaves with scoped `maxHeartbeats` / `maxRecDepth`, reusing `fastStreamQ8_15_sound` (`StreamSieve33M.lean:311`) at depth 24 and the public glue lemmas in `StreamSieve134MA.lean:14-41`. Stay on `Nat` (kernel GMP acceleration); no `UInt64` bytecode.
- `collatz_verified_up_to_268435456`; new `CollatzLean/SieveFloor28.lean` with `sieveFloor_two_pow_28 : SieveFloor (2 ^ 28)`; Analytic `no_nontrivial_cycles_le_twenty_nine_circuits` via the existing `sieve2_28_no_nontrivial_cycles_le_29`.
- Time one shard first. If total kernel time is impractical, stop and report numbers. If cheap, repeat at `2^29` against the A1 table.

### A3. Structural theorems (all true, all cheap)
- `CollatzLean/CircuitSUnitExact.lean`: exact `m`-circuit numerator formula linking `ValidCircuits` to `runClusterSUnitSum`.
- `CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean`: `cycleSUnitTerms`, `¬ HasVanishingSubsum` for all `m ≥ 1`, `x₀ ≥ 1` (reusing `SignedSUnitTerm` / `evalSUnitSum`, `EffectiveMultiTermSUnit.lean:631-637`). Docstring states the limit: this removes the `B-26` degeneracy objection but gives no effective bound.
- Cycle-minimum `mod 2^20` survivor theorem beside `AdaptiveCarrySieve20.lean`.
- `PrimitiveCycleReduction.lean` and the 2-adic / 3-adic LTE lemmas only if A1 or A5 shows they buy something (they restate circuit determinism).

### A4. Sieve-free small `m`
`CollatzAnalytic/CollatzAnalytic/SieveFreeSmallMCycles.lean`: `no_nontrivial_two_circuit_cycles_sieve_free`, importing no `StreamSieve*` module. Three regimes: Rhin `κ = 14` for large `A`, convergent gaps for mid `A`, finite enumeration for small `A`. `m = 3` if the A1 table says it is cheap.

### A5. "One low hill + giant hills" lab
`simulations/discovery/few_low_hills_sunit_lab.py`: does `ScalePeel` reduce that configuration to a few-term equation?
*Prediction:* no; expect an explicit family of words where every peel chain leaves a residual `≥ D`, formalised as a barrier.

---

## Track B — three walls

### B3 (first). Overflow output lock + backward `3^k` ancestor automaton
- *Certain:* `overflow_output_mod_three_pow_lock` in `CollatzLean/OverflowTapeAncestorBridge.lean`: `2^e * iterSyracuse t (2^W * u + r0) ≡ q_{r0} (mod 3^t)` for every `u`, from `overflow_carry_transfer`.
- *Prediction:* the lock constrains the pair `(e, output residue)`, not the output alone. Since `2` is a primitive root mod `3^t` and `e = v_2(3^t u + q)` varies with `u`, the output probably visits every unit class; pruning "for all `u`" will remove few or no residues, leaving a congruence on `e` per target.
- *Lab* `simulations/discovery/bidirectional_23_automaton_lab.py`: backward ancestor sets mod `3^k` (`k = 1..4`) for `2^B − 1`, `preMersenneSeed m`, high-popcount states; forward data for the 31,731 unshielded `W = 20` residues; Farkas LP on the coupled `(r mod 2^W, s mod 3^k)` graph with CRT triage above `2^27`.
- *Formalise:* the lock lemma regardless; then a kernel-certified pruning theorem, or the barrier "every unit class mod `3^t` is realised by some `u`".

### B2. All-roots Galois resultant
- *Certain:* `D ∣ Res((X+1)^A − X^S, W_d)` on any cycle.
- *Prediction:* no information beyond `D ∣ wordC`: in `ℤ[X]/(F)`, `(2 − X) ∣ W_d` iff `D ∣ W_d(2)`. Gains must come from coefficient constraints, not from more roots.
- *Lab* `simulations/discovery/galois_resultant_lab.py`: exact resultants over small and medium words, `ghostWord57`, `[5,7,10]`, the `5n+1` cycle; root-spectrum split at ≥ 180 digits.
- *Formalise* (`CollatzAnalytic`, beside `GaloisCycleHeightBounds.lean`): the divisibility theorem, and the equivalence `(∃ P C, F * P + W = (2 − X) * C) ↔ D ∣ W.eval 2` as a barrier if the lab confirms.

### B1. Erdős `2^H` in base 3
- *Lab* `simulations/discovery/erdos_base3_stokes_lab.py`: `H ≤ 200`, real `2^H` versus fake `{0,1}`-trit words matching mod `3^k`; `(1,1)` moments, `X = −1`, `Y = ω`; must admit `H ∈ {0,1,2,3,4,8}` and break under `(2,3) → (2,4)`.
- *Prediction:* finite-order `(1,1)` moments do not separate fakes from real powers.
- *Formalise* next to `erdos_two_pow_base3_stokes_23` (`BivariateCarryStokes.lean`): a 3-adic restriction on `H`, or the moment barrier.

---

## Execution order

`0 → A1 → A2 (timing probe, then full) → B3 → B2 → A3 → A4 → B1 → A5 → wiring and docs`.
A2's kernel builds run in the background while the labs proceed. After each item I report result versus prediction.

## Expected outcome

- Likely: unconditional `m ≤ 29`; the `X_req(m)` table; A3 theorems; the B3 lock lemma; sieve-free `m = 2`; one to three new barriers (`B-30+`).
- Possible: `2^29` and a few more `m`; sieve-free `m = 3`; a small positive pruning result on Wall 3.
- Unlikely: a closure on any wall, or anything from A5 beyond a barrier.

## Verification

- Every generator self-checks against known data before emitting; every new script passes the loop-free AST gate (labs require a Python environment with `sympy` installed).
- `lake build` in root, `CollatzAnalytic/`, `CollatzSynthesis/` (never `lake clean`); `lake env lean <Root>.lean | grep -E "sorryAx|ofReduceBool"` empty for all three.
- `#print axioms` on `sieveFloor_two_pow_28`, `no_nontrivial_cycles_le_twenty_nine_circuits` and each new barrier shows only `[propext, Classical.choice, Quot.sound]`.
- Ledger row in the same turn as any barrier; `README.md`, `notes/COLLATZ_PLAN.md`, `notes/Objects_List.md`, `simulations/README.md` updated.
- No commit unless asked.
