# Phase 74 — Four-Track Probe of the `m = ∞` Cycle Gap (Uniform-in-`m` & `BiRadixCarrySystem`)

> **Parent guides:** [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) · [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) · [`phase67_m_infinity_probe_plan.md`](phase67_m_infinity_probe_plan.md) · [`phase73_biradix_health_and_tilt_plan.md`](phase73_biradix_health_and_tilt_plan.md)

## Context & Ground Rules

From `main` (`a7cf69a`, post-`v1.0.0` public release), `BiRadixCarrySystem` is the canonical single-version object (`BiRadixState` data layer, split `Phase61Record`–`Phase64Record` / `CrossFiberRecord` structures, `nontrivial_cycle_profile`, `syracuse_cycle_long_runs`, computed parametric audit, and `B-42` tilt barrier). Barrier **`B-40`** (`KappaScalingMetaBarrier.lean`) already establishes that computational floor + linear-form exponents `κ` + rational size laws hit an `O(log X₀)` circuit ceiling (`m ≤ 34`), so grinding `m = 35, 36, ...` is out of scope. Instead, Phase 74 targets **uniform-in-`m` (`∀ m`)** exclusions and sharp barriers cleared against **`B-01`–`B-42`**.

**Mandatory Repo Gates:**
1. Read [`../AGENTS.md`](../AGENTS.md), [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) (`B-01`–`B-42`), and [`.agents/skills/collatz-kill-switches/SKILL.md`](../.agents/skills/collatz-kill-switches/SKILL.md) first.
2. **Double-Sided Protocol:**
   - **Side A (Prove True):** exact `rfl`/`decide` certificate + symbolic `∀ n : ℕ` soundness + explicit `> 2^27` non-vacuity witness; wire into [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean).
   - **Side B (Find Contradiction / Disprove):** actively red-team with `3n - 1` (`5, 17`), `5n + 1` (`13, 17`), `3n + 13` (`131, 211`), and `ℤ[1/6]` ghosts (`-5/7`, `w10`, `c[19]`); run CRT / `ℕ`-realizability triage; formalize any genuine obstruction as a universal `∀` Lean Barrier Theorem (`B-43+`), append it to [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md), update [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean), and run `python3 simulations/barriers/ledger_sync_check.py`.
3. Respect 3-package separation (`CollatzLean/` Mathlib-free, `CollatzAnalytic/` and `CollatzSynthesis/` built `--offline`, no `lake clean`, no `-j`), zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, loop-free AST in `simulations/discovery/*.py`, zero local home-directory paths, zero raw URLs outside [`../references.md`](../references.md). Do **not** touch `CollatzLean/WideTightGapPartition.lean`.

---

## Mandatory Kill-Switch Gate (4 Foils + `3n + 13`)

| Kill Switch | Required Failure Mode | Concrete Check Across Tracks 1–4 |
| :--- | :--- | :--- |
| **1. `+1` vs. `-1` (`3n - 1`)** | Must fail at `5` / `17` | `5, 7` stay in `onesRuns ≤ 2` (`17` in `≤ 3`); `5` is balanced (`D < 0`); `3n - 1` breaks `3^A < 2^S` |
| **2. `ℕ` vs. `ℤ[1/6]` ghosts** | Must fail on `-5/7`, `w10`, `c[19]` | Tracks 1–2 enforce exact `ℕ` binary carries or `D ∣ wordC`; Tracks 3–4 test explicitly against `w10`/`c[19]` ghosts |
| **3. `3n + 1` vs. `5n + 1`** | Must fail at `13` / `17` (`log₂ 5 > 2`) | `{13, 33, 83}` lives inside `onesRuns ≤ 3` (making `K = 3` the first run-bound breaking on `5n + 1`); Tracks 2–4 enforce `3^A < 2^S` |
| **4. Density-`1` blindness** | Pointwise (`∀` cycles), not a.e. | Every target constrains every individual cycle vertex or parity word `w` |
| **5. Odd shift `3n + 13`** | Must fail at `211` / `131` | `211 = 11010011₂` (`onesRuns = 3`), `131 = 10000011₂` (`onesRuns = 2`); breaks on `d = 1` integrality (`13 ∤ 211`) |

---

## Track 1 — `onesRuns ≤ 3` Cycles for All `m` (Extends `BoundedOnesRunsCycle`)

- **Why first:** Self-contained, and **`K = 3` is the first threshold where `5n + 1` has a cycle (`{13, 33, 83}`)** and `3n + 13` enters (`211`, `131`), forcing both `+1` carries and `3 < 4` contraction.
- **Starting point:** [`../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsCycle.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsCycle.lean) (`K = 1, 2` proved for all periods; `K = 3` open).
- **Lab:** `simulations/discovery/bounded_ones_runs_k3_lab.py` (loop-free, exact `int`):
  - **Side A:** Symbolic block-transition analysis of 3-run odd integers `1^{p1} 0^{g1} 1^{p2} 0^{g2} 1^c` under `syracuseStep`, searching for a finite-step exit tree out of `onesRuns ≤ 3` plus exact enumeration of all small fallers.
  - **Side B:** Hunt infinite self-sustaining `onesRuns ≤ 3` orbits or verify exit failure modes on `3n - 1` (`17`), `5n + 1` (`13 → 33 → 83 → 13`), `3n + 13` (`131, 211`), and `ℤ[1/6]` ghost `-5/7`.
- **Lean deliverable:** Extended in [`../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsThree.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsThree.lean) (**Side A closed, 2026-11-30**): symbolic 4-state bit-segment carry transducer (`SymSeg`, `symMul3Add`, `verifyExit_k1`/`_k2`/`_k3`, zero `ofReduceBool`) proves `onesRuns_le_three_exit_or_one` (`j ≤ 22`) and `no_nontrivial_syracuse_cycle_onesRuns_le_three` (`∀ m`), wired into `UniformCycleLaws.ones_runs_three` and `BiRadixCarrySystem.syracuse_cycle_four_runs` in [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean), with all dynamic foils (`3n - 1` `17`, `5n + 1` `13` & `17`, `3n + 13` `211`) and `> 2^27` non-vacuity (`2^30 - 11 = 1073741813`) kernel-checked.

---

## Track 2 — Unconditional `k`-Swap Closure & Discrepancy-`2` Integrality (`B-40` Direct Attack)

- **Why second:** Probes the boundary immediately adjacent to `B-40`'s balanced-ghost killer witness.
- **Starting points:** [`../CollatzAnalytic/CollatzAnalytic/QuasiBalancedRhinGap.lean`](../CollatzAnalytic/CollatzAnalytic/QuasiBalancedRhinGap.lean) (currently uses the older `S^85` `unconditionalKSwapCutoff`, not updated to Phase 69's `κ = 14`, `15·10^55` constant) and [`../CollatzAnalytic/CollatzAnalytic/SturmianDiscrepancyCycles.lean`](../CollatzAnalytic/CollatzAnalytic/SturmianDiscrepancyCycles.lean) (finite unbalanced ghosts only).
- **Lab:** [`../simulations/discovery/discrepancy2_integrality_lab.py`](../simulations/discovery/discrepancy2_integrality_lab.py) (**Stage 1 lab complete, 2026-11-30**):
  - **Part A (Side A upgrade):** Using `m ≤ 34` (`S_lo = 70`) + `tightKSwapCutoff`, all-`S` unconditional `(k, D₀)` closure jumps from `k ≤ 6` (`(1, 30)..(6, 0)`) to **`k ≤ 9`**: `(1, 41), (2, 18), (3, 11), (4, 7), (5, 4), (6, 3), (7, 1), (8, 0), (9, 0)` (no new wedge theorems needed; same `(c[7], c[8])` + `(c[9], c[10])` structure).
  - **Part B (Discrepancy `≤ 2`, unbounded swaps):** Exhaustive `S = 5..16` scan finds `0` `D ∣ wordC` solutions (swaps reach `3` by `S = 14`); infinite phase-slip `c' ++ c^(m-1)` and half-perturbed `(c')^(m//2) ++ c^(m - m//2)` on `(5, 3)` (`m ≤ 21`) and `(8, 5)` (`m ≤ 15`) keep `disc = 2`, pass `5 ∣ D ∧ 5 ∣ wordC`, and have `0` `D ∣ wordC` hits.
- **Lean deliverable:** Closed in [`../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean`](../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean) (**Side A closed, 2026-11-30**): upgrades `m ≤ 34` (`S ≤ 69` trivial via `no_nontrivial_cycle_m_le_34_unconditional` / `circular_k_swap_le_69_trivial_classification`) + `tightKSwapCutoff` into `k_swap_all_S_closed_tight_unconditional` across all `S : ℕ`, verifying all 9 regimes `(1, ≤41)..(9, 0)` with pure-kernel `decide` + circular `k = 4, D₀ ≤ 3` & balanced `k = 7` classifications, and wired into `BiRadixCarrySystem.UniformCycleLaws.k_swap_tight` / `periodic_k_swap_tight`.

---

## Track 3 — Diagnosing the Phase 72 `Φ_5` Zero-Class Thinning (`121` vs. `448`)

- **Why third:** Fast diagnostic determining whether the Phase 72 thinning in [`../simulations/discovery/phi5_deficit_distribution_lab.py`](../simulations/discovery/phi5_deficit_distribution_lab.py) is a genuine new arithmetic bias in `wordC mod D` or pure archimedean / dynamical skew.
- **Lab:** [`../simulations/discovery/phi5_thinning_mechanism_lab.py`](../simulations/discovery/phi5_thinning_mechanism_lab.py) (**Stage 1 lab complete, 2026-11-30**):
  - **Findings:** `E[wordC]` exceeds `n_cap · Φ_5` (`4.2×` at `A/S = 0.389`, `13.5×` at `0.611`), yet the sharp `A/S` gradient (`obs / E_unif = 0.047` for `A/S < 0.45`, `0.251` for `[0.45, 0.55)`, `0.773` for `[0.55, log₂3⁻¹)`, peaking at **`13` vs. `10.06` (`1.293×`)** at `(18, 11)` `A/S = 0.611`) comes from coupling `Φ_5 ∣ wordC` to `T_q(n) = (3n + q)/2 | n/2` return dynamics: at low `A/S`, `n_cap < q` and `T_q` trajectories returning into `[1, n_cap]` collapse over a `~200,000+` range (`0` hits out of `26.42` expected at `(18, 7)`), whereas near critical slope `A/S ≈ 0.61` (`n_cap = 781,132 ≈ 9.2·q`) the thinning vanishes completely. No hidden Collatz-relevant congruence obstruction remains.
- **Lean deliverable:** Diagnostic closed cleanly via lab (no standalone barrier needed).

---

## Track 4 — Envelope Closed-Walk Repetition Bounds (Wall 3 Open Escape Beyond `B-34`)

- **Why fourth:** Tests Wall 3's open archimedean escape without duplicating `B-31`/`B-34`.
- **Starting points:** [`../CollatzLean/ExcursionEnvelopeObject.lean`](../CollatzLean/ExcursionEnvelopeObject.lean) (`cycle_start_envelope`, `ExcursionEnvelopeLaws`) and [`../CollatzLean/OverflowDropShield20.lean`](../CollatzLean/OverflowDropShield20.lean) (`27,328` unshielded `W = 20` residues).
- **Lab:** [`../simulations/discovery/envelope_walk_repetition_lab.py`](../simulations/discovery/envelope_walk_repetition_lab.py) (**Stage 1 lab complete, 2026-11-30**):
  - **Side A:** At `W = 16, r₀ = 27` (`t = 12, q = 233`), rising edge `e = 3` (`3^{12} / 2^{19} = 1.01364 > 1`) has consecutive repetition cap `r_max = 204` inside envelope `R = 16`, and `205` repetitions on an explicit `3912`-bit integer `> 2^28` exceed `16` (`spread = 16.086 > 16`).
  - **Side B:** Pairing rising (`e = 3`) and falling (`e = 4`, `3^{12} / 2^{20} = 0.50682`) edges on the same residue `r₀ = 27` yields alternating walks of lengths `L = 2, 4, 6, 8` (`24..96` odd steps, `max_consec_rep ≤ 6`) keeping `spread = 1.9731 ≤ 4`, each realized by explicit integers `n₀ > 2^28` (`56..170` bits). Thus bounding single-walk repetition leaves 2-walk alternating residue walks completely open inside a fixed envelope.
- **Lean deliverable:** Closed in [`../CollatzSynthesis/CollatzSynthesis/OverflowWalkRepetitionBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/OverflowWalkRepetitionBarrier.lean) (**Side A + Barrier `B-43` closed, 2026-11-30**): Side A proves `overflow_consec_rising_repetition_cap` + `overflow_step_27_w16_rising_bound` (`r ≤ 204` for `W = 16, r₀ = 27, e = 3, R = 16`); Side B proves universal **`B-43`** (`overflow_multi_walk_realizable` / `overflow_multi_walk_ap`) and exhibits `alternating_two_walk_envelope_evasion_above_2_28` (`n₀ > 2^28`, `[edgeRise27, edgeFall27]`, `n₂ < n₀ < n₁ < 2·n₂`), synced across [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) and [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean).

---

## Execution Gates & Definition of Done

1. Run each **loop-free exact Python lab first** (AST-verified, all 5 foils checked) and **pause for owner checkpoint** before writing Lean.
2. **Lean formalization:** Zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, explicit `> 2^27` non-vacuity witness, strict 3-package separation (`CollatzLean` Mathlib-free; `CollatzAnalytic` / `CollatzSynthesis` built `--offline`, no `lake clean`, no `-j`).
3. **Sync:** Wire Side A results into [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean); wire any Side B universal barrier into [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) and [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean), and run `python3 simulations/barriers/ledger_sync_check.py`.
4. Commit and push to `origin/main` only when the owner asks.

<!-- APAF Bioinformatics | phase74_m_infinity_probe_plan.md | Approved | 2026-11-30 -->
