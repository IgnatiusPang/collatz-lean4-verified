# Phase 76 — Bounded-Spread `k`-Swap Pinches & Macro-Step Cluster Automata (`NoNontrivialCycles` Follow-Up)

> **Parent guides:** [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) · [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) · [`phase75_m_infinity_probe_plan.md`](phase75_m_infinity_probe_plan.md) · [`../references.md`](../references.md)

## Context & Worktree Isolation

Phase 76 picks up the two highest-leverage live escape directions from [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) (`B-01`–`B-44`) designed to push unconditional uniform-in-`m` (`∀ m`) cycle exclusion past [Phase 75](phase75_m_infinity_probe_plan.md).

Whenever `main` has concurrent formalization work (such as [`tao_2019_formalization_plan.md`](tao_2019_formalization_plan.md)), execute Phase 76 in an isolated sibling worktree (`../collatz_lean_phase76` on branch `feat/phase76-spread-macro`) using the exact `.lake/packages` symlink + APFS `cp -Rc .lake/build` protocol documented in [`phase75_m_infinity_probe_plan.md`](phase75_m_infinity_probe_plan.md).

---

## Critical Pre-Audit: 1-Octave Syracuse Bridge vs. Post-`3m` Frontier

Before launching new labs, note how the two existing spread modules interact with `iterSyracuse`:
1. **Already Proved for Shortcut `T` ([`../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean`](../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean)):** Every nontrivial positive shortcut cycle has `M_shortcut > 3 * m_shortcut`, proved via threshold parity (`x < 2m ↔ odd x`), adjacency preservation (`SpreadOrbit.adj_step`), and a balanced Christoffel word argument (breaking on `3n - 1` at `{5, 7, 10}`, spread `2 ≤ 3`).
2. **Free 1-Octave Syracuse Warm-Up (`no_nontrivial_syracuse_one_octave_cycle`):** If an odd Syracuse cycle (`iterSyracuse`) has `x_odd_max < 2 * x_odd_min` (equivalently constant `bitLen` around every odd cycle vertex), every even shortcut step stays `≥ x_odd_min` and `M_shortcut ≤ (3(2 * x_odd_min - 1) + 1)/2 = 3 * x_odd_min - 1 < 3 * m_shortcut`. Hence **`∀ m`, no nontrivial Syracuse cycle has `x_odd_max < 2 * x_odd_min`** follows directly from [`../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean`](../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean).
3. **Why Track 1 Below Is Genuine New Territory ([`../CollatzAnalytic/CollatzAnalytic/SturmianDiscrepancyCycles.lean`](../CollatzAnalytic/CollatzAnalytic/SturmianDiscrepancyCycles.lean)):** Just above shortcut spread `3`, `1`-swap rational ghosts exist (`w54` at spread `3.00704 < 3 + 1/100`), proving spread `≤ 3 + ε` cannot force a `0`-swap balanced word. However, Phase 74 now unconditionally rules out all `1`-swap cycles (`OneSwapAndTightCycleLaws.lean`) and all `k ≤ 9` swap cycles (`TightUnifiedKSwapClosure.lean`)! Track 1 tests whether narrow post-`3m` spread (`2 m_0 ≤ M_odd < 4 m_0`) or bounded ambiguous-band defect count forces bounded swap distance `k ≤ 9`.

---

## Mandatory 5-Case Kill-Switch Gate

| Kill Switch | Target Witness | Required Failure / Separation Across Tracks 1–2 |
| :--- | :--- | :--- |
| **1. `+1` vs. `-1` Carry** | `3n - 1` (`5`, `17`) | Shortcut `{5, 7, 10}` has spread `2 ≤ 3`; Track 1 uses `3^A < 2^S` and `(2^S - 3^A) ∣ wordC`; Track 2 uses `+1` LTE `v₂(3^{ℓ_1} - 1)` |
| **2. `ℕ` vs. `ℤ[1/6]` Ghosts** | `w54` (spread `3.007`), `-5/7`, `B-40` | `k ≤ 9` closure (`TightUnifiedKSwapClosure.lean`) rejects `w54` via `(2^S - 3^A) ∣ wordC`; Track 2 enforces finite MSB `ℕ` cluster count |
| **3. `3n + 1` vs. `5n + 1`** | `5n + 1` (`13`, `17`) | `log₂ 5 > 2` breaks `(2, 3)` Padé (`κ = 14`), `3^A < 2^S` spread envelope, and `3^{ℓ_1} - 1` macro scaling |
| **4. Density-`1` Blindness** | Zero-density cycles (`B-06`) | All hypotheses and theorems are strictly pointwise (`∀ m ≥ 1`, `∀ x_min`) |
| **5. Odd Shift `d > 1`** | `3n + 13` (`211`, `131`) | Multi-bit `+13` breaks `3 x + 1` macro carry (`BiRadixCarrySystemAt`) |

---

## Primary Track 1 — Breaking the `3m` Shortcut / `2m_0` Syracuse Spread Wall (`ExcursionEnvelopeObject` → `TightUnifiedKSwapClosure`)

- **Warm-Up Deliverable:** Formalize `no_nontrivial_syracuse_one_octave_cycle` (`∀ m ≥ 1`, `x_odd_max < 2 * x_odd_min → trivial`) by reducing odd-cycle spread `< 2` to shortcut spread `< 3` in [`../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean`](../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean), and wire into [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean).
- **Core Hypothesis:**
  - Inside [`../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean`](../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean), `M ≤ 3m` gives zero ambiguous-parity states (`[2m, M] = ∅`).
  - When `M > 3m` with at most `c` ambiguous odd cycle vertices in `[2 m_0, M_odd]` (or shortcut spread `M ≤ (3 + δ) m` with bounded excursion spikes via [`../CollatzLean/ExcursionEnvelopeObject.lean`](../CollatzLean/ExcursionEnvelopeObject.lean)), test whether order-preserving adjacency propagation (`SpreadOrbit.adj_step`) traps swap distance `k ≤ 9` so [`../CollatzAnalytic/CollatzAnalytic/OneSwapAndTightCycleLaws.lean`](../CollatzAnalytic/CollatzAnalytic/OneSwapAndTightCycleLaws.lean) and [`../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean`](../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean) immediately eliminate the resulting parity word (killing `w54`-type ghosts).
- **Side B Red-Team:** Test phase-slip families `c' ++ c^(m-1)` (`SturmianDiscrepancyCycles.lean`) where spread remains near `3 + ε` while `m` and swap distance `k` grow arbitrarily. Determine whether `M ≤ (3 + ε) m` without an explicit defect bound `c` admits unbounded-swap rational cycles, yielding a universal Lean barrier if unbounded-`c` narrow-band ghosts satisfy all local order constraints.
- **Stage 1 Lab:** `simulations/discovery/post_three_spread_kswap_lab.py` (loop-free AST, exact `int`/`Fraction`, 5-foil checks).
- **Stage 2 Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/PostThreeSpreadCycles.lean` (Side A bounded-defect / post-`3m` exclusion wired into `BiRadixCarrySystem.lean`) or universal Side B spread-vs-swap barrier in `CollatzSynthesis/`.

---

## Primary Track 2 — Macro-Step ("Accelerated") Cluster-Length Register Automata (`ClusterCollisionCalculus` + `2`-Adic LTE)

- **Motivation:** Stateless `SymSeg` bit-segment transducers forget exact run/gap widths (`ℓ_i, g_i ≥ 1`) inside `.var b`, which makes finite-state transducers vulnerable to conveyor-belt saturation once `K` grows.
- **Core Hypothesis:** Track symbolic cluster-length vectors `(ℓ_1, g_1, …, ℓ_K)` representing `1^{ℓ_1} 0^{g_1} … 1^{ℓ_K}` paired with finite collision-boundary bits:
  1. Using [`../CollatzLean/ClusterCollisionCalculus.lean`](../CollatzLean/ClusterCollisionCalculus.lean) (`ClusterTape.iterIsolated`), collapse all `ℓ_1` odd steps of the bottom cluster into **one macro-transition**, shrinking `g_1` by `ℓ_1 + e_1` while scaling upper clusters by `3^{ℓ_1}`.
  2. Clamp `e_1 = v₂(3^{ℓ_1} - 1) ≤ log₂(4 ℓ_1)` via `two_pow_dvd_three_pow_sub_one_le` ([`../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean`](../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean)) and bound total cycle ratios via floor-free `κ = 14` Padé (`three_pow_le_gap_mul_tight` in [`../CollatzAnalytic/CollatzAnalytic/TightConstantCompanions.lean`](../CollatzAnalytic/CollatzAnalytic/TightConstantCompanions.lean)).
  3. Solve the resulting affine-length + logarithmic-LTE transition graph as a Presburger / ILP feasibility problem preserving exact inter-cluster length invariants across collisions.
- **Side B Red-Team:** Search via Farkas / integer programming whether post-collision carry splitting `3^{ℓ_1} · (2^{ℓ_2} - 1) + (3^{ℓ_1} - 1)/2^{e_1}` can regenerate a `K`-cluster template on an explicit `ℕ` or `ℤ[1/6]` orbit (`3n - 1`, `5n + 1`, `3n + 13`, `-5/7`).
- **Stage 1 Lab:** `simulations/discovery/macro_cluster_register_lab.py` (loop-free AST, exact `int`, `scipy.optimize.linprog(..., method="highs")` / `sympy`).
- **Stage 2 Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/MacroClusterCycleExclusion.lean` (Side A uniform `K`-cluster macro exclusion with `> 2^27` non-vacuity witness) or universal Side B macro-splitting barrier in `CollatzSynthesis/`.

---

## Reserve Frontiers (Retained for Phase 77+)

1. **Reserve A — Strict `{0, 1}` Finite-Degree Clamping of `((X + 1)^A - X^S) P_{x_0}(X) + W(X) = (2 - X) C(X)`:** Direct escape of `B-30`, `B-35` ([`../CollatzSynthesis/CollatzSynthesis/PolyConePositivityBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/PolyConePositivityBarrier.lean)), and `B-44` ([`../CollatzAnalytic/CollatzAnalytic/HigherOrderHornerSyzygyBarrier.lean`](../CollatzAnalytic/CollatzAnalytic/HigherOrderHornerSyzygyBarrier.lean)), clamping `deg P = bitLen(x_0) - 1` via `κ = 14` together with top/bottom `{0, 1}` carry-termination bounds (`2`-adic infinite ghosts fail finite degree).
2. **Reserve B — Closed-Cycle Amortized Carry Discharging:** Direct escape of open-orbit whip barriers `B-09`, `B-23`, `B-28`, `B-29` ([`../CollatzSynthesis/CollatzSynthesis/PreMersenneWhipBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/PreMersenneWhipBarrier.lean)), coupling [`../CollatzLean/TropicalV4Cert11.lean`](../CollatzLean/TropicalV4Cert11.lean) (`popcount ≤ 11` drops in `≤ 9` steps above `2^27`) with the closed-loop `mod 3^{2m}` assembly cost of streak refills and `ℕ` MSB finiteness (avoiding `B-18` `c[19]` telescoping).

---

## Execution Gates, Verification & Re-Plan Triggers

1. **Checkpoint After Stage 1 Labs:** Complete both AST-clean Python labs in `simulations/discovery/` and lock Side A vs. Side B deliverables before writing Lean modules.
2. **Kernel & Ledger Standards:**
   - Strictly separate packages (`CollatzLean/` Mathlib-free; `CollatzAnalytic/` and `CollatzSynthesis/` built `--offline`, no `lake clean`, no `-j`); leave [`../CollatzLean/WideTightGapPartition.lean`](../CollatzLean/WideTightGapPartition.lean) untouched.
   - Zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, explicit `> 2^27` non-vacuity witnesses, `#print axioms` check (`[propext, Classical.choice, Quot.sound]`), and `python3 simulations/barriers/ledger_sync_check.py` passing if any new barrier is appended to [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) and [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean).
3. **Re-Plan Triggers:**
   - If Track 1 shows bounded ambiguous-zone defect `c` still fails to bound swap distance `k` (because an ambiguous peak permutes far-apart `1`s cleanly modulo `S`), switch Track 1 from `k`-swap count to total prefix discrepancy (`TwoSwapCycles.k_swap_drift_discrepancy_bound`).
   - If Track 2 macro-collisions split `ℓ_2` into unboundedly many small runs inside one transition, restrict Track 2 to `e_1 > g_1 - ℓ_1` separated vs. bounded-overlap collision classes first.

<!-- APAF Bioinformatics | phase76_spread_and_macro_automata_plan.md | Approved | 2026-11-30 -->
