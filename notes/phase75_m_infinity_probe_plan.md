# Phase 75 — Three-Track Probe of `m = ∞` Bounded & Periodic Orbits (`SymSeg`, `x_min` LTE–Padé, Dual `(2, 3)` LTE)

> **Parent guides:** [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) · [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) · [`phase74_m_infinity_probe_plan.md`](phase74_m_infinity_probe_plan.md) · [`../references.md`](../references.md)

## Context & Ground Rules

From `main` (`7080700`), the post-Phase-74 baseline already includes:
- [`../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsThree.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsThree.lean) and [`../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsFour.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsFour.lean): `SymSeg` (`fix b | var b`) closures ruling out all nontrivial Syracuse cycles (`∀ m`) with `onesRuns ≤ 3` (`j ≤ 22`) and `onesRuns ≤ 4` (`j ≤ 69`).
- [`../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean`](../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean): `k ≤ 9` unconditional multi-regime `k`-swap closure (`m ≤ 34 ⇒ S ≥ 70` + `tightKSwapCutoff`).
- [`../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean`](../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean): `two_pow_dvd_three_pow_sub_one_le` (`2^b ∣ 3^x - 1 ⇒ 2^b ≤ 4x`), unconditional `popcount(3^x) ≤ 3 ↔ x ∈ {0, 1, 2, 4}`, and `three_two_lsb_clamp`.
- [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean): canonical `{2, 3, ∞}` coherent engine (`BiRadixCycleOrbit`, `UniformCycleLaws`, `TwoThreeLaws`, `ParametricFieldAudit`).
- Registered barriers **`B-01`–`B-44`** in [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) and [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean), including [`../CollatzSynthesis/CollatzSynthesis/OverflowWalkRepetitionBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/OverflowWalkRepetitionBarrier.lean) (`B-43`) and [`../CollatzAnalytic/CollatzAnalytic/HigherOrderHornerSyzygyBarrier.lean`](../CollatzAnalytic/CollatzAnalytic/HigherOrderHornerSyzygyBarrier.lean) (`B-44`).

**Mandatory Repo Gates:**
1. Read [`../AGENTS.md`](../AGENTS.md), [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) (`B-01`–`B-44`), and [`../.agents/skills/collatz-kill-switches/SKILL.md`](../.agents/skills/collatz-kill-switches/SKILL.md) first.
2. **Double-Sided Kernel Audit:**
   - **Side A (Prove True):** exact integer/rational certificate via `rfl`/`decide` + symbolic `∀ n : ℕ` soundness + explicit `> 2^27` non-vacuity witness; wire into [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean).
   - **Side B (Find Obstruction / Disprove):** red-team against `3n - 1` (`5, 17`), `5n + 1` (`13, 17`), `3n + 13` (`131, 211`), and `ℤ[1/6]` ghosts (`-5/7`, `c[19]`, `B-40`); run `ℕ`-realizability triage; formalize any genuine obstruction as a universal `∀` Lean Barrier Theorem (**`B-45+`**), append to [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md), update [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean), and run [`../simulations/barriers/ledger_sync_check.py`](../simulations/barriers/ledger_sync_check.py).
3. Respect the 3-package architecture (`CollatzLean/` Mathlib-free, `CollatzAnalytic/` and `CollatzSynthesis/` built `--offline` with zero `lake clean` and zero `-j`), zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, loop-free AST in `simulations/discovery/*.py`, zero raw URLs outside [`../references.md`](../references.md), and leave [`../CollatzLean/WideTightGapPartition.lean`](../CollatzLean/WideTightGapPartition.lean) untouched.

---

## Concurrent `git worktree` Setup, Build Isolation & Merge Protocol

Because concurrent formalization work (such as [`tao_2019_formalization_plan.md`](tao_2019_formalization_plan.md)) edits `main` directly, running Phase 75 in the same checkout creates three hazards:
1. **`.lake/build` lock contention** between simultaneous `lake build` invocations.
2. **Broken umbrella imports** in [`../CollatzAnalytic/CollatzAnalytic.lean`](../CollatzAnalytic/CollatzAnalytic.lean) or [`../CollatzSynthesis/CollatzSynthesis.lean`](../CollatzSynthesis/CollatzSynthesis.lean) halting the other session mid-compile.
3. **Interleaved shared-registry edits** across [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md), [`../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean), and [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean).

Use a sibling git worktree with read-only `.lake/packages` symlinks and macOS APFS copy-on-write (`cp -Rc`) clones of `.lake/build` (zero Mathlib rebuild, ~2 seconds):

### 1. Create the Isolated Worktree (Run from Repo Root on `main`)

```zsh
git worktree add -b feat/phase75-m-inf ../collatz_lean_phase75 main

for pkg in . CollatzAnalytic CollatzSynthesis; do
  mkdir -p "../collatz_lean_phase75/$pkg/.lake"
  [ -d "$pkg/.lake/packages" ] && ln -s "$PWD/$pkg/.lake/packages" "../collatz_lean_phase75/$pkg/.lake/packages"
  [ -d "$pkg/.lake/build" ] && cp -Rc "$pkg/.lake/build" "../collatz_lean_phase75/$pkg/.lake/build"
done
```

### 2. Develop & Build Incrementally Inside the Worktree

```zsh
cd ../collatz_lean_phase75

# Stage 1 labs (exact Python, loop-free AST)
python3 simulations/discovery/symseg_conveyor_belt_all_k_lab.py
python3 simulations/discovery/xmin_two_cluster_lte_lab.py
python3 simulations/discovery/dual_lte_senge_straus_32_lab.py

# Stage 2 incremental Lean builds (NEVER pass -j or run lake clean)
(cd CollatzAnalytic && lake build --offline)
(cd CollatzSynthesis && lake build --offline)
python3 simulations/barriers/ledger_sync_check.py
```

### 3. Sync with `main`, Merge Back & Clean Up (When Owner Requests)

```zsh
# Inside ../collatz_lean_phase75: pull concurrent main updates and resolve shared registries
git fetch . main:main
git merge main   # sequentially assign B-45+ IDs and combine umbrella imports if main added files

# Re-verify full build, axioms, and ledger sync after merge
(cd CollatzAnalytic && lake build --offline)
(cd CollatzSynthesis && lake build --offline)
python3 simulations/barriers/ledger_sync_check.py

# From main checkout: merge and clean up worktree (never push without owner approval)
cd ../collatz_lean
git merge feat/phase75-m-inf
git worktree remove ../collatz_lean_phase75
```

---

## Mandatory 5-Case Kill-Switch Gate

| Kill Switch | Target Witness | Required Failure / Separation Across Tracks 1–3 |
| :--- | :--- | :--- |
| **1. `+1` vs. `-1` Carry** | `3n - 1` (`5`, `17`) | Subtractive carry stalls in `runs ≤ 2`–`3`; breaks `+1` carry avalanche and `3^r - 1` LTE polarity |
| **2. `ℕ` vs. `ℤ[1/6]` Ghosts** | `-5/7`, `c[19]`, `B-40` | Finite MSB `Matches [] 0` boundary + positive `{0, 1}` digits (`x_k ≥ x_min ≥ 1`) reject rational ghosts |
| **3. `3n + 1` vs. `5n + 1`** | `5n + 1` (`13`, `17`) | `log₂ 5 > 2` breaks `(2, 3)` Padé (`κ = 14`) and `5n + 1` Mealy carry expansion |
| **4. Density-`1` Blindness** | Zero-density cycles (`B-06`) | All bounds are pointwise (`∀ n : ℕ`, `∀ m ≥ 1`) on `iterSyracuse` |
| **5. Odd Shift `d > 1`** | `3n + 13` (`211`, `131`) | Multi-bit `+13` breaks `d = 1` LSB carry (`BiRadixCarrySystemAt`) |

---

## Warm-Up Corollary (`onesRuns n ≤ popcount n`)

Before launching the three open probes, extract a free uniform-in-`m` (`∀ m`) consequence from [`../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsFour.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsFour.lean):
- Prove `onesRuns_le_popcount : ∀ n : ℕ, onesRuns n ≤ popcount n`.
- Deduce `no_nontrivial_syracuse_cycle_popcount_le_four` (`∀ m ≥ 1`, zero `sorryAx`), paired with `> 2^27` non-vacuity witness `2^30 + 3 = 1073741827`.
- Wire into [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean).

---

## Track 1 — `SymSeg` Coalesced Over-Approximation, `K = 5` DAG & `∀ K` Conveyor-Belt vs. Farkas Ranking

- **Hypothesis:** Merging adjacent same-bit `SymSeg` segments (`.fix b :: .var b ⇝ .var b`, `.var b :: .fix b ⇝ .var b`, `.var b :: .var b ⇝ .var b`) is a sound over-approximation (`Matches P n → Matches (coalesce P) n`) preserving `symOnesRuns` (`symOnesRuns (coalesce P) = symOnesRuns P`) while capping coalesced length by `≤ 2K + L` (for head `fix`-prefix window `L`). This turns finite-`K` exploration into a bounded DAG (`K = 5`) and tests whether a `∀ K` ranking exists or a finite-state conveyor-belt cycle saturates the method (`B-45`).
- **Stage 1 Lab (`simulations/discovery/symseg_conveyor_belt_all_k_lab.py`):** Loop-free AST, exact `int`, Tarjan SCC, `scipy.optimize.linprog(..., method="highs")` + `sympy.Rational` Farkas dual verification:
  - **Part 1A (`K = 5` Coalesced DAG):** Memoized reachability from `pat5` (`onesRuns ≤ 5`), recording DAG node count, max exit depth, concrete leaf cap, and `5`-foil survival (`3n - 1`, `5n + 1`, `3n + 13`, `-5/7`).
  - **Part 1B (`∀ K` Ranking vs. Conveyor Belt):** Search coalesced graphs (`K ≤ 7`, window `L ∈ {2, 3, 4}`) for either a decreasing potential `Φ(P)` over `(K - symOnesRuns P, varCount P, headPrefix P)` or an explicit symbolic SCC `P_0 →+ P_0` (`varCount > 0`), triaged for `ℕ` vs. `ℤ[1/6]` realizability.
- **Stage 2 Lean Deliverable:**
  - **Side A:** `CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsFive.lean` (`Matches_coalesce`, DAG certificate soundness by `decide`, `no_nontrivial_syracuse_cycle_onesRuns_le_five`, plus any `∀ K` ranking theorem), upgrading `UniformCycleLaws` in [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean).
  - **Side B:** `CollatzSynthesis/CollatzSynthesis/SymbolicConveyorBeltBarrier.lean` (**Barrier `B-45`**) if a genuine realizable symbolic loop exists across widened windows `L`.

---

## Track 2 — Single-Minimum (`x_min`) `2`-Cluster Exclusion (`∀ m`) via `2`-Adic LTE + `κ = 14` Padé

- **Goal:** Relax Track 1's *all-vertex* bound (`∀ k, onesRuns (x_k) ≤ 4`) to a **single-vertex complexity constraint at the cycle minimum `x_min`** (`∀ k, x_min ≤ iterSyracuse k x_min`), starting with `2`-cluster minima `x_min = 2^g · (2^q - 1) + (2^r - 1)` (`onesRuns x_min = 2`, arbitrary post-collision `onesRuns`).
- **Mechanism:** Fuse `ClusterTape.iterIsolated` ([`../CollatzLean/ClusterCollisionCalculus.lean`](../CollatzLean/ClusterCollisionCalculus.lean): `r` isolated odd rises shrinking the separation gap to `g - r`), `2`-adic LTE (`two_pow_dvd_three_pow_sub_one_le`: `v₂(3^r - 1) ≤ log₂(4r)` in [`../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean`](../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean)), and floor-free `κ = 14` Padé (`three_pow_le_gap_mul_tight` and `effective_tight_split_scale_runs_no_cycle` with `K = 15 · 10^55` in [`../CollatzAnalytic/CollatzAnalytic/TightConstantCompanions.lean`](../CollatzAnalytic/CollatzAnalytic/TightConstantCompanions.lean)).
- **Stage 1 Lab (`simulations/discovery/xmin_two_cluster_lte_lab.py`):** Exact search over `(q, r, g)` (`x_min > 2^28`, `x_k ≥ x_min`), red-teamed against `B-07`/`B-08`/`B-12` CRT multi-circuit rises (`134217771`), `B-40` rational cycle troughs, and the 5 kill-switch foils.
- **Stage 2 Lean Deliverable:**
  - **Side A:** `CollatzAnalytic/CollatzAnalytic/CycleMinClusterExclusion.lean` (`∀ m ≥ 1`, excluding `2`-cluster minima in the LTE–Padé regime + `> 2^27` witness), wired into [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean).
  - **Side B:** Universal Lean barrier (**`B-45`** / **`B-46`**) if CRT post-collision excursions can re-enter `x_min` on a realizable `ℕ`/rational cycle.

---

## Track 3 — Dual `(2, 3)` LTE + `κ = 14` Sandwich on Senge–Straus `(3, 2)` & `2`-Block Cycles (`∀ m`)

- **Goal:** Complete the `(B₂, B₃) = (3, 2)` classification started by `three_two_lsb_clamp` (`2^a + 2^b + 2^c = 3^x + 3^y` with `c ∈ {1, 2}` in [`../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean`](../CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean)), and test the same dual-LTE + `κ = 14` sandwich on `m`-fold `2`-block repeating Collatz `S`-unit sums.
- **Mechanism:** Combine `2`-adic LTE (`v₂(3^{x-y} + 1) ≤ 2`), `3`-adic LTE (`three_pow_succ_dvd_two_pow_add_one_iff` in [`../CollatzAnalytic/CollatzAnalytic/SengeStrausTwoTwo.lean`](../CollatzAnalytic/CollatzAnalytic/SengeStrausTwoTwo.lean)), mod-`9`/`27` congruences for `y = 0`, and `pillai_effective_bound_tight` / `three_pow_le_gap_mul_tight` (`15 · 10^55 · a^14`) to collapse `(a, b, c; x, y)` to a decidable finite box.
- **Stage 1 Lab (`simulations/discovery/dual_lte_senge_straus_32_lab.py`):** Exact enumeration of all `(a, b, c; x, y)` below the tight Padé ceiling + `5`-foil and `2`-block `S`-unit cycle audit.
- **Stage 2 Lean Deliverable:** `CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwo.lean` classifying `popcount n ≤ 3 ∧ base3DigitSum n ≤ 2` unconditionally, wired into `TwoThreeLaws` in [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean) (plus `2`-block repeating cycle corollary or barrier).

---

## Execution Gates, Verification & Re-Plan Triggers

1. **Checkpoint After Stage 1:** Complete all three AST-clean Python labs in `simulations/discovery/` and lock Side A vs. Side B deliverables before writing new Lean modules.
2. **Kernel & Ledger Verification:**
   - Incremental `(cd CollatzAnalytic && lake build --offline)` and `(cd CollatzSynthesis && lake build --offline)` (zero `lake clean`, zero `-j`).
   - `#print axioms` scan confirming `[propext, Classical.choice, Quot.sound]` only (zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`).
   - `python3 simulations/barriers/ledger_sync_check.py` passing (`B-01`..`B-45+`).
3. **Re-Plan Triggers:**
   - If `coalesce` creates a spurious symbolic loop at `L ≤ 4` due to lost `fix` bits, widen the head prefix window (`L + 2`) before certifying **`B-45`**.
   - If Track 3's `y = 0` sub-case (`2^a + 2^b + 2^c = 3^x + 1`) resists single-step `2`-adic LTE, split on `3^x ≡ 1, 19, 10 (mod 27)` before applying `v₂`.
   - If any candidate theorem fails to break one of the 5 kill-switch foils (`3n - 1`, `-5/7`, `5n + 1`, `B-06`, `3n + 13`).

<!-- APAF Bioinformatics | phase75_m_infinity_probe_plan.md | Approved | 2026-11-30 -->