# Progress Log: $\Delta(w) = 2$ Collatz Cycle Phase-Transition Formalization

**Plan:** `notes/delta_two_phase_transition_plan_20261201_062505.md`
**Started:** `2026-12-01`
**Resume Policy:** Each checkpoint writes and verifies its files on disk before advancing. If the session halts mid-run, inspect the first non-`DONE` checkpoint below and run its listed verification command.

---

## Checkpoint Status

| Checkpoint | Status | Artifacts | Verification / Resume Command |
|---|---|---|---|
| **1. Progress Log & Loop-Free Discovery Lab** | `DONE` | `notes/delta_two_phase_transition_progress_20261201.md`, `simulations/discovery/delta_two_phase_transition_lab.py` | `python3 simulations/discovery/delta_two_phase_transition_lab.py` |
| **2. Rigid Phase & Dichotomy (`DeltaTwoPhaseTransition.lean`)** | `DONE` | `CollatzAnalytic/CollatzAnalytic/DeltaTwoPhaseTransition.lean` | `cd CollatzAnalytic && lake build CollatzAnalytic.DeltaTwoPhaseTransition` |
| **3. CF-Tower Renormalization & Evaders (`CFTowerRenormBarrier.lean`)** | `DONE` | `CollatzSynthesis/CollatzSynthesis/CFTowerRenormBarrier.lean` | `cd CollatzSynthesis && lake build CollatzSynthesis.CFTowerRenormBarrier` |
| **4. Facades, `BarrierRegistry`, `BARRIER_LEDGER.md` & Audits** | `DONE` | `CollatzAnalytic/CollatzAnalytic.lean`, `CollatzSynthesis/CollatzSynthesis.lean`, `CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`, `BARRIER_LEDGER.md` (`B-68`) | `python3 simulations/barriers/ledger_sync_check.py` |

---

## Theorem & Witness Tracking

- **Checkpoint 1 Targets:** `sHighQ65`, `sHighQ149`, `sSlope78 = s43_sw ++ s35`, infinite sub-`17/27` family `s43_sw ++ s35^(k+1)`, sorted `{c27, c19}^*` closures at `(65, 41)`, `(149, 94)`, `(485, 306)`, and 4+1 foil checks.
- **Checkpoint 2 Targets:** `async_sorted_below_floor_all_selectors_no_integer_cycle`, `c27_c19_65_41_all_selectors_no_integer_cycle`, `c27_c19_149_94_all_selectors_no_integer_cycle`, `asyncBlocksWord_slope_lower_bound`, `no_cf_parsing_of_subcritical_slope`, `no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`, `delta_two_phase_transition_dichotomy`.
- **Checkpoint 3 Targets:** `sSlopeFamily`, `wSlopeFamily`, `wSlope78`, `wHighQ65`, `wHighQ149`, `cf_tower_renorm_and_high_multiplier_evader_barrier`.
--- 

Think of any hypothetical Collatz loop as a circular **necklace of `1`s (odd `3n+1` steps) and `0`s (even `/2` steps)**.

Here is what $\Delta(w) = 2$ and the phase transition we just proved mean in plain English:

---

### 1. What $\Delta(w)$ Measures: "How Even Is the Beat?"
Imagine sliding a window of any fixed width around the necklace and counting how many `1`s sit inside it:
- **$\Delta(w) = 1$ (Perfectly even rhythm):** Like evenly spaced drumbeats—two windows of the same width never differ by more than **1** odd step. Mathematicians already knew **zero** Collatz loops can hide here.
- **$\Delta(w) = 2$ (A tiny wobble):** The smallest possible step away from perfection—windows of the same width can differ by at most **2** odd steps.

The big question was: **At $\Delta(w) = 2$, does arithmetic rigidity still kill every loop, or do "camouflage" patterns suddenly appear that fool our math?**

---

### 2. What We Proved: $\Delta(w) = 2$ Splits Along a Razor-Sharp Fault Line

In [DeltaTwoPhaseTransition.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/DeltaTwoPhaseTransition.lean) and [CFTowerRenormBarrier.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/CFTowerRenormBarrier.lean) (**Barrier `B-68`**), we proved that $\Delta(w) = 2$ is **the exact tipping point**—and whether our math wins or breaks depends on **whether the building blocks have the same length or different lengths**:

1. **Equal-Length Bricks ("In-Step") $\to$ 100% Locked Out:**
   - If you build the necklace out of same-size bricks (for example, mixing two 5-step patterns `11010` and `10110` in **any** of $2^N$ random sequences), rotating the necklace by one brick creates a clean algebraic mismatch. **No whole-number Collatz loop can ever form—period.**

2. **Large Unequal-Length Bricks $\to$ Crushed by Giant Minimum Sizes:**
   - If you mix unequal bricks that are *long* (`27`-step + `19`-step bricks, or `485`-step + `84`-step bricks), the algebra forces any loop number to be gigantic—at least **`6.67 million`** for `(27, 19)` (wiping out **every** necklace of length `65`, `149`, and `485`), and over **`2^92`** (`~5 × 10^27`, way above current supercomputer checks) for `(485, 84)`.

3. **Short Unequal-Length Bricks (`5`-step + `3`-step) $\to$ The Trap Breaks Open (`B-68`):**
   - **Same size, opposite fate:** At the *exact same* necklace totals (`65` steps with `41` odd steps, and `149` steps with `94` odd steps) where **every** `(27, 19)` necklace is killed dead, necklaces built from `(5, 3)` bricks blow right past the algebraic trap by **`88×` to `249×`**.
   - **Why you can't just "regroup" small bricks into big bricks:** A natural hope was *"Can't we just bundle `(5, 3)` bricks together into `(27, 19)` or `(485, 84)` super-bricks?"* We proved an **infinite family** of `(5, 3)` necklaces (`78, 113, 148, …` steps) whose density of odd steps (`< 17/27`) is **mathematically too low to ever be regrouped** into `(27, 19)` or `(485, 84)` bricks under any rotation—while still looking completely legal to every local smoothness and spread test.

*(Note: those survivors still fail to divide cleanly into whole numbers—so they aren't real Collatz loops! They are **fractional "decoy" loops** that current proof techniques cannot tell apart from whole numbers without checking each necklace individually.)*

---

### Bottom Line in One Sentence
We drew a machine-checked map of the **exact border where pattern-based Collatz cycle proofs stop working**: everything with $\Delta = 1$, equal-length $\Delta = 2$ blocks, or high-level super-blocks collapses unconditionally, whereas unequal `(5, 3)` blocks open a provable **blind spot** that cannot be closed by local rules or block regrouping alone.
<!-- APAF Bioinformatics | delta_two_phase_transition_progress_20261201.md | Approved | 2026-12-01 -->
-