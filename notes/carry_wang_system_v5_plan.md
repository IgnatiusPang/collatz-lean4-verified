# Phase 63 Blueprint: `CarryWangSystem` v5 (Round-2 Upgrades Across All 6 Engines)

Permanent design record, pre-verified empirical/algebraic findings, Four-Foil Kill-Switch audit, and `/plan` specification for upgrading the six engines of [`CarryWangSystem` v4](Objects_List.md) ([`CarryWangSystemV4.lean`](../CollatzSynthesis/CollatzSynthesis/CarryWangSystemV4.lean)).

---

## 1. Pre-Verified Bottleneck Triage & `v4 → v5` Engine Upgrades

| Engine | `v4` Bottleneck | Pre-Verified Finding | `v5` Target Upgrade |
| :--- | :--- | :--- | :--- |
| **1. Window Drop, Tropical Sparsity & 2D Carry–Stokes** ([`WindowLocalizedDrop.lean`](../CollatzLean/WindowLocalizedDrop.lean), [`TropicalV3Cert10.lean`](../CollatzLean/TropicalV3Cert10.lean), [`BivariateCarryStokes.lean`](../CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean)) | `lsb_window_isolated_syracuse_drop` requires `3^k(r + 1) ≤ 2^W`, covering only `18.60%` (`6,094 / 32,768` at `W = 16`); `tropicalV3Pot` stops at `popcount ≤ 10` (`k ≤ 8`); 2D Stokes uses unsigned digits only. | Relaxing `3^k(r + 1) ≤ 2^W` to `S_k < W ∧ 3^k < 2^{S_k} ∧ iterSyracuse k r < r + (2^W - 2^{W - S_k} 3^k)` jumps `W = 16` coverage to **`29,864 / 32,768` (`91.14%`)** for *all* `u ≥ 1`. At `popcount = 11`, **`201,334,303 > 2^{27}`** rises across `1 ≤ k ≤ 8` (`[+14, +4, +18, +34, +4, +6, +2, +6]`) and drops `-24` at `k = 9`; sound `k ≤ 9` tree closes **100% of `popcount ≤ 11`** in **`816,548` nodes** (while **`218,104,767`** at `popcount = 12` rises across `1 ≤ k ≤ 11` and drops `-54` at `k = 12`). | Prove `lsb_window_valuation_shielded_drop` + pure-kernel `W = 16` (`91.14%`) sieve (`WindowShieldedSieve16.lean`), certify `popcount ≤ 11` (`TropicalV4Cert11.lean`), and lift 2D Carry–Stokes to signed `{-1, 0, +1}` NAF × balanced-ternary tiles. |
| **2. Mixed-Word Renormalization** ([`MixedWordRenormalization.lean`](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean)) | `mixed_word_carry_sum_lower_bound` bounds each weight `2^{onesAfter}` by `2^{A - 1}`, losing an exponential $2^{A - 1}$ factor. | Direct `X = 1` unweighted telescoping gives `syracuseCarries m + popcount ((3m + 1)/2) = 2 · popcount m + 1` on odd steps and `popcount (m/2) = popcount m` on even steps. | Prove exact slack-free law `unweightedBkCarrySum H w x + popcount(x_H) = popcount(x_0) + A + ∑_{w_t} popcount(x_t)` (zero $2^{A-1}$ loss on cycles) + first derivative `∂_X|_{X=1}` bit-position moment identity. |
| **3. Perron–Golden Cycle Root** ([`EffectiveMultiTermSUnit.lean`](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)) | `closed_cycle_perron_carry_pos` proves only qualitative positivity `0 < (2 - ρ) · C_loop(ρ)` on `ρ ∈ (1, 2)`. | Verified across all `1 ≤ A < S` with `3^A < 2^S` (`D := 2^S - 3^A`): `D / (S · 2^{S - 1}) < 2 - ρ ≤ 6 D / ((3S - 2A) · 3^A)`. | Prove the two-sided `2 - ρ` Diophantine sandwich + unconditional `κ = 14` repulsion floor `3^A / (11801^{22890} · S^{15} · 2^{S - 1}) < 2 - ρ` and resonant Perron carry lower bound. |
| **4. Joint `(2, 3)` Radix Energy** ([`RadixCorrelationEnergy.lean`](../CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean)) | `B-27` rules out only `k = 1` linear maps over the 14 joint `(base-2 + base-3)` features; `radixEnergy23` is static. | Narrow `[2^{27}, 2^{27} + 12000]` samples create false positives, whereas multi-scale seeds `< 2^{32}` yield exact **8-seed `ℕ`-realized Farkas rays** at `k = 2`, `k = 3`, and `k = 4` (`B-28`). | Prove multi-horizon `k ∈ {1, 2, 3, 4}` Farkas Barrier **`B-28`** (`< 2^{32}` seeds verified via `jointFeatFast_eq` + `decide`) and couple exact binary cycle carries with ternary Kummer balance. |
| **5. Split-Scale `S`-Unit Engine** ([`EffectiveMultiTermSUnit.lean`](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)) | `split_scale_top_cluster_identity` peels only a single top run-cluster (`front ++ [(S - a_last, a_last)]`). | Coprimality `(2^g, D) = (3^a, D) = 1` iterates inductively across any hierarchy of separated cluster scales when guarded against `B-26` vanishing subsums. | Prove recursive $d$-stage hierarchical scale-peeling cascade (`split_scale_cascade_no_cycle`) + `κ = 14` corollary + `≥ 4`-cluster witness. |
| **6. Bit-Cluster Collision Calculus** ([`ClusterCollisionCalculus.lean`](../CollatzLean/ClusterCollisionCalculus.lean)) | `stepIsolated` stops before collision (`3 c_0 + 1 < 2^{g_1}`), never stepping *through* collisions or proving register erasure. | Recursive `coalesceEven (3 * c0 + 1) (mapMul3Cells cells)` commutes with `syracuseStep` on **all** tapes and strictly decrements `cells.length` whenever `2^{g_1} ≤ 3 c_0 + 1`. | Define total `ClusterTape.stepExact`, prove unconditional `t.stepExact.eval = syracuseStep t.eval`, and prove strict register erasure `t.stepExact.cells.length < t.cells.length` on every collision. |

---

## 2. Mandatory Four-Foil Kill-Switch Audit

| Kill Switch | How `CarryWangSystem` v5 Breaks on the Foil |
| :--- | :--- |
| **1. $+1$ vs. $-1$ ($3n - 1$)** | `W = 16` shielded drop fails at `r = 5` (`5 → 7`) & `r = 17`; Perron drift flips sign (`-wordCPolyX1(ρ) < 0`); `base3Count2(3·7 - 1) ≠ base3Count2(7)`. |
| **2. $\mathbb{N}$ vs. $\mathbb{Z}[1/6]$** | Finite `popcount` / `ClusterTape.cells.length ∈ ℕ` and `κ = 14` integer divisibility `(2^S - 3^A) ∤ wordC` fail on `-5/7` (`p = 7` pole, infinite 2-adic expansion). |
| **3. $3n + 1$ vs. $5n + 1$** | `3^k < 2^{S_k}` window contraction fails on `5^k > 2^{S_k}` (`13 → 33`); `(X + 3)^A - X^S` has no root `ρ ∈ (1, 2)` when `5^A > 2^S`. |
| **4. Density-$1$ Blindness** | All positive results are pointwise `∀ n` (`29,864 / 32,768` residue classes for all `u ≥ 1`, `∀ n > 2^{27}` with `popcount ≤ 11`, and pointwise cycle exclusion). |

---

## 3. Executable `/plan` Specification (Phase 63)

```text
/plan Build **Phase 63: `CarryWangSystem` v5 — Round-2 Upgrades Across All 6 Engines (`91.14%` Unbounded-`popcount` Window Sieve, `popcount ≤ 11` Closure, Exact Carry Moments, Quantitative Perron Sandwich, Multi-Horizon Barrier `B-28`, Hierarchical `S`-Unit Cascade, and Post-Collision Register Erasure)**, governed strictly by `AGENTS.md`, `BARRIER_LEDGER.md` (`B-01..B-27`), and all four repository skills (`collatz-kill-switches`, `collatz-sympy-simulation`, `farkas-lean-discovery`, `collatz-lean4-standards`).

### Non-Negotiable Constraints
1. **Package Paths (Post-Rename):** The three packages are `CollatzLean/` (pure Lean 4, zero Mathlib), `CollatzAnalytic/`, and `CollatzSynthesis/` (namespace `CollatzSynthesis`). Never reference the retired `perfectoid_bridge` name, never run `lake clean`, and use ZERO `sorry` and ZERO `native_decide` (`ofReduceBool`).
2. **Loop-Free Discovery Lab First:** Create `simulations/discovery/six_objects_v5_lab.py` (100% loop-free AST: zero `for`/`while`/comprehensions, exact `int`/`Fraction`/`sympy` arithmetic) to pre-verify all certificates, `W = 16` tables, `popcount ≤ 11` `T3` trees, `B-28` Farkas rays (`< 2^32`), and 4-foil breaks before writing Lean proofs, and index it in `simulations/README.md`.
3. **Two-Sided Audit & Hygiene:** Include explicit `example` non-vacuity witnesses above `2^27 = 134,217,728` in every new/extended Lean module, preserve all APAF watermarks, and introduce zero raw external URLs outside `references.md`.

---

### Milestone 1 — Engine #1 v5: `91.14%` Valuation-Shielded Window Sieve, `popcount ≤ 11` Closure & Signed 2D Carry–Stokes
1. **Valuation-Shielded Unbounded-`popcount` Drop & `W = 16` Pure-Kernel Sieve (`CollatzLean/WindowShieldedSieve16.lean`):**
   - Prove `lsb_window_valuation_shielded_drop` directly from `iterSyracuse_two_pow_add_of_sumVal_lt`: for any `u ≥ 1`, `r < 2^W` odd, and `k ≥ 1`, if `S_k := sumSyracuseVal k r < W`, `3^k < 2^S_k`, and `iterSyracuse k r < r + (2^W - 2^(W - S_k) * 3^k)`, then `iterSyracuse k (2^W * u + r) < 2^W * u + r` (for **arbitrary** upper `popcount`).
   - Emit a compact pure-kernel witness array/bitmask for `W = 16` (`32,768` odd residues, storing the minimal witnessing `k ∈ {1..16}` per contracting residue so `decide` verifies in O(1) steps per residue) proving **`29,864 / 32,768` (`91.14%`) of all odd integers `n ≥ 2^16` drop locally** regardless of upper Hamming weight, plus 4-foil break witnesses (`3n - 1` at `5`, `5n + 1` at `13`).
2. **`popcount ≤ 11` Closure at Horizon `1 ≤ k ≤ 9` & Hard-Wall Triage (`CollatzLean/TropicalV4Cert11.lean`):**
   - Prove `tropicalV3Pot` strictly increases across all `1 ≤ k ≤ 8` Syracuse steps on `201,334,303 > 2^27` (`popcount = 11`), drops by `-24` at `k = 9`, and emit the pure-kernel `T3` certificate (`816,548` sound tree nodes, sharded if needed for fast `rfl`/`decide`) proving `odd_gt_134m_popcount_le_eleven_tropicalV3_drop9`: every odd `n > 134,217,728` with `popcount n ≤ 11` strictly drops `tropicalV3Pot` within `1 ≤ k ≤ 9` Syracuse steps.
   - Also prove the `popcount = 12` hard-wall witness `218,104,767 > 2^27` (`diffs > 0` across `1 ≤ k ≤ 11`, dropping `-54` at `k = 12`) and record both in `BARRIER_LEDGER.md`.
3. **Signed `{-1, 0, +1}` 2D Bivariate `(2 - X, 3Y - 1)` Carry–Stokes (`CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean` or `SignedBivariateCarryStokes.lean`):**
   - Extend the 2D Carry–Stokes identity over `MvPolynomial (Fin 2) ℤ` to signed balanced tiles (`q * r + d = p * s + e` with signed remainders `e ∈ {-1, 0, 1}`), unifying horizontal binary NAF `(2 - X)` and vertical balanced ternary `(3 - X)` on a single 2D grid.

### Milestone 2 — Engine #2 v3: Slack-Free Unweighted Carry Conservation & First Hasse Derivative (`CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean`)
1. **Eliminate the Exponential `2^(A - 1)` Carry-Floor Slack:**
   - Prove the exact 1-step `X = 1` identity `syracuseCarries m + popcount ((3 * m + 1) / 2) = 2 * popcount m + 1` on odd steps and `popcount (m / 2) = popcount m` on even steps.
   - Sum directly across any `H`-step mixed odd/even `IsCollatzStep` trajectory `(w, x)` (`A := onesTotal H w`) to prove the **exact slack-free identity**
     `unweightedBkCarrySum H w x + popcount (x H) = popcount (x 0) + A + ∑ t ∈ Finset.range H, if w t then popcount (x t) else 0`,
     yielding on any closed cycle (`x S = x 0`) `unweightedBkCarrySum S w x = A + ∑_{w t} popcount (x t)` with **zero** `2^(A - 1)` loss.
2. **First Formal Derivative (`X = 1`) Bit-Position Moment Law:**
   - Apply `Polynomial.derivative` and evaluate at `X = 1` on `mixed_word_bk_renormalization` to prove an exact multi-step identity coupling binary bit-position moments `(binPoly (x t)).derivative.eval 1` (`= ∑ i · b_i`) with `popcount` and cumulative carry moments.

### Milestone 3 — Engine #3 v3: Quantitative Two-Sided Perron–Golden Sandwich & `κ = 14` Repulsion (`CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean` & `CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean`)
1. **Two-Sided Diophantine Sandwich on `2 - ρ`:**
   - For every `1 ≤ A`, `2 ≤ S` with `3^A < 2^S` (`D := 2^S - 3^A`, note `3^A < 2^S` and `1 ≤ A` imply `A < S` and `0 < 3 * S - 2 * A`), prove the unique Perron–Golden root `ρ ∈ (1, 2)` of `(ρ + 1)^A = ρ^S` satisfies:
     `(D : ℝ) / (S * 2 ^ (S - 1)) < 2 - ρ ∧ 2 - ρ ≤ 6 * (D : ℝ) / ((3 * S - 2 * A) * 3 ^ A)`.
2. **Unconditional `κ = 14` Repulsion Floor & Resonant Carry Lower Bound:**
   - Couple the lower bound with `scaledRhinForm23_kappa14` (`11801 ≤ A`) to prove an unconditional repulsion floor `3^A / (11801^22890 * S^15 * 2^(S - 1)) < 2 - ρ`, and couple the upper bound with `closed_cycle_perron_carry_pos` to lower-bound `(mixedBkCarryPoly S w x).eval₂ ℝ ρ ≥ ((3 * S - 2 * A) * 3^A / (6 * D)) * (wordCPolyX1 S w).eval₂ ℝ ρ`.

### Milestone 4 — Engine #4 v2: Multi-Horizon (`k = 2, 3, 4`) Joint Radix Farkas Barrier `B-28` & Closed-Cycle `(2, 3)` Balance (`CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean`)
1. **Barrier `B-28` (`no_multi_step_joint_base2_base3_local_lyapunov_above_134m`):**
   - Synthesize exact positive-integer Farkas dual rays (8 seeds each, strictly satisfying `134217728 < s < iterSyracuse k s < 2^32` so `jointFeatFast_eq` verifies via `decide` with zero `ofReduceBool`) for horizons `k ∈ {2, 3, 4}` over all 14 joint `(base-2 + base-3)` features (`jointRadixFeat14`).
   - Prove that for every `k ∈ {1, 2, 3, 4}`, every `Monotone g : ℕ → ℝ`, and every `w : Fin 14 → ℝ`, there exists odd `n > 2^27` with `jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (iterSyracuse k n)`, and append **`B-28`** to `BARRIER_LEDGER.md`.
2. **Joint `(2, 3)` Closed-Cycle & Survivor-Class Coupling:**
   - Combine Milestone 2's exact binary cycle carry law (`unweightedBkCarrySum = A + ∑ popcount`) with ternary Kummer doubling conservation (`odd_shortcut_base3_kummer_balance` / `base3Count2 (3n + 1) = base3Count2 n`) into a single joint `(2, 3)` closed-cycle invariant theorem.

### Milestone 5 — Engine #5 v2: Recursive Hierarchical Scale-Peeling `S`-Unit Cascade (`CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean`)
1. **Inductive Multi-Tier Scale Peeling (`split_scale_cascade_no_cycle`):**
   - Generalize single-cluster `split_scale_top_cluster_identity` to an inductive `d`-stage cluster-peeling predicate (`ScaleCascadedivNonZero`) that peels a hierarchy of separated run-clusters modulo `D = 2^S - 3^A` using coprimality of `2^g` and `3^a` to `D` (explicitly guarding against `B-26` vanishing subsums), paired with an unconditional `κ = 14` corollary and an explicit ≥4-cluster non-vacuity witness where single-cluster split fails or requires 2+ peels.

### Milestone 6 — Engine #6 v2 & Master `CarryWangSystem` v5 Synthesis (`CollatzLean/ClusterCollisionCalculus.lean` & `CollatzSynthesis/CollatzSynthesis/CarryWangSystemV5.lean`)
1. **Total Post-Collision Coalescence & Strict Register Erasure (`ClusterTape.stepExact`):**
   - In `CollatzLean/ClusterCollisionCalculus.lean`, define recursive `coalesceEven : Nat → List (Nat × Nat) → ClusterTape` and `ClusterTape.stepExact` (scaling upper cells by `3` via `mapMul3Cells` and coalescing `3 * c0 + 1` across `cells` whenever `val2 m ≥ g1` or `m >> v ≥ 2^(g1 - v)`).
   - Prove for **every** `t : ClusterTape` with `1 ≤ t.c0` and `t.c0 % 2 = 1`:
     1) `1 ≤ t.stepExact.c0 ∧ t.stepExact.c0 % 2 = 1`,
     2) **Unconditional Commutation:** `t.stepExact.eval = syracuseStep t.eval` (valid across isolated steps, single collisions, AND multi-register cascading avalanches!),
     3) **Monotonicity & Irreversible Register Erasure:** `t.stepExact.cells.length ≤ t.cells.length`, and whenever `t.cells = (g1, c1) :: rest` collides (`2 ^ g1 ≤ 3 * t.c0 + 1`), **`t.stepExact.cells.length < t.cells.length`** (`r ↦ ≤ r - 1`, formalizing irreversible Minsky-register erasure against `B-05`).
2. **Master Synthesis & Repository Wiring (`CarryWangSystemV5.lean`):**
   - Create `CollatzSynthesis/CollatzSynthesis/CarryWangSystemV5.lean` packaging `carry_wang_system_v5_synthesis` across all 6 upgraded engines + non-vacuity witnesses above `2^27`.
   - Wire all new modules and `#print axioms` checks into `CollatzLean.lean`, `CollatzAnalytic/CollatzAnalytic.lean`, and `CollatzSynthesis/CollatzSynthesis.lean`; verify all three builds pass with zero `sorryAx` and zero `ofReduceBool`; and update `BARRIER_LEDGER.md`, `README.md`, `CollatzSynthesis/README.md`, `notes/COLLATZ_PLAN.md`, and `notes/Objects_List.md`.
```

<!-- APAF Bioinformatics | carry_wang_system_v5_plan.md | Approved | 2026-11-29 -->
