# Objects List 

I am trying to invent mathematical objects, kind of like how perfectoids was invented, to help solve problems. Of course the objects invented here is not as powerful as perfectoids, but these are no less inspired by it. 

* Carry Wang System 
* Multi-Scale (2, 3) Mixed-Radix Renormalizer (MultiScale23Renormalization.lean)
* Multi-Term S-Unit Cluster Engine (MultiTermSUnitCluster.lean & InhomogeneousCycleElimination.lean)
* Missing Object #4: A Deterministic (2, 3) Digit-Energy / Furstenberg Rigidity Functional (To Cross B-06 Density-1 Blindness)
* Missing Object #5: An Effective Multi-Term {2, 3} Padé / Subspace-Theorem Engine (To Cross B-24 When Clusters
* Missing Object #6: A "Bit-Cluster Collision & Memory-Erasure Calculus" (To Cross Conway's B-05 Turing-Undecidability Barrier!)

## Carry Wang System

**`CarryWangSystem` v4** ([CarryWangSystemV4.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/CarryWangSystemV4.lean), just written in Phase 62) upgrades v3 from a **1D base-2 column system** into a **2D, dual-base `(2 - X, 3Y - 1)` algebra** that puts base $2$ and base $3$ on equal footing and ties **all 6 objects** together under one master theorem (`carry_wang_system_v4_six_objects_synthesis`).

---

### 1. How `CarryWangStateV4` Upgrades v3's State Space

In v3, binary digits were lifted to signed NAF `{-1, 0, +1}` modulo $(2 - X)$, while base $3$ only appeared indirectly through column carries.

`CarryWangStateV4` wraps `core : CarryWangState` (v3) and adds the **symmetric base-3 vertical fiber** ([BivariateCarryStokes.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean)):
- **Balanced Ternary lift (`balTernaryPoly n ∈ {-1, 0, +1}[X]`):** evaluates at $X = 3$ to $n$ and satisfies the exact $(3 - X)$ carry congruence
  $$\text{base3Poly}(n) - \text{balTernaryPoly}(n) \;=\; (3 - X)\,\text{balTernaryCarryPoly}(n),$$
  mirroring binary NAF's $(2 - X)$ equation on the nose.
- **Ternary borrow coordinates (`base3Count2 n`, `base3DoubleCarries n`):** feed directly into the quadratic joint energy
  $$\text{radixEnergy23}(n) \;=\; (\text{adj11} + \text{adj101} + \text{adj1001})^2 + \text{base3Count2}(n)^2 + \text{base3DoubleCarries}(n)^2.$$

---

### 2. The 6 Engines Inside `CarryWangSystem` v4

1. **Object #1 v4 — 2D Bivariate `(p, q)` Stokes & Unbounded-`popcount` Window Drop ([BivariateCarryStokes.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean), [WindowLocalizedDrop.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/WindowLocalizedDrop.lean)):**
   - Proves the **2D Discrete Stokes Identity** in $\mathbb{Z}[X, Y]$ for *arbitrary* bases $(p, q)$:
     $$(qY - 1)\,X\,R(X,Y) - (p - X)\,Y\,D(X,Y) \;=\; X(Y^W P_{\text{right}} - P_{\text{left}}) + pY(X^H P_{\text{bottom}} - P_{\text{top}}),$$
     yielding an exact polynomial criterion for **Erdős's $2^H$-in-base-$3$ conjecture** (verified on $2^8 = 256$).
   - **Escapes global `popcount` caps (`lsb_window_isolated_syracuse_drop`):** Any $n = 2^W \cdot u + r$ whose bottom $W$-bit block $r$ contracts inside a carry-absorbing buffer (`3^k (r + 1) ≤ 2^W`) satisfies `iterSyracuse k n < n` **no matter how huge or dense the upper bits `u` are** (verified on `n = 2^8 * (2^24 - 1) + 5` with `popcount = 26 > 20`).

2. **Object #2 v2 — All-Word Mixed Odd/Even Renormalization ([MixedWordRenormalization.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean)):**
   - Removes v3's "all-odd steps only" restriction: proves `(X + 1)^A P_{x_0}(X) + P_{\text{drift}}(X) - X^H P_{x_H}(X) = (2 - X) C_{\text{mixed}}(X)` (and the $3^A$ Wang version whose $X = 2$ value is `wordC H w`) across **every** $H$-step mixed odd/even trajectory, plus an unweighted cumulative carry lower bound.

3. **Object #3 v2 — Generalized Perron–Golden Cycle Root & Barrier `B-25` ([EffectiveMultiTermSUnit.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)):**
   - Proves **Barrier `B-25`** ($\langle 2 - X, (X+1)^A - X^S \rangle = \langle 2 - X, 2^S - 3^A \rangle$ in $\mathbb{Z}[X]$: pure ring quotients add nothing beyond $D \mid \text{wordC}$) and escapes it over $\mathbb{R}$ by proving every candidate cycle ratio $3^A < 2^S$ has a real **Perron–Golden root** $\rho \in (1, 2)$ where $(\rho + 1)^A = \rho^S$ annihilates $P_{x_0}(\rho)$ and locks $(2 - \rho)\mathcal{C}_{\text{loop}}(\rho) = P_{\text{drift}}(\rho) > 0$.

4. **Object #4 — Joint `(2, 3)` Radix Energy & Barrier `B-27` ([RadixCorrelationEnergy.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean)):**
   - Proves every dense odd integer (`bitLen n ≤ 2 * popcount n`) has `radixEnergy23 n > 0` and exact ternary invariance `base3Count2(3n + 1) = base3Count2 n`, while an exact **8-seed, 14-feature Farkas ray (`B-27`)** proves no 1-step linear combination of all 8 base-2 + 6 base-3 local counts can decrease everywhere above $2^{27}$ (forcing multi-step renormalization).

5. **Object #5 — Split-Scale Multi-Cluster Exclusion & Barrier `B-26` ([EffectiveMultiTermSUnit.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)):**
   - Couples `κ = 14` (`TwoLogMeasureSharp`) to rule out cycles whose `m` run-clusters split into a dominant scale plus arbitrarily many small tail clusters, paired with an infinite **Corvaja–Zannier vanishing-subsum family (`B-26`)** showing why general multi-term $S$-unit bounds require non-vanishing subsum hypotheses.

6. **Object #6 — Arbitrary-$r$ Bit-Cluster Collision Calculus ([ClusterCollisionCalculus.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/ClusterCollisionCalculus.lean)):**
   - Models an integer as an unbounded tape of $r$ separated bit-clusters `ClusterTape` and proves **mandatory gap shrinkage & collision within $j \le g_1$ steps** (`cluster_gap_shrinks_and_collides`), proving separated binary clusters cannot act as permanently isolated Minsky registers (`B-05`).

---
# Definitions

## Popcount
**`popcount`** stands for **"population count"**—it simply counts **how many `1`s appear when a number is written in binary** (the "population" of `1` bits).

In pure mathematics, the exact same function is usually called the **binary Hamming weight** or **binary sum-of-digits**, written $s_2(n)$ (and in your polynomial lift, `(binPoly n).eval 1 = popcount n`).

*(Fun trivia: the name `popcount` / `POPCNT` comes from 1950s–60s supercomputer hardware, when cryptanalysts requested a single CPU instruction to count `1`-bits in a machine word.)*

**Quick Examples**
- $5 = 101_2 \implies \text{popcount}(5) = 2$
- $15 = 1111_2 \implies \text{popcount}(15) = 4$
- $32 = 100000_2 \implies \text{popcount}(32) = 1$

**Why It Matters in Your Collatz Proofs ([CarryDynamics.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/CarryDynamics.lean), [TropicalV3Cert10.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/TropicalV3Cert10.lean))**
1. **Dividing by $2$ never changes `popcount`:** Shifting off trailing `0`s leaves the count of `1`s untouched (`popcount (2 * n) = popcount n`), so *only* $3n + 1$ and its binary carries can change `popcount`.
2. **Sparsity vs. chaos:** Saying "`popcount n ≤ 10` for all odd `n > 2^{27}`" means **every** odd number of arbitrary size (even $10^{1000}$) that contains **at most ten `1`-bits** in binary is proved to drop in $\le 8$ Syracuse steps—whereas a typical "dense" $L$-bit number has roughly $L / 2$ ones.

---

## Complete 6-Object Architecture (`Phase 62` — `CarryWangSystem` v4, Formalized & Verified)

All 6 mathematical objects are now formalized across `CollatzLean/`, `CollatzAnalytic/`, and `CollatzSynthesis/`, paired with machine-checked barriers **`B-23`–`B-27`** and non-vacuity witnesses above `2^{27} = 134,217,728` (zero `sorryAx`, zero `ofReduceBool`):

| Object | Classical Role | Flagship Lean Modules & Theorems | Barriers & Open Frontier Boundary |
| :--- | :--- | :--- | :--- |
| **Object #1 (`BivariateCarryStokes`, `WindowLocalizedDrop`, `TropicalV3Cert10`)** | 2D bivariate `(p, q)` Carry–Stokes lattice, balanced ternary `(3 - X)` deformation, unbounded-`popcount` LSB-window drop, and `popcount ≤ 10` (`k ≤ 8`) tropical closure | [BivariateCarryStokes.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean) (`bivariate_carry_stokes_identity`, `erdos_two_pow_base3_stokes_23`, `erdos_two_pow_base3_stokes_32`, `base3Poly_sub_balTernaryPoly_eq_three_sub_X`), [WindowLocalizedDrop.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/WindowLocalizedDrop.lean) (`lsb_window_isolated_syracuse_drop`, `lsb_window_halving_excess_drop`) | **Non-Collatz:** Erdős `2^8 = 256` (`count2 = 0`) vs `2^9 = 512` (`count2 = 4`); balanced ternary `{-1, 0, +1}`. **Limitation:** LSB-window requires isolated contraction (`3^k(r+1) ≤ 2^W`); global `popcount ≥ 11` without local window drop remains open |
| **Object #2 (`MixedWordRenormalization`)** | Arbitrary mixed odd/even `(2 - X)` renormalization and unweighted cycle carry lower bounds | [MixedWordRenormalization.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean) (`mixed_word_wang_renormalization`, `mixed_word_bk_renormalization`, `mixed_word_carry_sum_lower_bound`) | **Open boundary:** `2^{A-1}` upper weight bound in cumulative carry inequality (`X = 1`) weakens asymptotic tightness unless paired with Perron `ρ ∈ (1, 2)` |
| **Object #3 (`EffectiveMultiTermSUnit`, `MixedWordRenormalization`, `LaxHankelCycleOperator`)** | Closed-cycle `(2 - X)` resultant, Lax–Hankel minors, & generalized Perron–Golden root `ρ ∈ (1, 2)` (`(ρ + 1)^A = ρ^S`) | [EffectiveMultiTermSUnit.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean) (`closed_cycle_polynomial_eisenstein_gen`, `exists_perron_cycle_root_Ioo_one_two`, `perron_root_one_two_eq_goldenRatio`), [MixedWordRenormalization.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean) (`closed_cycle_perron_carry_pos`) | **`B-25` (`ideal_span_two_sub_X_cycle_collapse`):** Quotienting by `Ideal.span {2 - X, (X+1)^A - X^S}` collapses to `Ideal.span {2 - X, C(2^S - 3^A)}`; bypassed by real root `ρ ∈ (1, 2)` |
| **Object #4 (`RadixCorrelationEnergy`)** | Deterministic 14-feature `(2, 3)` radix-energy functional `radixEnergy23` and dense-binary / ternary Kummer borrow coupling | [RadixCorrelationEnergy.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean) (`dense_binary_tight_motif_and_ternary_coupling`, `radixEnergy23`) | **`B-27` (`no_one_step_joint_base2_base3_local_lyapunov_above_134m`):** Exact 8-seed Farkas ray rules out *every* 1-step linear map over all 14 base-2 + base-3 features; forces multi-step blocks |
| **Object #5 (`EffectiveMultiTermSUnit`, `TwoLogMeasureSharp`)** | Effective split-scale multi-cluster `{2, 3}` `S`-unit cycle exclusion (`effective_split_scale_multicluster_no_cycle`) and unconditional `κ = 14` Rhin coupling | [EffectiveMultiTermSUnit.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean) (`split_scale_top_cluster_identity`, `effective_split_scale_runs_no_cycle`, `effective_rhin_kappa14_split_scale_no_cycle`) | **`B-26` (`corvaja_zannier_vanishing_subsum_barrier`):** Unbounded-term effective Subspace Theorem remains open mathematically, and `czFamily S A K` exhibits vanishing subsums; unconditional slice holds under split-scale separation |
| **Object #6 (`ClusterCollisionCalculus`)** | Arbitrary-`r` multi-cluster register calculus (`ClusterTape`), isolated upper-cluster evolution before collision, and finite-time collision bound | [ClusterCollisionCalculus.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/ClusterCollisionCalculus.lean) (`clusterTape_isolated_step`, `clusterTape_iter_isolated`, `cluster_gap_shrinks_and_collides`) | **Open boundary:** Proves universal collision and tracks `r`-cluster evolution cleanly across isolated spans; post-collision global termination over arbitrary colliding cascades reduces to `CollatzConjecture ↔` (`CarryWangSystemV4.lean`) |

### Phase 63 Round-2 Upgrades (`CarryWangSystem` v5 — [CarryWangSystemV5.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/CarryWangSystemV5.lean))

1. **Object #1 v5:** Pure-kernel `91.14%` (`29,864 / 32,768`) `W = 16` valuation-shielded unbounded-`popcount` sieve ([WindowShieldedSieve16.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/WindowShieldedSieve16.lean)), `32`-shard `popcount = 11` (`1 ≤ k ≤ 9`) closure ([TropicalV4Cert11.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/TropicalV4Cert11.lean)) + `201,334,303` / `218,104,767` hard walls ([TropicalV4Base.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/TropicalV4Base.lean)), and exact signed `ℤ`-tile bivariate Stokes ([SignedBivariateCarryStokes.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean)).
2. **Object #2 v3:** Slack-free mixed-word carry conservation (`mixed_word_exact_unweighted_carry_conservation`, `closed_cycle_exact_unweighted_carry_conservation`) & Hasse `X = 1` first-derivative bit-moment flux (`mixed_word_bk_first_derivative_moment` in [MixedWordRenormalization.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean)).
3. **Object #3 v3:** Two-sided Perron–Golden root sandwich (`perron_cycle_root_two_sided_sandwich`), unconditional Rhin `κ = 14` repulsion (`perron_cycle_root_rhin_kappa14_repulsion` in [EffectiveMultiTermSUnit.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)), & resonant closed-cycle carry lower bound (`closed_cycle_perron_resonant_carry_lower_bound`).
4. **Object #4 v2 & `B-28`:** Multi-step (`1 ≤ k ≤ 4`) 14-feature joint Farkas barrier (`no_multi_step_joint_base2_base3_local_lyapunov_above_134m`) & closed-cycle base-3 Kummer balance (`joint_base2_base3_closed_cycle_conservation` in [RadixCorrelationEnergy.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean)).
5. **Object #5 v2:** Arbitrary-depth hierarchical `{2, 3}` `ScalePeel` cascade (`scalePeel_dvd_iff`, `split_scale_cascade_no_cycle`, `effective_rhin_kappa14_cascade_no_cycle`) & 2-stage 4-cluster witness `w_cascade4_two_stage_peel_no_cycle`.
6. **Object #6 v2:** Unconditional exact post-collision transition (`ClusterTape.stepExact`, `clusterTape_stepExact_sound`) & strict register erasure upon collision (`clusterTape_collision_erases_register` in [ClusterCollisionCalculus.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/ClusterCollisionCalculus.lean)).

<!-- APAF Bioinformatics | Objects_List.md | Approved | 2026-11-29 -->


