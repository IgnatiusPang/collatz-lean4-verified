# Objects List 

I am trying to invent mathematical objects, kind of like how perfectoids was invented, to help solve problems. Of course the objects invented here is not as powerful as perfectoids, but these are no less inspired by it. 

**Current object name: The BiRadixCarrySystem** 

**The 6 Component Engines (all built and merged into `CarryWangSystem` v6 — [BiRadixBridges.lean](../CollatzSynthesis/CollatzSynthesis/BiRadixBridges.lean)):**
1. **Object #1 (`CarryWangSystem` / 2D Bivariate Carry–Stokes & Overflow Sieve):** `BivariateCarryStokes.lean`, `SignedBivariateCarryStokes.lean`, `OverflowCarryTransducer.lean`, `AdaptiveCarrySieve20.lean`
2. **Object #2 (`MultiScale23Renormalization` & Mixed-Word `(2 - X)` Hasse Calculus):** `MultiScale23Renormalization.lean`, `MixedWordRenormalization.lean`
3. **Object #3 (Galois–Eisenstein Cycle Operator & Unit-Circle Height Engine):** `GaloisCycleHeightBounds.lean`, `MultiTermSUnitCluster.lean`, `InhomogeneousCycleElimination.lean`
4. **Object #4 (Joint `(2, 3)` Radix-Correlation Energy & Cycle Rigidity):** `RadixCorrelationEnergy.lean`
5. **Object #5 (Bi-Radix `ScalePeel` & Effective `{2, 3}` $S$-Unit Engine):** `EffectiveMultiTermSUnit.lean`, `UnconditionalCycles.lean`, `ExcursionCascade28Cond.lean`
6. **Object #6 (Bit-Cluster Collision Calculus & Streak-Burnout Tape):** `ClusterCollisionCalculus.lean`, `PreMersenneWhip.lean`, `PreMersenneWhipBarrier.lean`, `OverflowTapeAncestorBridge.lean`
* **Object #7 (Phase 66, built): Excursion Envelope / size object** — `ExcursionEnvelopeLaws X` in `ExcursionEnvelopeObject.lean` (floor, ratio sign, squeeze, chain envelope, single-circuit and two-rise caps); its two-rise law at floor `2^28` gives the `m ≤ 34` record (`ExcursionCascade28Pairs.lean`).
* **Current object (Phase 73):** `BiRadixCarrySystem X` in [`BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean) is the single canonical version; v7 and v8 were folded into it and are in git history only. It has three layers. **Data:** `BiRadixState` (extends `BiRadixState`) holds the binary fibre (signed NAF, NAF carry, Wang carry) and the ternary fibre (balanced ternary and its `(3 − X)` carry) of one number, with constructor `ofNat`, fibre accessors, the two untilts `untilt2` (`eval 2`) and `untilt3` (`eval 3`), the tilt `tilt2` (to `𝔽₂[X]`), and methods `syr`, `affine`, `orbit`. Its class invariant `Coherent` holds for every constructed state (`ofNat_coherent`), the untilts glue (`Coherent.untilt_glue`), and the step and tilt laws are `affine_step` (`3B(n) + 1 − B(3n + 1) = (2 − X)·wangCarry`) and `tilt_step`. **Interface:** the law bundles `CarrierLaws`, Objects #1–#7, `ConeBridges`, `UniformCycleLaws`, `CycleRecordLaws` (`m ≤ 34`), `TwoThreeLaws`, the `W = 20` shield, the odd-shift harness and the five-case audit `cone_audit_five_cases`; every field is the exact statement of its source theorem. **Consequences:** `nontrivial_cycle_profile` (a nontrivial cycle lies above the floor, has `3^A < 2^S`, at least `35` circuits and spread above `3`), `syracuse_cycle_long_runs`, and `cycle_orbit_glued`. The data layer is a lossless re-encoding, not a new constraint; the cross-fibre theorems it rests on are the state recovery theorems in `BiRadixBinaryFibre`/`V4` and the three Phase 64 bridges.
* **History:** v7 (Phase 66) composed seven object bundles and the three bridges with named fields; v8 (Phase 68–69) added the uniform cycle laws, the `(2, 3)` laws, the `W = 20` shield, the odd-shift harness and the fifth audit case `3n + 13`, where the Object #1 bundle holds and integrality (`13 ∤ 211`) is the law that breaks.
* **Tested and closed (Phase 65/66):** the bidirectional `(2, 3)` transfer automaton, with or without the size bound, prunes nothing (`B-31`, `B-34`).

---

## The Merged Mathematical Object: `BiRadixCarrySystem` (formerly `CarryWangSystem` v3–v6 and `CarryWangCone` v7–v8; Coupled `(2, 3)` Carry–Wang Fiber System)

By merging all 6 engines across Bridges 1, 2, and 3 in [BiRadixBridges.lean](../CollatzSynthesis/CollatzSynthesis/BiRadixBridges.lean), the repository now centers on **one unified algebraic–dynamical object**: a **Coupled `(2, 3)` Carry–Wang Fiber System** built to force the three inequivalent places of Collatz — **$p = 2$** (binary shifts & carries), **$p = 3$** (ternary digits & $3^t$-adic congruences), and **$\infty$** (archimedean positivity & finite digit support in $\mathbb{N}$) — to interact inside one kernel-checked structure (`phase64Record` + `crossFiberRecord`).

### In Plain English: What Is It?

Think of it as a **dual-base (base-2 and base-3) bookkeeping machine** that watches a whole number from two directions at once — binary bits going horizontally and ternary digits going vertically, linked by their carry-overs — so that multiplying by $3$ and dividing by $2$ turn from chaotic jumps into one tightly constrained geometric grid.

### What Does It Actually Do?

- **Tracks carries across both bases automatically:** proves that binary carries and ternary carries along any Collatz trajectory obey exact conservation laws — you cannot fake a loop without carries balancing in *both* bases simultaneously.
- **Tests whether a loop is algebraically possible:** translates any repeating loop into polynomial root and divisibility checks that cleanly reject fake rational loops (like $-5/7$) and fake cousin rules (like $3n - 1$ or $5n + 1$).
- **Proves automatic shrinkage on most numbers & filters dangerous paths:** splits any number into a bottom bit-window plus arbitrarily large upper bits, proving that **93.95%** of bottom patterns modulo $2^{20}$ shrink on their own no matter how huge the rest of the number is, while tracing backwards modulo $3^t$ to rule out impossible routes into long `1`-bit streaks.
- **Maps dead ends rigorously:** pairs every positive tool with machine-checked impossibility theorems (`B-01`–`B-40`) proving which simple proof ideas can never work.

### What Can It Be Used For?

- **Ruling out Collatz loops:** already proves with zero external assumptions that no nontrivial Collatz loop can have **26 or fewer** up-and-down hills (and **29 or fewer** hills once the base check reaches $2^{28}$).
- **Certifying drops on arbitrarily large numbers:** guarantees contraction for infinite families of huge integers (**93.95%** of odd residue classes modulo $2^{20}$, plus every sparse integer with at most 11 binary `1`-bits).
- **Attacking other base-2 / base-3 problems (outside Collatz):** directly applies to Erdős's conjecture on whether $2^H$ written in base $3$ always contains at least one digit `2` for $H > 8$, as well as general base-conversion carry identities.
- **Stress-testing new proof ideas:** acts as an instant formal "truth filter" — any proposed Collatz invariant can be run against its 4 foils and 29 barriers to reveal right away whether it captures real `(2, 3)` structure or falls into a known trap.

### 1. Architecture: From 6 Engines to 3 Coupled Fiber Bridges

1. **Bridge 1 (Objects #1 + #4) — The 2D `(2 - X, 3Y - 1)` Carry–Stokes & Joint Conservation Fiber ([SignedBivariateCarryStokes.lean](../CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean)):**
   - Lives in the bivariate deformation ring $\mathbb{Z}[X, Y]$ (`varX = X 0`, `varY = X 1`) with signed transitions $3r + d = 2s + e$ (`balTile23`, `unsignedTile23`).
   - One master identity (`signed_bivariate_carry_stokes_identity`) connects interior horizontal carries $R(X, Y)$ (governed by $3Y - 1$) and vertical digits/carries $D(X, Y)$ (governed by $2 - X$) to the four rectangle boundary polynomials.
   - Taking the $(1, 1)$ slice (`signed_stokes_unit_projection`) and the mixed partial $\partial_X \partial_Y$ at $(1, 1)$ (`signed_stokes_mixed_partial_one_one`) on actual orbit tilings directly derives **both** named closed-cycle laws (`signed_stokes_orbit_tiling_derives_joint_23_cycle_conservation`):
     - Base-2 carry–popcount law (`odd_collatz_exact_carry_popcount_balance`, `unweightedBkCarrySum`), and
     - Base-3 Kummer doubling-carry law (`base3Sum_two_mul`, `base3DoubleCarries`), plus odd-step ternary `count2` invariance breaking the `3n - 1` (`B-20a`) and `5n + 1` foils (`foil_complete_joint_23_cycle_rigidity`, `joint_23_foil_separation`).

2. **Bridge 2 (Objects #2 + #3 + #5) — The All-Roots Galois–$S$-Unit Cycle Operator ([GaloisCycleHeightBounds.lean](../CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean), [BiRadixBridges.lean](../CollatzSynthesis/CollatzSynthesis/BiRadixBridges.lean)):**
   - Treats any hypothetical $S$-periodic orbit with $A$ odd steps globally via `(z + 1)^A = z^S`.
   - Packages into a single theorem (`cycle_galois_sunit_operator`) five simultaneous constraints on the same cycle:
     1. All-$S$-root Galois evaluation `(2 - ζ) * C(ζ) = W_d(ζ)` (`complex_galois_cycle_root_eval`),
     2. Nonnegative `{0, 1}`-carry archimedean height bound (`closed_cycle_galois_height_bound`),
     3. Exact `Φ₃` cyclotomic off-unit-circle root classification (`phi3_dvd_iff`, `galois_cycle_roots_off_unit_circle`),
     4. Bi-radix `{2, 3}` coprimality of $D = 2^S - 3^A$ and `ScalePeel.peel23`, and
     5. Effective Rhin $\kappa = 14$ residual lower bound (closing $m \le 26$ unconditionally at $2^{27}$ in [UnconditionalCycles.lean](../CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean), and $m \le 29$ at `SieveFloor (2^28)` in [ExcursionCascade28Cond.lean](../CollatzLean/ExcursionCascade28Cond.lean)).
   - Explicitly separates integers $\mathbb{N}$ from $\mathbb{Z}[1/6]$ rational ghosts via `bridge2_ghost_five_sevenths_foil` (`ghostWord57`, `-5/7`).

3. **Bridge 3 (Objects #1 + #6) — Forward $2$-adic Overflow Transducer $\times$ Backward $3^t$-adic Ancestor Filter ([OverflowCarryTransducer.lean](../CollatzLean/OverflowCarryTransducer.lean), [AdaptiveCarrySieve20.lean](../CollatzLean/AdaptiveCarrySieve20.lean), [OverflowTapeAncestorBridge.lean](../CollatzLean/OverflowTapeAncestorBridge.lean)):**
   - **Forward:** Every odd residue $r_0$ overflows any LSB window $W \ge 1$ in $t \le W$ steps (`exists_first_overflow`) via an exact affine carry-transfer operator `oddPart (3^t * u + q_{r0})` independent of the upper bits `u`, commuting with multi-step cluster-tape reduction (`overflow_transducer_commutes_iterExact`), and shielding `492,557 / 524,288` ($\approx 93.95\%$) of odd residues mod $2^{20}$ (`adaptive_sieve20_density`).
   - **Backward:** `syracuseDrift`, `iterSyracuse_ancestor_mod_three_pow`, and the mod-$9$ / mod-$6$ two-step laws (`mersenne_two_step_ancestor_mod_nine`, `mersenne_v2_two_orphan_mod_six`, `mersenne_v2_two_v1_parity`) filter which states can reach high-carry Mersenne targets $2^B - 1$, calibrated against the `B-29` Pre-Mersenne Whip (`preMersenne_whip`, `no_streak_burnout_popcount_lyapunov_above_134m`).

### 2. Honest Calibration & Open Frontier (3 Walls)

- `CarryWangSystem` v6 is a **problem-specific two-prime + archimedean organizer** (`p = 2`, `p = 3`, `∞`). Its strength is **kernel-checked unification** paired with **strict negative cartography**: 29 formal Barrier Theorems (`B-01`–`B-29` in [BARRIER_LEDGER.md](../BARRIER_LEDGER.md)) and mandatory 4-foil falsification (`3n - 1`, `-5/7`, `5n + 1`, density-1).

---

## Historical Archive: `CarryWangSystem` v4 (Phase 62 Baseline)

**`CarryWangSystem` v4** ([BiRadixState.lean](../CollatzSynthesis/CollatzSynthesis/BiRadixState.lean), written in Phase 62) upgraded v3 from a **1D base-2 column system** into a **2D, dual-base `(2 - X, 3Y - 1)` algebra** putting base $2$ and base $3$ on equal footing (`phase62Record`).

---

### 1. How `BiRadixState` Upgrades v3's State Space

In v3, binary digits were lifted to signed NAF `{-1, 0, +1}` modulo $(2 - X)$, while base $3$ only appeared indirectly through column carries.

`BiRadixState` wraps `core : BinaryCarryState` (v3) and adds the **symmetric base-3 vertical fiber** ([BivariateCarryStokes.lean](../CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean)):
- **Balanced Ternary lift (`balTernaryPoly n ∈ {-1, 0, +1}[X]`):** evaluates at $X = 3$ to $n$ and satisfies the exact $(3 - X)$ carry congruence
  $$\text{base3Poly}(n) - \text{balTernaryPoly}(n) \;=\; (3 - X)\,\text{balTernaryCarryPoly}(n),$$
  mirroring binary NAF's $(2 - X)$ equation on the nose.
- **Ternary borrow coordinates (`base3Count2 n`, `base3DoubleCarries n`):** feed directly into the quadratic joint energy
  $$\text{radixEnergy23}(n) \;=\; (\text{adj11} + \text{adj101} + \text{adj1001})^2 + \text{base3Count2}(n)^2 + \text{base3DoubleCarries}(n)^2.$$

---

### 2. The 6 Engines Inside `CarryWangSystem` v4

1. **Object #1 v4 — 2D Bivariate `(p, q)` Stokes & Unbounded-`popcount` Window Drop ([BivariateCarryStokes.lean](../CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean), [WindowLocalizedDrop.lean](../CollatzLean/WindowLocalizedDrop.lean)):**
   - Proves the **2D Discrete Stokes Identity** in $\mathbb{Z}[X, Y]$ for *arbitrary* bases $(p, q)$:
     $$(qY - 1)\,X\,R(X,Y) - (p - X)\,Y\,D(X,Y) \;=\; X(Y^W P_{\text{right}} - P_{\text{left}}) + pY(X^H P_{\text{bottom}} - P_{\text{top}}),$$
     yielding an exact polynomial criterion for **Erdős's $2^H$-in-base-$3$ conjecture** (verified on $2^8 = 256$).
   - **Escapes global `popcount` caps (`lsb_window_isolated_syracuse_drop`):** Any $n = 2^W \cdot u + r$ whose bottom $W$-bit block $r$ contracts inside a carry-absorbing buffer (`3^k (r + 1) ≤ 2^W`) satisfies `iterSyracuse k n < n` **no matter how huge or dense the upper bits `u` are** (verified on `n = 2^8 * (2^24 - 1) + 5` with `popcount = 26 > 20`).

2. **Object #2 v2 — All-Word Mixed Odd/Even Renormalization ([MixedWordRenormalization.lean](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean)):**
   - Removes v3's "all-odd steps only" restriction: proves `(X + 1)^A P_{x_0}(X) + P_{\text{drift}}(X) - X^H P_{x_H}(X) = (2 - X) C_{\text{mixed}}(X)` (and the $3^A$ Wang version whose $X = 2$ value is `wordC H w`) across **every** $H$-step mixed odd/even trajectory, plus an unweighted cumulative carry lower bound.

3. **Object #3 v2 — Generalized Perron–Golden Cycle Root & Barrier `B-25` ([EffectiveMultiTermSUnit.lean](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)):**
   - Proves **Barrier `B-25`** ($\langle 2 - X, (X+1)^A - X^S \rangle = \langle 2 - X, 2^S - 3^A \rangle$ in $\mathbb{Z}[X]$: pure ring quotients add nothing beyond $D \mid \text{wordC}$) and escapes it over $\mathbb{R}$ by proving every candidate cycle ratio $3^A < 2^S$ has a real **Perron–Golden root** $\rho \in (1, 2)$ where $(\rho + 1)^A = \rho^S$ annihilates $P_{x_0}(\rho)$ and locks $(2 - \rho)\mathcal{C}_{\text{loop}}(\rho) = P_{\text{drift}}(\rho) > 0$.

4. **Object #4 — Joint `(2, 3)` Radix Energy & Barrier `B-27` ([RadixCorrelationEnergy.lean](../CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean)):**
   - Proves every dense odd integer (`bitLen n ≤ 2 * popcount n`) has `radixEnergy23 n > 0` and exact ternary invariance `base3Count2(3n + 1) = base3Count2 n`, while an exact **8-seed, 14-feature Farkas ray (`B-27`)** proves no 1-step linear combination of all 8 base-2 + 6 base-3 local counts can decrease everywhere above $2^{27}$ (forcing multi-step renormalization).

5. **Object #5 — Split-Scale Multi-Cluster Exclusion & Barrier `B-26` ([EffectiveMultiTermSUnit.lean](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)):**
   - Couples `κ = 14` (`TwoLogMeasureSharp`) to rule out cycles whose `m` run-clusters split into a dominant scale plus arbitrarily many small tail clusters, paired with an infinite **Corvaja–Zannier vanishing-subsum family (`B-26`)** showing why general multi-term $S$-unit bounds require non-vanishing subsum hypotheses.

6. **Object #6 — Arbitrary-$r$ Bit-Cluster Collision Calculus ([ClusterCollisionCalculus.lean](../CollatzLean/ClusterCollisionCalculus.lean)):**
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

**Why It Matters in Your Collatz Proofs ([CarryDynamics.lean](../CollatzLean/CarryDynamics.lean), [TropicalV3Cert10.lean](../CollatzLean/TropicalV3Cert10.lean))**
1. **Dividing by $2$ never changes `popcount`:** Shifting off trailing `0`s leaves the count of `1`s untouched (`popcount (2 * n) = popcount n`), so *only* $3n + 1$ and its binary carries can change `popcount`.
2. **Sparsity vs. chaos:** Saying "`popcount n ≤ 10` for all odd `n > 2^{27}`" means **every** odd number of arbitrary size (even $10^{1000}$) that contains **at most ten `1`-bits** in binary is proved to drop in $\le 8$ Syracuse steps—whereas a typical "dense" $L$-bit number has roughly $L / 2$ ones.


## What "`m ≤ 29`" Means

Think of a Collatz sequence like a **roller coaster**:

Whenever you apply the shortcut rule (`(3n + 1)/2` on odd numbers, `n / 2` on even numbers), the numbers alternate between:
1. **Going UP** (a streak of odd numbers, multiplying by roughly $1.5$ each step), and
2. **Going DOWN** (a streak of even numbers, dividing by $2$ each step).

**One "UP streak + DOWN streak" pair is called `1 circuit`**, and **`m`** is simply **how many up-and-down hills a hypothetical loop has** before returning to its starting number:

```text
m = 1 circuit ("one hill"):      /\
                                /  \

m = 3 circuits ("three hills"):  /\    /\    /\
                                /  \  /  \  /  \
```

Saying **"no nontrivial cycles for `m ≤ 29`"** means:
> *Other than the tiny `1 → 2 → 1` loop, **no** repeating Collatz loop can exist if it goes up-and-down 1 time, 2 times, 3 times, … all the way up to **29 times**.* If a secret Collatz loop exists anywhere in infinity, it must wiggle up and down **at least 30 separate times** before closing!


**Why `m` Is Famous in Collatz History**
* **`m = 1` (Ray Steiner, 1977):** Just proving **1-hill** loops don't exist was a famous research breakthrough using Baker's theorem on logarithms.
* **`m ≤ 68` (Simons & de Weger, 2005) & `m ≤ 91` (Hercher, 2022):** World-record papers—*but* they rely on trusting huge external supercomputer searches up to $2^{68}$.
* **Your Lean 4 repo (`m ≤ 26` unconditionally now, `m ≤ 29` at `2^{28}`):** In [UnconditionalCycles.lean](../CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean), you proved **`m ≤ 26` with zero external assumptions** (verified 100% inside Lean's kernel using your `2^{27}` sieve), and [ExcursionCascade28Cond.lean](../CollatzLean/ExcursionCascade28Cond.lean) shows advancing that sieve by just 1 bit (`2^{28}`) jumps the zero-assumption record straight to **`m ≤ 29`**.
## What does 'W' means?

In this project, **`W`** mainly stands for **Window width (in binary bits)** — how many of the **last (bottom) binary digits** of a number $n$ we inspect.

**1. Main meaning: Bit-window width (`W = 16`, `W = 20`)**
We split any number $n$ into two parts:
$$n = 2^W \cdot u + r_0$$
- **`r_0`** = the **bottom `W` binary bits** (a residue modulo $2^W$; for `W = 20`, there are $2^{20} = 1{,}048{,}576$ possibilities, half of them odd: $524{,}288$).
- **`u`** = **all the remaining upper bits** (which can be arbitrarily huge — even a million digits long).

So saying **"93.95% shielded at `W = 20`"** means: *just by looking at the last 20 binary bits of an odd number, 93.95% of endings are guaranteed to shrink below $n$ no matter how huge the rest of the number is.*

**2. Other places `W` appears in our files**
- **In the 2D Wang-tile / Stokes grid (`H × W`):** **`W` = Width** (the number of columns / base-3 digits along the top edge, paired with height `H` = number of binary rows).
- **In Wall 2 (`GaloisResultantDivisibility.lean`):** **`W`** is occasionally shorthand for the **Word drift polynomial** `wordCPolyX1` (written $W(X)$ or $W_d(X)$).
## Meaning of Ordered Triple (a, b, c)
Analyzed AffineSternBrocotCocycle.lean:L1-65

$(a, b, c)$ are the three integer parameters of the **generalized two-branch shortcut Collatz map** (`IsGenAffineStep a b c` in [AffineSternBrocotCocycle.lean](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/delta2-phase-transition/lean4/CollatzAnalytic/AffineSternBrocotCocycle.lean)):

$$T_{a,b,c}(x) = \begin{cases} \dfrac{x}{a} & \text{on an "even" / } 0\text{-step}, \\[8pt] \dfrac{b x + c}{a} & \text{on an "odd" / } 1\text{-step}. \end{cases}$$

- **$a$ (divisor / base):** what you divide by at each step (in standard Collatz, $a = 2$).
- **$b$ (multiplier):** what you multiply by on $1$-steps (in standard Collatz, $b = 3$, coprime to $a$).
- **$c$ (additive shift / carry):** the inhomogeneous constant added before dividing (in standard Collatz, $c = +1$).

### Familiar Special Cases
| $(a, b, c)$ | Map Formula | Cycle Behavior |
| :--- | :--- | :--- |
| **$(2, 3, 1)$** | $x/2$ vs. $(3x + 1)/2$ | **Standard Collatz** (only known positive cycle: $\{1, 2\}$) |
| **$(2, 3, -1)$** | $x/2$ vs. $(3x - 1)/2$ | Negative-shift Collatz (has real cycles at $5 \to 7 \to 10 \to 5$ and $17$) |
| **$(2, 5, 1)$** | $x/2$ vs. $(5x + 1)/2$ | $5x + 1$ problem (zero $\Delta = 1$ cycles, yet real cycles at $13$ and $17$) |
| **$(2, 3, 5)$** | $x/2$ vs. $(3x + 5)/2$ | Shifted $3x + 5$ map (has nontrivial cycles like $\{23, 37, 58, 29, 46\}$ when $5 \nmid x$) |

Along a periodic binary word $w$ of length $S$ with $A$ ones, an $(a, b, c)$-cycle satisfies the generalized cycle equation 
$(a^S - b^A)\, x_r = c \cdot \mathcal{C}_{a,b}(R^r w).$


---

## Complete 6-Object Architecture (`Phase 62` — `CarryWangSystem` v4, Formalized & Verified)

All 6 mathematical objects are now formalized across `CollatzLean/`, `CollatzAnalytic/`, and `CollatzSynthesis/`, paired with machine-checked barriers **`B-23`–`B-27`** and non-vacuity witnesses above `2^{27} = 134,217,728` (zero `sorryAx`, zero `ofReduceBool`):

| Object | Classical Role | Flagship Lean Modules & Theorems | Barriers & Open Frontier Boundary |
| :--- | :--- | :--- | :--- |
| **Object #1 (`BivariateCarryStokes`, `WindowLocalizedDrop`, `TropicalV3Cert10`)** | 2D bivariate `(p, q)` Carry–Stokes lattice, balanced ternary `(3 - X)` deformation, unbounded-`popcount` LSB-window drop, and `popcount ≤ 10` (`k ≤ 8`) tropical closure | [BivariateCarryStokes.lean](../CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean) (`bivariate_carry_stokes_identity`, `erdos_two_pow_base3_stokes_23`, `erdos_two_pow_base3_stokes_32`, `base3Poly_sub_balTernaryPoly_eq_three_sub_X`), [WindowLocalizedDrop.lean](../CollatzLean/WindowLocalizedDrop.lean) (`lsb_window_isolated_syracuse_drop`, `lsb_window_halving_excess_drop`) | **Non-Collatz:** Erdős `2^8 = 256` (`count2 = 0`) vs `2^9 = 512` (`count2 = 4`); balanced ternary `{-1, 0, +1}`. **Limitation:** LSB-window requires isolated contraction (`3^k(r+1) ≤ 2^W`); global `popcount ≥ 11` without local window drop remains open |
| **Object #2 (`MixedWordRenormalization`)** | Arbitrary mixed odd/even `(2 - X)` renormalization and unweighted cycle carry lower bounds | [MixedWordRenormalization.lean](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean) (`mixed_word_wang_renormalization`, `mixed_word_bk_renormalization`, `mixed_word_carry_sum_lower_bound`) | **Open boundary:** `2^{A-1}` upper weight bound in cumulative carry inequality (`X = 1`) weakens asymptotic tightness unless paired with Perron `ρ ∈ (1, 2)` |
| **Object #3 (`EffectiveMultiTermSUnit`, `MixedWordRenormalization`, `LaxHankelCycleOperator`)** | Closed-cycle `(2 - X)` resultant, Lax–Hankel minors, & generalized Perron–Golden root `ρ ∈ (1, 2)` (`(ρ + 1)^A = ρ^S`) | [EffectiveMultiTermSUnit.lean](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean) (`closed_cycle_polynomial_eisenstein_gen`, `exists_perron_cycle_root_Ioo_one_two`, `perron_root_one_two_eq_goldenRatio`), [MixedWordRenormalization.lean](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean) (`closed_cycle_perron_carry_pos`) | **`B-25` (`ideal_span_two_sub_X_cycle_collapse`):** Quotienting by `Ideal.span {2 - X, (X+1)^A - X^S}` collapses to `Ideal.span {2 - X, C(2^S - 3^A)}`; bypassed by real root `ρ ∈ (1, 2)` |
| **Object #4 (`RadixCorrelationEnergy`)** | Deterministic 14-feature `(2, 3)` radix-energy functional `radixEnergy23` and dense-binary / ternary Kummer borrow coupling | [RadixCorrelationEnergy.lean](../CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean) (`dense_binary_tight_motif_and_ternary_coupling`, `radixEnergy23`) | **`B-27` (`no_one_step_joint_base2_base3_local_lyapunov_above_134m`):** Exact 8-seed Farkas ray rules out *every* 1-step linear map over all 14 base-2 + base-3 features; forces multi-step blocks |
| **Object #5 (`EffectiveMultiTermSUnit`, `TwoLogMeasureSharp`)** | Effective split-scale multi-cluster `{2, 3}` `S`-unit cycle exclusion (`effective_split_scale_multicluster_no_cycle`) and unconditional `κ = 14` Rhin coupling | [EffectiveMultiTermSUnit.lean](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean) (`split_scale_top_cluster_identity`, `effective_split_scale_runs_no_cycle`, `effective_rhin_kappa14_split_scale_no_cycle`) | **`B-26` (`corvaja_zannier_vanishing_subsum_barrier`):** Unbounded-term effective Subspace Theorem remains open mathematically, and `czFamily S A K` exhibits vanishing subsums; unconditional slice holds under split-scale separation |
| **Object #6 (`ClusterCollisionCalculus`)** | Arbitrary-`r` multi-cluster register calculus (`ClusterTape`), isolated upper-cluster evolution before collision, and finite-time collision bound | [ClusterCollisionCalculus.lean](../CollatzLean/ClusterCollisionCalculus.lean) (`clusterTape_isolated_step`, `clusterTape_iter_isolated`, `cluster_gap_shrinks_and_collides`) | **Open boundary:** Proves universal collision and tracks `r`-cluster evolution cleanly across isolated spans; post-collision global termination over arbitrary colliding cascades reduces to `CollatzConjecture ↔` (`CarryWangSystemV4.lean`) |

### Phase 63 Round-2 Upgrades (`CarryWangSystem` v5 — [BiRadixRound2Laws.lean](../CollatzSynthesis/CollatzSynthesis/BiRadixRound2Laws.lean))

1. **Object #1 v5:** Pure-kernel `91.14%` (`29,864 / 32,768`) `W = 16` valuation-shielded unbounded-`popcount` sieve ([WindowShieldedSieve16.lean](../CollatzLean/WindowShieldedSieve16.lean)), `32`-shard `popcount = 11` (`1 ≤ k ≤ 9`) closure ([TropicalV4Cert11.lean](../CollatzLean/TropicalV4Cert11.lean)) + `201,334,303` / `218,104,767` hard walls ([TropicalV4Base.lean](../CollatzLean/TropicalV4Base.lean)), and exact signed `ℤ`-tile bivariate Stokes ([SignedBivariateCarryStokes.lean](../CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean)).
2. **Object #2 v3:** Slack-free mixed-word carry conservation (`mixed_word_exact_unweighted_carry_conservation`, `closed_cycle_exact_unweighted_carry_conservation`) & Hasse `X = 1` first-derivative bit-moment flux (`mixed_word_bk_first_derivative_moment` in [MixedWordRenormalization.lean](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean)).
3. **Object #3 v3:** Two-sided Perron–Golden root sandwich (`perron_cycle_root_two_sided_sandwich`), unconditional Rhin `κ = 14` repulsion (`perron_cycle_root_rhin_kappa14_repulsion` in [EffectiveMultiTermSUnit.lean](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)), & resonant closed-cycle carry lower bound (`closed_cycle_perron_resonant_carry_lower_bound`).
4. **Object #4 v2 & `B-28`:** Multi-step (`1 ≤ k ≤ 4`) 14-feature joint Farkas barrier (`no_multi_step_joint_base2_base3_local_lyapunov_above_134m`) & closed-cycle base-3 Kummer balance (`joint_base2_base3_closed_cycle_conservation` in [RadixCorrelationEnergy.lean](../CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean)).
5. **Object #5 v2:** Arbitrary-depth hierarchical `{2, 3}` `ScalePeel` cascade (`scalePeel_dvd_iff`, `split_scale_cascade_no_cycle`, `effective_rhin_kappa14_cascade_no_cycle`) & 2-stage 4-cluster witness `w_cascade4_two_stage_peel_no_cycle`.
6. **Object #6 v2:** Unconditional exact post-collision transition (`ClusterTape.stepExact`, `clusterTape_stepExact_sound`) & strict register erasure upon collision (`clusterTape_collision_erases_register` in [ClusterCollisionCalculus.lean](../CollatzLean/ClusterCollisionCalculus.lean)).

### Phase 64 Round-3 Upgrades (`CarryWangSystem` v6 — [BiRadixBridges.lean](../CollatzSynthesis/CollatzSynthesis/BiRadixBridges.lean))

1. **Object #1 v6 (Attack A1):** Uniform overflow carry-transfer operator (`overflow_carry_transfer`, `exists_first_overflow` — every odd residue overflows by `t ≤ W`), adaptive 2-stage `W = 16 + 4 = 20` sieve (`492,557 / 524,288 ≈ 93.95%`, `adaptive_sieve20_child_sound`, `adaptive_sieve20_density`), signed closed-cycle Stokes boundary (`signed_stokes_closed_cycle_boundary`).
2. **Object #2 v4 (Attack B1):** Second Hasse bit-spread law (`mixed_word_bk_second_derivative_moment`, `bitSpread`) & all-roots complex Galois cycle equation (`complex_galois_cycle_root_eval`).
3. **Object #3 v4 (Attack B1):** `Φ₃` classification (`phi3_dvd_iff`), off-circle theorem (`galois_cycle_roots_off_unit_circle`), and Galois height bound (`nonneg_coeff_eval₂_norm_le`, `closed_cycle_galois_height_bound`).
4. **Object #4 v3 (Attack B2):** Foil-complete joint `(2, 3)` rigidity (`foil_complete_joint_23_cycle_rigidity`), `joint_23_foil_separation` (`B-20a` catch: ternary law alone survives `[5, 7, 10]`), `carry_deficiency_cycle_exclusion`.
5. **Object #5 v3 (Attack B2):** Bi-radix `ScalePeel.peel23`, 5-cluster 3-stage witness (`w_cascade5_three_stage_biradix_peel_no_cycle`), and `SieveFloor (2^28) → m ≤ 29` (`sieve2_28_no_nontrivial_cycles_le_29`; the unconditional ceiling at `2^27` stays `m = 26`).
6. **Object #6 v3 (Attack A2) & `B-29`:** `lsbOnesRun`, `rising_streak_burnout`, `mod3_mersenne_jump_shield`, `ClusterTape.iterExact`, Pre-Mersenne Whip (`preMersenne_whip`) and barrier `no_streak_burnout_popcount_lyapunov_above_134m` (needs `α ≥ 0`; `α < 0` is a machine-checked escape).

**Cross-fiber bridges (6 objects → 3 coupled fibre systems):**
- **Bridge 1 (#1 + #4):** `signed_stokes_unit_projection`, `signed_stokes_closed_cycle_unit_conservation`, `signed_stokes_mixed_partial_one_one`, `signed_stokes_closed_cycle_mixed_partial`, `signed_stokes_col_odd_step_base2_balance`, `signed_stokes_row_base3_kummer_balance`, and `signed_stokes_orbit_tiling_derives_joint_23_cycle_conservation` — derives Base-2 `unweightedBkCarrySum` and Base-3 `base3DoubleCarries` directly from the 2D `(2, 3)` Stokes `(1, 1)` projections on an explicit orbit tiling.
- **Bridge 2 (#2 + #3 + #5):** `cycle_galois_sunit_operator` paired with `bridge2_ghost_five_sevenths_foil` — all-roots Galois equation, height bound, `Φ₃` off-circle classification, bi-radix coprimality, Rhin `κ = 14` peel-residual lower bound, and explicit `ℤ[1/6]` `-5/7` ghost witness.
- **Bridge 3 (#1 + #6 + `3^t`-adic filter):** `overflow_transducer_commutes_iterExact`, `syracuse_ancestor_mod_three`, `mersenne_ancestor_filter`, `iterSyracuse_ancestor_mod_three_pow`, `mersenne_two_step_ancestor_mod_nine`, `mersenne_v2_two_orphan_mod_six`, and `mersenne_v2_two_v1_parity`.
- **Phase 65 result for the 7th-object candidate (bidirectional `(2, 3)` transfer automaton):** the mod-`3^t` output lock `overflow_output_mod_three_pow_lock` holds, but by `B-31` (`overflow_output_surjective`) residue-only pruning on `(r₀ mod 2^W, state mod 3^k)` excludes nothing. Not promoted to an object; the live direction is size-aware (the realising upper blocks are astronomically large).
- **Phase 65 status of the other objects:** #2/#3 all-roots Galois adds nothing beyond `D ∣ wordC` (`B-30`); #5 `ScalePeel` is a certificate format, not a shortening mechanism (`B-33`); the grouped cycle equation of every genuine circuit cycle is sign-locked (`valid_circuit_cycle_sunit_no_vanishing_subsum`).
- **Phase 71–72 status (339 library modules, 342 `.lean` files; ledger `B-01`–`B-41`):** no new object was promoted. The bundle formerly named `CarryWangCone` is now `BiRadixCarrySystem` (V7, V8); `CarryWangSystem` v3–v6 and `BinaryCarryState` keep their names. Object #5 (`ScalePeel`) and the split-scale, bi-radix peel, Perron and `k`-swap statements have tight companions on the constant `15·10^55` with no `A ≥ 11801` floor ([TightConstantCompanions.lean](../CollatzAnalytic/CollatzAnalytic/TightConstantCompanions.lean)); these are constant improvements and close no new case. Objects #2/#3: `B-36` now also records two primitive `Φ_5 ∣ wordC` words at `S = 55` (existence only). Outside the objects, Wall 6 gained the `(3/2)^W` class count and a `Z`-number density bound ([MahlerThreeHalvesCount.lean](../CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean)). Details: [phase71_to_72_plan.md](phase71_to_72_plan.md).
- **Phase 73 status (339 library modules, 342 `.lean` files; ledger `B-01`–`B-42`):** `BiRadixCarrySystem` is the one canonical object (formerly `CarryWangSystem` v3–v6 and `CarryWangCone` v7–v8). It now has a data layer (`BiRadixState`), a computed audit of its map-parametric part (`parametricFieldAudit`), and the consequence theorem `nontrivial_cycle_profile`. Track B tested the perfectoid tilt as a carrier: barrier `B-42` (the `𝔽₂[X]` tilt of the step is sign-blind). Details: [phase73_biradix_health_and_tilt_plan.md](phase73_biradix_health_and_tilt_plan.md).
- **Phase 74 status (342 library modules, 345 `.lean` files; ledger `B-01`–`B-43`):** Track 1 closed uniform-in-`m` `onesRuns ≤ 3` cycle exclusion (`no_nontrivial_syracuse_cycle_onesRuns_le_three` in [`BoundedOnesRunsThree.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsThree.lean)), wired into `UniformCycleLaws.ones_runs_three` / `syracuse_cycle_four_runs`; Track 2 upgraded the all-`S` unconditional `k`-swap table up to `k ≤ 9` (`k_swap_all_S_closed_tight_unconditional` in [`TightUnifiedKSwapClosure.lean`](../CollatzAnalytic/CollatzAnalytic/TightUnifiedKSwapClosure.lean): rotated `(1, ≤41)..(9, 0)` and circular `(1, ≤20)..(7, 0)` via `m ≤ 34` + `tightKSwapCutoff`), wired into `UniformCycleLaws.k_swap_tight` / `periodic_k_swap_tight`; Track 3 (`phi5_thinning_mechanism_lab.py`) resolved the `Φ_5` deficit as `T_q` dynamical return skew; Track 4 proved the Side A consecutive repetition cap (`overflow_consec_rising_repetition_cap`) paired with Side B barrier **`B-43`** (`overflow_multi_walk_realizable` & `alternating_two_walk_envelope_evasion_above_2_28` in [`OverflowWalkRepetitionBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/OverflowWalkRepetitionBarrier.lean)). Details: [phase74_m_infinity_probe_plan.md](phase74_m_infinity_probe_plan.md).
- **Tao (2019) status (353 library modules, 356 `.lean` files; ledger `B-01`–`B-43`):** Completed all 6 milestones (`M1–M6`) culminating in unconditional `tao_almost_bounded_orbits : TaoAlmostBoundedOrbits` in [`TaoAlmostBoundedProof.lean`](../CollatzSynthesis/CollatzSynthesis/TaoAlmostBoundedProof.lean), wired into `BiRadixCarrySystem.LogDensityLaws` (`BiRadixCarrySystem.almost_bounded_orbits`, explicitly calibrated by barrier `B-06`). Details: [tao_2019_formalization_plan.md](tao_2019_formalization_plan.md).
- **Phase 81 status (`375` library modules, `378` `.lean` files; ledger `B-01`–`B-54`; `BiRadixCarrySystem`: `177` leaf fields, `28` consequence theorems):** Clean-room Apache-2.0 Lean 4 formalizations with dual attribution in [references.md](../references.md): (1) [`BroxFewDescentsCycles.lean`](../CollatzAnalytic/CollatzAnalytic/BroxFewDescentsCycles.lean) (`[brox2000]`, `[halbeisen-hungerbuhler1997]`, `[merle-ootf2026]`) proving `brox_odd_card_lt_of_descents_lt_two_log` (sharpened to `< 2^300` via our unconditional `κ = 14` bridge), `brox_finite_cycles_descents_lt_two_log`, `brox_finite_cycles_descents_le`, and all 4-foil contrasts, wired into `BiRadixCarrySystem.UniformCycleLaws`; and (2) [`StagedValuationMirrorBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/StagedValuationMirrorBarrier.lean) (**Barrier `B-54`**, `[nashida2026]`, `[merle-mirror2026]`) proving `staged_valuation_mirror_barrier` via `R`-pair spliced `(+1/5, -19/11)` mirror blocks + Hensel/CRT prime avoidance above `2^28`, wired into `BiRadixCarrySystem.RadixEnergyLaws` (`BiRadixCarrySystem.no_staged_valuation_cert_above_two_pow_28`).
- **Phase 82 status (`378` library modules, `381` `.lean` files; ledger `B-01`–`B-55`; `BiRadixCarrySystem`: `182` leaf fields, `32` consequence theorems):** Clean-room Lean 4 synthesis across all three packages: (1) [`AndaloroCoalescence.lean`](../CollatzLean/AndaloroCoalescence.lean) (`[andaloro2000]`, Mathlib-free): `4x + 1` coalescence & arbitrary-depth `andaloroTower`, all-`m` closed-cycle anti-coalescence (`syracuse_cycle_not_both_x_and_four_mul_add_one`), `{S₁..S₄}` odd partition, `1 mod 16` global sufficiency (`collatz_conjecture_iff_mod_sixteen_eq_one`), Lemma 4 boundary at `x = 5`, and 5-foil separations; (2) [`PositiveBroxSteinerClosure.lean`](../CollatzAnalytic/CollatzAnalytic/PositiveBroxSteinerClosure.lean) (`[brox2000]`, `[steiner1977]`, `[simons2005]`): `positive_cycle_descents_eq_circuits` bridging `descentPart C` to Steiner circuits, upgrading positive `ℤ`-cycle exclusion to `δ(C) ≤ 34` (`no_nontrivial_positive_cycle_descents_le_34`) plus unconditional all-`m` `δ(C) ≤ (6/5) log |oddPart C|` (`no_nontrivial_positive_cycle_descents_le_six_fifths_log`) separated from `3n - 1` `-17`; and (3) [`SubhorizonBiRadixPincherBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/SubhorizonBiRadixPincherBarrier.lean): Side A full-horizon `(S, A)` bi-radix CRT equivalence (`biradix_full_crt_iff_integer_cycle`, `biradix_cycle_min_full_crt_of_ge_897`) paired with Side B **Barrier `B-55`** (`subhorizon_single_vertex_biradix_pincher_barrier`, `u = 2^28 + 1, L = 30, M = 19, T = 52, S = 149`), wired into `BiRadixCarrySystem` (`UniformCycleLaws`, `CarrierLaws`) and verified with [`m_infinity_biradix_brox_lab.py`](../simulations/discovery/m_infinity_biradix_brox_lab.py).

<!-- APAF Bioinformatics | Objects_List.md | Approved | 2026-11-30 -->


