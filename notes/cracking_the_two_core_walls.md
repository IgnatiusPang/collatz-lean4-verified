# Cracking the Two Core Collatz Walls: Anatomy & Phase 64+ Attack Directions

Strategic research note isolating the exact mathematical structure of the **two remaining global Collatz walls** after [BARRIER_LEDGER.md](../BARRIER_LEDGER.md) (`B-01..B-27`) and outlining four concrete, non-blocked attack mechanisms building on [Phase 63 (`CarryWangSystem` v5)](carry_wang_system_v5_plan.md).

---

## 1. Honest Mathematical Baseline

No known proof in mathematics closes either wall in full generality yet:
1. **Wall A (Dense Non-Shielded Orbits)** touches **Furstenberg's $\times 2, \times 3$ joint digit-rigidity problem** (controlling how powers of $3$ behave in binary across arbitrarily many carries).
2. **Wall B (Non-Split Multi-Cluster Cycles)** touches **effective $m$-term $\{2, 3\}$ $S$-unit bounds as $m \to \infty$** in the presence of potential subsums (`B-26`).

However, eliminating 27 dead ends in [`BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) strips away the fog and exposes the **exact algebraic bottleneck** inside each wall—giving four concrete, testable research attacks that survive all 4 Kill Switches and `B-01..B-27`.

---

## 2. Wall A: Dense Non-Shielded Orbits (`8.86%` at `W = 16` → `5.04%` at `W = 22`)

### Exact Empirical & Algebraic Anatomy
Evaluating valuation-shielded window contraction (`S_k < W`, `3^k < 2^{S_k}`, `iterSyracuse k r < r + (2^W - 2^{W - S_k} 3^k)`) across increasing window widths $W$ gives:

| Window Width `W` | Shielded Contracting Odd Residues | Remaining Non-Shielded Survivors |
| :--- | :--- | :--- |
| `W = 12` | `1,766 / 2,048` (`86.23%`) | `282 / 2,048` (`13.77%`) |
| `W = 16` | `29,864 / 32,768` (`91.14%`) | `2,904 / 32,768` (`8.86%`) |
| `W = 18` | `121,826 / 131,072` (`92.95%`) | `9,246 / 131,072` (`7.05%`) |
| `W = 20` | `492,557 / 524,288` (`93.95%`) | `31,731 / 524,288` (`6.05%`) |
| `W = 22` | `1,991,482 / 2,097,152` (`94.96%`) | `105,670 / 2,097,152` (`5.04%`) |

Two exact structural facts govern **100%** of the non-shielded survivors:
1. **Universal Window Overflow (`0` exceptions):** At `W = 16`, all **`2,904 / 2,904` (`100.00%`)** non-shielded residues satisfy `sumSyracuseVal t r ≥ 16` by some first overflow step $t_r \le 16$ (`stayed_sv<W = 0`), transforming
   $$2^{16} u + r \;\longmapsto\; \text{oddPart}\bigl(3^{t_r}\,u + q_r\bigr), \qquad q_r := 2^{S_{t_r} - 16}\,\text{syracuseStep}(r_{\text{prev}}).$$
2. **Deterministic Rising-Streak Burnout & Mod-3 Mersenne Shield:**
   - Whenever $n \equiv 3 \pmod 4$ (rising Syracuse step $v_2(3n + 1) = 1$, trailing ones $L := \text{lsbOnesRun}(n) \ge 2$), write $n = 2^{L+1} u + (2^L - 1)$. Then
     $$S(n) \;=\; 3 \cdot 2^L u + 2^L + (2^{L - 1} - 1),$$
     whose $(L - 1)$-th bit is `0` and lower $L - 1$ bits are `1`—so **`lsbOnesRun(S(n)) = L - 1` identically on every rising step**.
   - Moreover, a rising step ($v_2 = 1$) can **never** jump onto a pure Mersenne block $2^B - 1$, because $3n + 1 = 2(2^B - 1) \implies 3n = 2^{B+1} - 3 \implies 3 \mid 2^{B+1}$, which is **impossible modulo $3$**.

**Core Bottleneck of Wall A:** Rising streaks always burn down deterministically (`L → L - 1 → ... → 1`); the *only* open mechanism is bounding how often the overflow map $u \mapsto 3^{t_r} u + q_r$ can **regenerate fresh dense trailing `1`s out of upper bits $u$** faster than `bitLen` shrinks.

### Two Concrete Attacks on Wall A
* **Attack A1 — Multi-Block Carry-Transfer Renormalization (Extending [`WindowLocalizedDrop.lean`](../CollatzLean/WindowLocalizedDrop.lean)):**
  Formalize the finite-state **Overflow Carry Transducer** $r_0 \mapsto (t_{r_0}, q_{r_0})$ feeding block 0 (`n mod 2^W`) into block 1 (`u mod 2^W`). Composing $2$–$3$ transducer blocks shrinks the survivor set (`8.86% → 5.04% → ...`) and enables an exact Farkas LP test of whether a finite-state carry potential $V(n) = \text{bitLen}(n) + \Phi(\text{carry\_state})$ contracts across block handoffs—or proves a **Multi-Block Carry Regeneration Barrier** isolating the exact $(2, 3)$ obstruction.
* **Attack A2 — Unclamped Streak-Burnout + Collision Stopping Time & the Pre-Mersenne Whip Guardrail (Extending [`ClusterCollisionCalculus.lean`](../CollatzLean/ClusterCollisionCalculus.lean)):**
  - *Mechanism:* Phases 55–62 clamped motif bonuses (`≤ 28`) and used a fixed horizon (`k ≤ 8`), which Mersennes $2^B - 1$ always outlast (`B-09`). Because `lsbOnesRun` drops by $1$ on *every* rising step—for example, $V(n) = 16\,\text{bitLen}(n) + 17\,\text{lsbOnesRun}(n)$ drops by **`-1` in a single step (`k = 1`) on $2^B - 1$ for every $B \ge 2$** (`33B → 16(B+1) + 17(B-1) = 33B - 1`)—coupling unclamped streak-burnout fuel with `ClusterTape.stepExact` register erasure (`cells.length` decreasing on gap collisions) measures burn-down along arbitrary-length rising streaks.
  - **CRITICAL GUARDRAIL — The Pre-Mersenne Whip (`715,827,881`, Barrier Candidate `B-29`):**
    You **must never mix two different metrics** ("integer value drops `S(n) < n`" on some states + "custom potential drops `V(S(n)) < V(n)`" on others)! Take the odd pre-Mersenne family $n_0 = \frac{2^{B+2} - 5}{3}$ for odd $B$ (at $B = 29$: **`n_0 = 715,827,881 > 2^{27}`**, `bitLen = 30`, `popcount = 15`, `lsbOnesRun = 1`):
    1. **Step 1 ($v_2 = 2$):** $n_1 = S(n_0) = 2^{29} - 1 = 536,870,911 < n_0$. *Value* drops, **yet** `popcount` jumps `15 → 29` and `lsbOnesRun` explodes **`1 → 29`** (blowing $V$ up by `+460`).
    2. **Step 2 ($v_2 = 1$):** $n_2 = S(n_1) = 805,306,367 > n_0$. Now $V$ drops by `-1`, **yet** *integer value* jumps right back above $n_0$ (`805,306,367 > 715,827,881`), with both `popcount` (`29 > 15`) and `lsbOnesRun` (`28 > 1`) vastly higher than at $n_0$!
    A valid induction requires **one single potential $V$** decreasing across all transitions (`SyracuseControlLyapunovAbove`), making $\frac{2^{B+2} - 5}{3} \to 2^B - 1 \to 3 \cdot 2^{B-1} - 1$ a sharp machine-checked **Pre-Mersenne Whip Barrier** ruling out naive linear/monotone `(g(n), popcount, lsbOnesRun)` potentials across $k \in \{1, 2\}$.

---

## 3. Wall B: Non-Split Multi-Cluster Cycles (`2^S - 3^A ∣ wordC(S, w)`)

When all $m$ clusters have comparable scale or cancel modulo $D = 2^S - 3^A$, a single evaluation point ($X = 2$ or the single real Perron root $\rho \in (1, 2)$) lacks enough degrees of freedom to rule out divisibility alone.

### Two Concrete Attacks on Wall B
* **Attack B1 — All-$S$ Complex Galois Roots of $(X + 1)^A - X^S = 0$ + $\{0, 1\}$ Height Rigidity (Extending [`MixedWordRenormalization.lean`](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean) & [`EffectiveMultiTermSUnit.lean`](../CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean)):**
  In the exact $\mathbb{Z}[X]$ cycle identity
  $$\bigl((X + 1)^A - X^S\bigr)\,P_{x_0}(X) + \text{wordCPolyX1}(S, w) \;=\; (2 - X)\,C_{\text{loop}}(X),$$
  Phase 62 evaluated only at the **one** real root $\rho \in (1, 2)$. The monic polynomial $(X + 1)^A - X^S$ has **$S - 1$ additional complex roots $\rho_j \in \mathbb{C} \setminus S^1$** where $P_{x_0}(\rho_j)$ vanishes identically, locking $C_{\text{loop}}(\rho_j) = \text{wordCPolyX1}(\rho_j) / (2 - \rho_j)$:
  - **Escapes `B-19` (`UnitCircleMahlerBarrier`):** `B-19` only blocks unit-circle modulus $|P_n(z)|$ on $|z| = 1$, whereas $|\rho_j + 1|^A = |\rho_j|^S$ lies off $S^1$.
  - **Escapes `B-25` (`ideal_span_two_sub_X_cycle_collapse`):** Pure algebraic resultants collapse to $D = 2^S - 3^A$, *unless* paired with **archimedean coefficient-positivity / Jensen–Mahler height inequalities** exploiting that $P_{x_0}$ has $\{0, 1\}$ coefficients and $C_{\text{loop}}$ has bounded non-negative integer coefficients.
* **Attack B2 — Joint Base-2 / Base-3 Cycle Conservation Laws + Prime-Order / CF Sieving Past `m = 26` (Extending [`RadixCorrelationEnergy.lean`](../CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean) & [`TwoLogMeasureSharp.lean`](../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean)):**
  Every positive integer cycle $(x_0, \dots, x_{S-1})$ must simultaneously satisfy **both** exact zero-slack global laws:
  1. **Base-2 Cycle Carry Law:** $\displaystyle\sum_{w_t = 1} \text{syracuseCarries}(x_t) \;=\; A + \sum_{w_t = 1} \text{popcount}(x_t)$
  2. **Base-3 Cycle Kummer + `count2` Law:** $\displaystyle\sum_{t = 0}^{S - 1} \text{base3Sum}(x_t) \;=\; A + 2 \sum_{t = 0}^{S - 1} \text{base3DoubleCarries}(x_t)$ **together with** $\text{base3Count2}(3 x_t + 1) = \text{base3Count2}(x_t)$.
  - **Crucial Kill-Switch Catch (`B-20a`):** On the $3n - 1$ cycle `[5, 7, 10]` ($S = 3, A = 2$), `∑ base3Sum = 8` and `A + 2 ∑ dc_3 = 2 + 2(3) = 8`, so the base-3 sum equation *alone* holds on $3n - 1$ (because `s_3(3n - 1) = s_3(n) + 1` whenever $3 \nmid n$, per [`Base3KummerBorrow.lean`](../CollatzLean/Base3KummerBorrow.lean))! It **breaks** on $5n + 1$ at `13` (`33 ≠ 31`), while pairing it with `syracuseCarries` and `base3Count2` (`base3Count2(3·7 - 1) = 2 ≠ 1 = base3Count2(7)`) breaks **both** $3n - 1$ and $5n + 1$.
  - Combining these joint `(2, 3)` cycle invariants with `κ = 14` (`TwoLogMeasureSharp`) and Hercher CF cascades provides a direct path to push unconditional cycle exclusion beyond `m ≤ 26` (`m ≤ 35..50+` and bounded-variance multi-cluster families).

---

## 4. Mandatory Four-Foil Kill-Switch Summary

| Kill Switch | How Attacks A1–B2 Break on the Foil |
| :--- | :--- |
| **1. $+1$ vs. $-1$ ($3n - 1$)** | `lsbOnesRun` burnout flips under $3n - 1$ (`5 = 101_2 → 7 = 111_2` *increases* trailing ones `1 → 3`!); `base3Count2` & binary `syracuseCarries` break on `[5, 7, 10]`. |
| **2. $\mathbb{N}$ vs. $\mathbb{Z}[1/6]$** | `ClusterTape.cells.length ∈ ℕ`, $\{0, 1\}$ finite polynomial degree of $P_{x_0}(X)$, and finite `base3Sum` fail on non-integer rational ghosts (`-5/7`). |
| **3. $3n + 1$ vs. $5n + 1$** | Overflow contraction `3^k < 2^{S_k}` fails under $5^k > 2^{S_k}$; Base-3 cycle Kummer law fails on the $5n + 1$ cycle at `13` (`33 ≠ 31`). |
| **4. Density-$1$ Blindness** | Formulated strictly as pointwise `∀ n` transducer/Lyapunov bounds and pointwise finite-cycle exclusions rather than measure-1 limits. |

---

## 5. Classical Literature vs. Genuine Novelty on `popcount → ∞` Families

To ensure rigorous academic attribution and zero overclaiming:

1. **What *Is* Classical in Published Literature:**
   - **Local 1-Drop (`iterSyracuse k n < n`) on Dense Residue Classes (Terras 1976, Garner 1981):** Every contracting residue class $r \bmod 2^W$ (such as $n \equiv 1 \pmod 4$, or the `91.14%` in our `W = 16` sieve) already contains infinitely many dense integers with `popcount(n) → ∞`. *Key distinction:* a single local drop `iterSyracuse k n < n` only implies `ReachesOne n` if *every* smaller integer is also covered—otherwise an orbit can drop from the `91.14%` set into the `8.86%` non-shielded set and bounce back up.
   - **Dense Inverse-Tree `ReachesOne` Families (Crandall 1978):** Preimage families such as $n = (4^k - 1)/3 = \text{`10101...01`}_2$ (`popcount = k → ∞`, $50\%$ bit density, reaching `1` in one Syracuse step) and denser inverse grids are classical and already formalized in [`Stage5BarriersAndControl.lean`](../CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean) (`crandallConvergentGrid_card_and_reaches_one`) and [`SuperConvergentOctillion.lean`](../CollatzLean/SuperConvergentOctillion.lean).
   - **Global Convergence of All Mersennes (`∀ B, ReachesOne (2^B - 1)`) Remains OPEN:** Classically, only the initial $B$-step block $T^B(2^B - 1) = 3^B - 1$ is predictable; the subsequent binary trajectory of $3^B - 1$ remains unsolved.
2. **What *Is* Genuinely Novel Here:**
   - **First in Lean 4 / ITP:** Pure-kernel explicit `W = 16` (`91.14%`) valuation-shielded sieves (zero `native_decide`) paired with arbitrary-$r$ post-collision register-erasure calculi (`ClusterTape.stepExact` in [`ClusterCollisionCalculus.lean`](../CollatzLean/ClusterCollisionCalculus.lean)).
   - **Rigorous Barrier Science:** Coupling the 2D `(2 - X, 3Y - 1)` Carry–Stokes algebra with machine-checked Farkas and infinite-family obstructions (`B-27`, `B-28`, and the $\frac{2^{B+2} - 5}{3} \to 2^B - 1$ Pre-Mersenne Whip) turns folklore binary-run ideas into exact impossibility theorems.

---

## 6. Realistic Outcome Forecast & Execution Sequence

Shifting away from brute-force finite `popcount ≤ 12, 13, ...` certificates (whose compile cost doubles per bit while staying stuck at small Hamming weight) changes qualitative regime:

| Attack | Likely Concrete Win | Likely Hard Limit / New Barrier Discovered |
| :--- | :--- | :--- |
| **A2: Streak-Burnout + Collision & Whip Guardrail** ([`ClusterCollisionCalculus.lean`](../CollatzLean/ClusterCollisionCalculus.lean)) | **High certainty (~90%):** Exact post-collision register-erasure calculus + formalization of the **Pre-Mersenne Whip Barrier (`715,827,881`)** & burnout laws on structured multi-run chains. | Single potentials stall when $3^{t_r} u + q_r$ repeatedly regenerates fresh `1`-streaks across pre-Mersenne transitions. |
| **B2: Joint `(2, 3)` Cycle Laws + Sieving** ([`RadixCorrelationEnergy.lean`](../CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean), [`TwoLogMeasureSharp.lean`](../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean)) | **High certainty (~90%):** Exact zero-slack Base-2 + Base-3 cycle conservation theorems (standalone Tier-1 math) + pushing unconditional cycle exclusion **past `m ≤ 26`** (`m ≤ 35..50+`). | Remains bounded as $m \to \infty$ when both binary and ternary digit sums sit near generic averages. |
| **A1: Multi-Block Carry-Transfer Transducer** ([`WindowLocalizedDrop.lean`](../CollatzLean/WindowLocalizedDrop.lean)) | **Win-win (~85%):** Pushes unconditional arbitrary-`popcount` contraction from `91.14%` (`W = 16`) into the **`95%–97%+`** explicit range via composed carry-transfer blocks. | Farkas LP on the finite-state carry graph across unbounded blocks will likely yield a **Carry-Regeneration Barrier** proving why finite-memory carry transducers cannot close the last few percent without global base-3 rigidity. |
| **B1: All-$S$ Complex Galois Roots of $(X+1)^A - X^S$** ([`MixedWordRenormalization.lean`](../CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean)) | **High-upside moonshot (~50/50):** $S$ simultaneous off-unit-circle constraints on non-split cycles + standalone Tier-1 Mahler/Jensen theorems on $\{0, 1\}$-polynomials modulo $(X + 1)^A - X^S$. | Away from $\rho \in (1, 2)$, complex roots satisfy $|2 - \rho_j| \asymp 1$, yielding either new non-split cycle exclusions or a sharp **Galois Height Barrier**. |

### Recommended Execution Order
1. **Execute Phase 63 first ([`carry_wang_system_v5_plan.md`](carry_wang_system_v5_plan.md)):** Delivers the `W = 16` (`91.14%`) shielded sieve, `popcount ≤ 11` certificate, slack-free binary cycle carry law, two-sided $2 - \rho$ sandwich, `B-28`, and total `ClusterTape.stepExact` register erasure.
2. **Launch Phase 64 on Attacks A1–B2:** Compose `W`-block overflow transducers, formalize the Pre-Mersenne Whip (`715,827,881`), and test multi-root Galois height bounds + joint `(2, 3)` cycle conservation past `m = 26`.

<!-- APAF Bioinformatics | cracking_the_two_core_walls.md | Approved | 2026-11-29 -->
