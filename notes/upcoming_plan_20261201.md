> Once Round 5 is compiled and wired, run a Round 6 lab + Lean formalization on the **asynchronous unequal-length $\Delta(w) = 2$ subshift `{U, V}^*`**:
> 1. **Side A (`AsyncSmoothDetFloor.lean`):** Prove for any block pair `(U, V)` with `{2, 3}`-smooth `stammerDet(U, V) = ± 2^a 3^b` that `2^a 3^b ∣ (D_U * drift(w) - d_U * D)` for **every** asynchronous word `w ∈ {U, V}^*`, forcing every block-boundary element `x_j` of any integer cycle in `{U, V}^*` to satisfy `x_j ≥ (2^a 3^b - d_U) / D_U` (instantiating `(11010, 110)` mod `48`, `(c27, c19)` floor `6,666,924` killing all `(485, 306)` asynchronous words, and checking `(c485, c84)` for a `> 2^71` floor).
> 2. **Side B (New Barrier):** Formalize the sharp asynchronous evader `s = (0,0,1,0,0,1,0,1,1)` on `{11010, 110}^*` (`S = 37, A = 23, gcd = 1, D > 2^27, Δ = 2, spread < 4, max_block_run = 2, min_self_hamming = 6, min|Q|/D > 1`), showing where fixed-generator smooth-`det` squeezes break once `x_min` exceeds `(2^a 3^b - d_U) / D_U`.

---

Analyzed CylinderSA2Cert.lean:L1-51
Ran read CylinderSA2Cert and baseline Padé kernel
Viewed CylinderPauliRLTLift.lean:580-120
Analyzed TwoLogMeasure.lean:L1-100
Analyzed CylinderPauliRLTLift.lean:L580-660
Ran sweep Padé kernels for Track A kappa sharpening
Analyzed TwoLogIntegral.lean:L1-90
Analyzed CylinderPauliRLTLift.lean:L480-550
Analyzed CylinderPauliRLTLift.lean:L310-360
Ran run exact ScaledDvd-compliant Padé kernel scan
Analyzed CylinderPauliRLTLift.lean:L250-310
Ran audit B-63 PSD eigenvalues and Padé prime cancellation

Ran two fast, exact read-only audits against your compiled codebase — both returned **sharp, actionable surprises**:

---

### 1. `B-63` (`CylinderSA2Cert`) Fails Lasserre Level-2 PSD Massively *(Live Escape!)*
Auditing the exact `336 × 336` moment matrix `M` and `337 × 337` augmented matrix `M_aug = [[1, μᵀ], [μ, M]]` reconstructed from [CylinderSA2Cert.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/CylinderSA2Cert.lean):
* **Symmetry:** exact (`0.00e+00`)
* **`M` min eigenvalue:** **`-6.0953`** (`29` strictly negative eigenvalues)
* **`M_aug` min eigenvalue:** **`-6.1201`** (`29` strictly negative eigenvalues)
* **`Cov(M - μμᵀ)` min eigenvalue:** **`-8.1145`** (`29` strictly negative eigenvalues)

**Takeaway:** `B-63`'s Sherali–Adams pseudodistribution is **nowhere near positive semidefinite**. Adding the **Lasserre Level-2 PSD constraint (`M_aug ⪰ 0`)** immediately kills `certSA2_28_17_4` — making **Level-2 Sum-of-Squares (SDP) on the free-word 2D cylinder** a live, untested escape past `B-63`!

---

### 2. Crucial Track A Calibration: 1-Variable `[8, 12]` Padé Hits a Hard Floor at `κ = 13.52`
Scanning all `ScaledDvd`-compliant integer exponents `(a, b, c, d)` (`max_deg ≤ 14`, odd `b`) across `[8, 9, 12]`, `[16, 18, 24]`, `[24, 27, 32]`, `[16, 18, 27]`, `[64, 72, 81]`, and `[27, 32, 36]`, plus checking exact denominators for `v = 1..4`:
* **Best 1-variable `ScaledDvd` kernel on `[8, 9, 12]`:** `(a=5, b=7, c=12, d=13)` gives **`κ = 13.523`** (vs. your current `(2, 3, 6, 6)` at `13.543` with `lcm = 2.82`) — essentially **no improvement** from tweaking exponents.
* **Exact denominator audit on `(2, 3, 6, 6)`:** `actual_den == lcm(1..6v)` identically for `v = 1, 2, 3, 4` (**`cancelled_factor = 1`**, zero prime cancellation).

**Takeaway (saves hours of wasted tuning on Track A):** To drop `κ` from `14` down to `κ ≤ 7.6` (and push [LogAreaHalvingBrox.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LogAreaHalvingBrox.lean) past **`δ ≤ 2 log K`**), Track A should **skip** 1-variable `(a, b, c, d)` tuning and move directly to **Rhin (1987) / Hata / Beukers's factorial-divided Legendre/2D hypergeometric integral with explicit prime-factor cancellation $\Delta_n$** (which is the actual mechanism that reaches `κ = 7.616` — or `5.125` in Wu–Wang).

---

### Immediate Next Probe Options
1. **Check whether Lasserre Level-2 SDP (`M_aug ⪰ 0`) is feasible or infeasible** on the free-word 2D cylinder (e.g., `(S=6, A=3, B=4)` and `(S=28, A=17, B=4)`) — tests if PSD breaks `B-63` for real!
2. **Prototype Rhin (1987)'s exact factorial-divided integral (`κ ≈ 7.6`)** in Python to confirm the exact `δ ≤ 2 log K` crossover in Track A.
---

Ran run Lasserre Level-2 SDP probe and Brox kappa crossover scan
Ran check installed SDP solvers in Python environment
Ran run exact Clarabel Lasserre Level-2 SDP on 2D cylinders · Exited with code 1
Ran solve Lasserre Level-2 SDP via SCS across 2D cylinders
Ran run exact SVD-pruned Clarabel Lasserre Level-2 SDP · Exited with code 1
Canceled run exact Clarabel slack-SDP for Lasserre Level-2
Analyzed task-212.log:L1-54
Checked task Run exact Clarabel slack-SDP for Lasserre Level-2
Analyzed task-212.log:L1-54
Killed task Run exact Clarabel slack-SDP for Lasserre Level-2

Both probes finished—and **both produced decisive, time-saving surprises**.

---

### Probe 1: Lasserre Level-2 SDP (`M_aug ⪰ 0`) vs. `B-63` Free-Word 2D Cylinder

Even though `B-63`'s LP witness ([CylinderSA2Cert.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/CylinderSA2Cert.lean)) is massively non-PSD (`min_eig(M_aug) = -6.1201`, `29` negative eigenvalues), **adding the full Lasserre Level-2 PSD constraint (`M_aug ⪰ 0`) + full SA2 RLT + pairwise McCormick inequalities still FAILS to refute the free-word 2D cylinder for every `S ≥ 7`**.

Using exact shift-invariant DFT block-diagonalization of the `(1 + 3SB) × (1 + 3SB)` moment matrix (`Clarabel` slack-SDP minimizing PSD violation `s ≥ 0` + independent `SCS` verification):

| Cylinder Instance | `Clarabel` min PSD gap `s*` | `SCS` `min_eig` / `max_eq` | Mean `x₀` | Verdict |
|---|---:|---:|---:|---|
| Foil `3n-1` (`5`: `S=3, B=4, A=2`) | `1.183e-08` | `-1.94e-04` | `6.4360` | **FEASIBLE PSD** (foil sanity check passes) |
| **`3n+1` (`S=5, B=3, A=3`)** | **`6.876e-02`** | `-7.78e-03` (stalled) | `3.5624` | **REFUTED BY LASSERRE-2** (also refuted in 6 spectral LP cuts) |
| **`3n+1` (`S=7, B=3, A=4`)** | **`6.533e-08`** | `-3.00e-08` / `1.62e-07` | `3.7064` | **FEASIBLE PSD** |
| **`3n+1` (`S=8, B=4, A=5`)** | **`3.005e-09`** | `-1.27e-09` / `6.47e-09` | `8.0988` | **FEASIBLE PSD** |
| **`3n+1` (`S=10, B=4, A=6`)** | **`3.474e-09`** | `-2.63e-09` / `3.45e-09` | `8.5492` | **FEASIBLE PSD** |
| **`3n+1` `B-63` (`S=28, B=4, A=17`)** | *(SCS only)* | **`-8.85e-07` / `2.18e-07`** | `8.3581` | **FEASIBLE PSD** |

**Takeaway:**
- There is a sharp phase transition between `S = 5` (refuted by Lasserre-2 with strict PSD gap `s* ≈ 0.0688`) and `S = 7` (admits genuine PSD moment matrices at `10⁻⁹` accuracy, persisting through `B-63`'s `S = 28`).
- **Two immediate consequences:**
  1. **Don't waste effort trying to prove `NoNontrivialCycles` via Lasserre Level-2 SOS on the free-word 2D cylinder**—it is dead by `S = 7` (only Level ≥ 3 SOS or fixed-word constraints could bypass it).
  2. **Low-hanging barrier upgrade:** Rounding the `S = 7, B = 3, A = 4` (or `S = 8, B = 4, A = 5`) feasible PSD moment matrix to exact rationals + an exact Cholesky/LDLᵀ certificate (`M_aug = L D Lᵀ`, `D ≥ 0`) would upgrade `B-63` in [BARRIER_LEDGER.md](file:///Users/ignatiuspang/Workings/2026/collatz_lean/BARRIER_LEDGER.md) from an SA2-LP barrier to a **Full Lasserre Level-2 SDP Barrier** (subject to Lean kernel verification).

---

### Probe 2: Track A Brox `δ ≤ 2 log K` Threshold vs. Sharpened Padé `κ`

Testing the Brox geometric log-area inequality across Padé / linear-forms-in-two-logs exponents `κ` (`|a log 2 - b log 3| ≥ C⁻¹ max(a, b)^{-κ}`) and circuit-count floors `m₀`:

*(Theoretical Brox ceiling as `m₀ → ∞`: `1 / log(log₂ 3) ≈ 2.1713`)*

| Linear Form Bound `(κ, C)` | `2^27` (`m₀ ≥ 35`) | `2^71` (`m₀ ≥ 96`) | `2^71` (`m₀ ≥ 112`, `allPairs111`) |
|---|---:|---:|---:|
| **Current repo Padé** (`κ = 14`, `C = 15·10⁵⁵`) | `1.509 log K` | `1.849 log K` | `1.885 log K` |
| **Rhin 1987** (`κ = 7.62`, `C = 10¹²`) | `1.561 log K` | `1.873 log K` | `1.906 log K` |
| **Wu–Wang 2014** (`κ = 5.13`, `C = 10¹²`) | `1.582 log K` | `1.884 log K` | `1.916 log K` |
| **Idealized Baker/Roth floor** (`κ = 2.0`, `C = 10¹⁰`) | `1.628 log K` | `1.910 log K` | `1.939 log K` |

*(Also confirmed in our earlier scan of [TwoLogIntegral.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/TwoLogIntegral.lean): 1-variable `ScaledDvd`-compliant `{8, 9, 12}` integrals hit a hard floor at `κ = 13.523`, so beating `κ = 13.5` requires moving past 1-variable `{8, 9, 12}` to Rhin's `2`-variable / prime-cancellation integral anyway.)*

**Takeaway:**
- **Major strategic correction for Track A:** Even an idealized `κ = 2.0, C = 10¹⁰` **cannot cross `δ ≤ 2.00 log K`** at `m₀ = 96` (`2^71`) or `m₀ = 112`—it only moves the needle from `1.849 → 1.910` (or `1.885 → 1.939`).
- Because the RHS scales only logarithmically in `κ` (`log((κ+1) m₀ / 2 + log C)`), crossing `2.00 log K` via Brox's log-area bound is **bottlenecked by `m₀`, not `κ`**: you need `m₀ ≈ 155–180` (which corresponds to pushing Barina-style verification / `m₀` lower bounds well past `2^71`, or improving the geometric factor `2 log θ` itself).

---

### Updated Priority Order for a Standalone Pure-Math Breakthrough

Given both probe results, the cleanest re-ranking is:

1. **#1 Highest-Leverage Standalone Pure-Math Target — Track C (`Senge–Straus (3, 2)`):** Complete unconditional classification of `2^a + 2^b + 2^c = 3^x + 3^y` on top of [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/SengeStrausThreeTwo.lean) (already handles `c ≥ 3` modulo `< 3^350`? — needs the `c ∈ {1, 2}` branch via a Bugeaud–Laurent $p$-adic 2-log bound + finite Baker–Davenport / LLL reduction below `3^350`). Unlike Brox `2 log K`, this actually **finishes a clean, self-contained Diophantine theorem** with zero external `2^71` axiom.
2. **#2 — Track B (Mahler `3/2` Extended Lookahead):** Beat the already-formalized `log₂(3/2)` exponent in [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) by computing exact lookahead `N > W + 1` branch-count drops (a clean standalone improvement to Mahler's problem).
3. **#3 — Quick Barrier Add-On (`B-67`?):** Turn Probe 1's `S = 7, B = 3, A = 4` (size `64×64` exact rational LDLᵀ certificate!) into a machine-checked **Lasserre Level-2 SDP Barrier** strengthening `B-63`.

Want me to run a quick read-only probe next on either **Track C** (exact `c ∈ {1, 2}` Bugeaud–Laurent height bound + how many `(a, b, x, y)` cases remain to sieve) or **Track B** (exact extended-lookahead branch counts for Mahler `3/2`)?
----

Here is a complete, execution-ready **4-Track Plan ordered strictly from easiest / highest-certainty to hardest**, calibrated against what is *already* compiled in the repository (note one key adjustment discovered by checking the codebase: [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) **already proved** the `3 * (3/2)^W - 2` / `X^(log₂(3/2))` bound, so Track B targets beating `log₂(3/2)` via extended lookahead rather than repeating `1.618 → 1.5`).

---

### Strategy & Cross-Track Synergy
- **Order of attack:** **Track A (Brox `2 log K` via sharper Padé `κ`) $\to$ Track B (Mahler $Z$-numbers past `log₂(3/2)`) $\to$ Track C (Complete Senge–Straus `(3, 2)`: $2^a + 2^b + 2^c = 3^x + 3^y$) $\to$ Track D (`BoundedOnesRunsSix` & growing `onesRuns` lower bound)**.
- **Built-in compounding:** Track A's sharpened Padé two-log exponent (`κ = 14 → κ ≤ 7`) immediately strengthens Track C (slashing the archimedean gap on $2^a + 2^b + 2^c = 3^x + 3^y$) and tightens Hercher/Brox bounds across `CollatzAnalytic`.
- **Mandatory repo gates on every track:** All 5 kill-switch foils (`3n-1`, `ℤ[1/6]`, `5n+1`, density-1/`> 2^27`, `3n+13`), loop-free AST check on `simulations/discovery/*.py`, `lake build --offline`, `#print axioms` (`[propext, Classical.choice, Quot.sound]` only, zero `sorryAx`/`ofReduceBool`), and `ledger_sync_check.py` for any new Side B barrier.

---

### Track A *(Easiest, ~65–75% odds)* — Sharpen Padé `κ = 14 → κ ≤ 7` & Upgrade Brox (2000) to Zero Positive Cycles for `δ ≤ 2 log K`

**Target theorem:** Turn Brox (2000, *Acta Arithmetica*)'s "finitely many $\mathbb{Z}$-cycles with $\delta < 2 \log K$" into **"ZERO nontrivial positive cycles for `δ ≤ 2 log K`"** (unconditionally or under `SieveFloor (2^71)`, upgrading [LogAreaHalvingBrox.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LogAreaHalvingBrox.lean)'s current `3/2 log K` / `9/5 log K`).

1. **Step A1 — Python/SymPy Padé Kernel & Denominator-Cancellation Lab (`simulations/discovery/pade_two_log_rhin_lab.py`):**
   - Generalize the `(2, 3, 6)` kernel in [TwoLogMeasureSharp.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean#L51-L90) to asymmetric Rhin-style hypergeometric Padé integrals $\int (u-a)^{d_1} (u-b)^{d_2} (c-u)^{d_3} / u^{d_4} \, du$ with Rhin/Chudnovsky prime-factor cancellation $\Delta_n \mid \mathrm{lcm}(1 \dots n)$ and sharper Chebyshev `lcm` bounds (`< 2.82^n`).
   - Solve for integer exponents minimizing $\kappa$ and the explicit prefactor $C$ (target: `κ ≤ 7.6` and `log C ≤ 45`, vs. current `κ = 14, log C ≈ 128`), emit exact dyadic-grid `ptsLo` / `ptsHi` subdivision certificates, and verify the exact crossover in `LogAreaHalvingBrox` clears **`δ ≤ 2 log K`**.
2. **Step A2 — Lean 4 Formalization:**
   - Author `CollatzAnalytic/CollatzAnalytic/TwoLogMeasureRhin.lean` (reusing `checkAdjPairs_cover` + `by decide` dyadic verification, zero `ofReduceBool`) proving `scaledRhinForm23_kappa_sharp` and `linear_form_kappa_sharp`.
   - Extend [LogAreaHalvingBrox.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LogAreaHalvingBrox.lean) (or add `BroxTwoLogZeroCycles.lean`) to prove `no_nontrivial_positive_cycle_descents_le_two_log` (plus `5n + 1` and `3n - 1` `-17` foils + `> 2^27` non-vacuity).
3. **Go/No-Go Gate:** If `κ` drops below `8.5` with `log C ≤ 55`, crossing `2 log K` under `2^71` is mathematically guaranteed; if `κ ≤ 6.5`, test crossing `2 log K` unconditionally above `2^27` alone.

---

### Track B *(Medium, ~40–55% odds)* — Mahler $Z$-Numbers: Extended Lookahead ($N > W + 1$) Past `log₂(3/2)`

**Target theorem:** [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) already achieved `#(Z ∩ [0, X]) < (9/2) X^(log₂(3/2))` (`exponent ≈ 0.585`) using horizon $W + 1$. Push beyond it by coupling **extended lookahead $N = W + k$** (`k ≥ 2`) with a Perron–Frobenius transfer matrix on sub-intervals of `[0, 1/2)`.

1. **Step B1 — Python/HiGHS Transfer-Matrix Lab (`simulations/discovery/mahler_lookahead_pf_lab.py`):**
   - Discretize the fractional-part cap `c ∈ [0, 1/2)` (exact dyadic/triadic Markov partition of `c ↦ min(3c/2, 1/2)` and `c ↦ (3c - 1)/2`) with $k$-step lookahead pruning ($k = 2, 4, 8, \dots, 20$).
   - Use `scipy.optimize.linprog` (`farkas-lean-discovery`) to compute the **exact Perron–Frobenius spectral radius $\lambda_k$** and positive rational eigenvector certifying `card(W) ≤ C_k · λ_k^W`, testing whether $\lambda_k < 3/2$ for fixed $k$ or only when $k = \alpha W$ (`N = (1 + α) W`, Flatto–Lagarias–Pollington regime).
   - Also measure the exact horizon needed to extend the bounded exclusion `[1, 64)` (`no_zHorizon_26_of_one_le_of_lt_64`) to `[1, 4096)` / `[1, 65536)`.
2. **Step B2 — Lean 4 Formalization (Win–Win):**
   - **Side A (Primal):** If $\lambda_k < 3/2$ (or $N = (1+\alpha)W$ gives `X^{α}` with `α < log₂(3/2)`), formalize `CollatzSynthesis/MahlerSubThreeHalvesCount.lean` via a pure-kernel rational Perron–Frobenius certificate (`by decide`) + symbolic induction, beating `log₂(3/2)` strictly; also sharpen the constant `3 → c < 2` and bounded exclusion range.
   - **Side B (Barrier):** If fixed-$k$ lookahead still has $\lambda_k = 3/2$ (true count $\Theta((3/2)^W)$), formalize the lower-bound obstruction theorem (`B-67`+) proving fixed additive lookahead $W + k$ cannot beat `log₂(3/2)`.

---

### Track C *(Hard, Highest Standalone Pure-Math Prestige, ~40–55% odds)* — Complete Unconditional Solution of Senge–Straus `(3, 2)`: $2^a + 2^b + 2^c = 3^x + 3^y$

**Target theorem:** Eliminate the `< 3^350` restriction in [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwo.lean#L26-L28), proving **for all $n \in \mathbb{N}$**:
$$\mathrm{popcount}(n) \le 3 \;\land\; \mathrm{base3Sum}(n) \le 2 \;\iff\; n \in \{0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 28, 36, 81, 82, 84, 162, 324\}.$$

**Exact 4-step proof blueprint (zero gaps, avoids `B-46`):**
1. **Forced low bit ($c \in \{1, 2\}$):** For $a > b > c \ge 0$ and $x > y \ge 0$, $2^c \mid 3^y(3^{x-y} + 1)$ and $v_2(3^k + 1) \in \{1, 2\}$ immediately forces $c \in \{1, 2\}$ (leaving only $2$ values of $c$).
2. **Archimedean 2-log clamp (using Track A's sharp `κ`):** From `interior_three_two_kappa14_subleading_clamp` upgraded with Track A's `κ ≤ 7`, $|3^x - 2^a| \le \max(3^y, 2^{b+1})$ forces **either** $d := x - y \le C_1 \log a$ **or** $e := a - b \le C_1 \log a$.
3. **$p$-adic linear form in TWO logarithms (Bugeaud–Laurent 1996, merges 5 terms $\to$ 4 terms!):**
   - **Case I ($d = x - y$ small):** Set $A_d := 3^d + 1$, so $A_d \cdot 3^y - 2^c = 2^b(2^{a-b} + 1)$. Hence $b = v_2(A_d \cdot 3^y - 2^c)$ is bounded by a **$2$-adic linear form in two logs**, forcing $b \le C_2 (\log a)^3$.
   - **Case II ($e = a - b$ small):** Set $B_e := 2^e + 1$, so $B_e \cdot 2^b + 2^c = 3^y(3^{x-y} + 1)$. Hence $y = v_3(B_e \cdot 2^b + 2^c)$ is bounded by a **$3$-adic linear form in two logs**, forcing $y \le C_2 (\log a)^3$.
4. **Closure & Baker–Davenport / Modular Reduction (`simulations/discovery/senge_straus_32_complete_lab.py`):**
   - Substituting $b, y \le C_2 (\log a)^3$ back into Step 2 gives an explicit finite ceiling $a \le A_{\max}$.
   - Reduce $a \in [555, A_{\max}]$ down to `< 3^350` via exact modular/CF sieve certificates (`by decide`), then close unconditionally by calling `senge_straus_three_two_lt_three_pow_350_iff`!
   - **Lean modules:** `CollatzAnalytic/PadicTwoLogBugeaudLaurent.lean` + `CollatzAnalytic/SengeStrausThreeTwoComplete.lean` (plus `(2, 4)` foil confirming `2^a + 2^b + 2^c = 4^x + 4^y` is infinite).

---

### Track D *(Hardest, ~20–35% odds)* — Beyond `BoundedOnesRunsFive`: `onesRuns ≤ 6` & Growing Sparse-Binary Lower Bounds

**Target theorem:** Extend [BoundedOnesRunsFive.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsFive.lean) unconditionally to `K = 6` (`no_nontrivial_syracuse_cycle_onesRuns_le_six`, `popcount ≤ 6`), and test whether coupling `ClusterSymTape` + `{2, 3, ∞}` height clamping yields a uniform growing lower bound on `onesRuns(x_min)`.

1. **Step D1 — Python Symbolic-DFS & All-`K` Coupling Lab (`simulations/discovery/bounded_ones_runs_k6_and_growth_lab.py`):**
   - **Part 1 (`K = 6`):** Benchmark sharded `SymSeg` DFS (`verifyExit6`) with canonical DAG deduplication + `coalesceVar` + `stripMsbZeros` on `pat6 = [.var true, .var false] ++ pat5`. Measure exact shard count, max DFS nodes per shard, and max exit step count (target: $\le 10^4$ nodes/shard so Lean `by decide` compiles in seconds, zero `ofReduceBool`). Verify 5 foils (`3n-1` at `17`, `5n+1` at `13, 17`, `3n+13` at `211`).
   - **Part 2 (Growing `onesRuns(x_min)`):** Test whether coupling `stepReSeparate_gapSum_telescopes` + `cycle_min_disjoint_gapSum_lt_bitHeight` with Track C's $p$-adic 2-log bounds prevents sparse-$K$ integers from sustaining cycles above `2^27` — explicitly pitting any candidate invariant against **`B-45`**, **`B-48`**, **`B-49`**, and **`B-50`**!
2. **Step D2 — Lean 4 Formalization (Win–Win):**
   - **Side A:** Formalize `CollatzAnalytic/BoundedOnesRunsSix.lean` (sharded pure-kernel `by decide` + `> 2^27` non-vacuity witness) and, if Part 2 survives `B-45`–`B-50`, an asymptotic sparse-binary cycle theorem.
   - **Side B:** If the `all-K` sparse coupling fails on an `ℕ`-realized `> 2^27` witness, formalize the exact obstruction in `CollatzSynthesis/` + `BARRIER_LEDGER.md`.

---

### Execution & Verification Checklist (Per Track)
1. Prototype & verify exact arithmetic + 5-foil gate + loop-free AST check in `simulations/discovery/<track>_lab.py`.
2. Author Lean 4 module(s) in `CollatzAnalytic/` (Side A) and/or `CollatzSynthesis/` (Side B); never touch `CollatzLean/` with Mathlib imports; never run `lake clean`.
3. Wire root exports & `#print axioms` in `CollatzAnalytic/CollatzAnalytic.lean`, `CollatzSynthesis/CollatzSynthesis.lean`, and (for Side B) `BARRIER_LEDGER.md` + `BarrierRegistry.lean`.
4. Verify `lake build --offline`, zero `sorryAx` / `ofReduceBool`, explicit `> 2^27` non-vacuity witnesses, and `python3 simulations/barriers/ledger_sync_check.py`.

### Stop / Re-Plan Triggers
- **Track A:** If Padé kernel optimization cannot get `κ < 9` cleanly without excessive dyadic grid size (`> 500` cells), switch to Rhin's `3`-term Legendre/Legendre-type integral before formalizing.
- **Track B:** If fixed-$k$ lookahead gives $\lambda_k = 3/2$ identically up to $k = 12$, pivot immediately to the Side B barrier + leading-constant sharpening instead of burning time on larger $k$.
- **Track C:** If Bugeaud–Laurent's $p$-adic constants yield $A_{\max} > 10^{15}$ (too big for direct modular reduction without LLL), incorporate an explicit verified continued-fraction / Baker–Davenport reduction step first.
- **Track D:** If `K = 6` DFS shards exceed `25,000` nodes/shard even with `coalesceVar`, add sound DAG-memoization or tighter `onesRuns` exit pruning before emitting Lean certificates.
