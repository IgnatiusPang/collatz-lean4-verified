# Wall 2 Guide: Sharpening Bridge 2 — All-Roots Galois Resultant + `{0, 1}` Positivity vs. Baker/Rhin

> **Status:** Open analytic / Diophantine number theory wall (sharpening generic linear forms in $\log 2, \log 3$).  
> **Primary bridge:** **Bridge 2** (Object #2 `MixedWordRenormalization` + Object #3 `GaloisCycleHeightBounds` + Object #5 `EffectiveMultiTermSUnit`).

---

## 1. Target Statement

Generic linear forms in logarithms (`Baker`, `Rhin` $\kappa = 14$) lower-bound $D = |2^S - 3^A|$ using *only* $(S, A)$, ignoring both the Collatz parity word $w$ and the nonnegativity/smallness of integer carries. Sharpening this bound on Collatz cycle words would push unconditional cycle exclusion far past the current $m \le 26$ circuits (`SieveFloor (2^27)`) and $m \le 29$ (`SieveFloor (2^28)`).

---

## 2. Verified Starting Points in This Repository

- **Complex All-Roots Galois Cycle Equation** (`CollatzSynthesis/CollatzSynthesis/MixedWordRenormalization.lean`):
  - `complex_galois_cycle_root_eval`: for every $S$-periodic trajectory $(w, x)$ ($A = \text{onesTotal } S\, w$) and **every** root $\zeta \in \mathbb{C}$ of $(z + 1)^A = z^S$:
    $$(2 - \zeta)\,\big(\text{mixedBkCarryPoly } S\, w\, x\big)(\zeta) = \text{wordCPolyX1 } S\, w\; (\zeta).$$
- **Off-Circle Classification & Height Bound** (`CollatzAnalytic/CollatzAnalytic/GaloisCycleHeightBounds.lean`):
  - `phi3_dvd_iff`: $\Phi_3 \mid (X + 1)^A - X^S \iff \text{Even } A \land 2A \equiv S \pmod 3$.
  - `galois_cycle_roots_off_unit_circle`: outside that congruence, every root satisfies $\|\zeta\| \ne 1$.
  - `nonneg_coeff_eval₂_norm_le` & `closed_cycle_galois_height_bound`: uses nonnegativity of `mixedBkCarryPoly` (`eval 1` = cumulative weighted carries).
- **Bridge 2 Operator & `-5/7` Ghost Foil** (`CollatzSynthesis/CollatzSynthesis/CarryWangSystemV6.lean`):
  - `cycle_galois_sunit_operator` (couples all-roots Galois equation, height bound, $\Phi_3$ off-circle classification, bi-radix coprimality, and Rhin $\kappa = 14$ `ScalePeel` lower bound).
  - `bridge2_ghost_five_sevenths_foil` (tracks `ghostWord57` at $S = 4, A = 2, D = 7, C = 5$).

---

## 3. Universal 4-Step Research Loop

Before writing Lean proofs:
1. **Exact Python / SymPy + high-precision `mpmath` root lab first.**
2. **4-Foil + Barrier Gate:** Check `BARRIER_LEDGER.md` (especially `B-10`, `B-18`, `B-19`, `B-24`) and test explicitly on `ghostWord57` ($-5/7$), `3n - 1` (`[5, 7, 10]`), `5n + 1` (`13`), and density-1 limits.
3. **$\mathbb{N}$-Realizability Triage:** Verify whether any apparent small-resultant word corresponds to an actual cycle in $\mathbb{N}$ or a $\mathbb{Z}[1/6]$ / $p \ge 5$-pole ghost.
4. **Two-Sided Lean Closure:** Either prove a sharpened resultant/height squeeze theorem (with `> 2^27` / trivial-cycle non-vacuity witnesses) or formalize a sharp Barrier Theorem (`B-30+`).

---

## 4. Step-by-Step Proof & Exploration Playbook

### Step A — Lift Single-Root Bounds to the Full Galois Resultant
Let $F_{S,A}(X) := (X + 1)^A - X^S$, $C(X) := \text{mixedBkCarryPoly } S\, w\, x$, and $W_d(X) := \text{wordCPolyX1 } S\, w$.
From the cycle identity modulo $F_{S,A}(X)$:
$$\operatorname{Res}(F_{S,A},\, 2 - X)\cdot \operatorname{Res}(F_{S,A},\, C) = \operatorname{Res}(F_{S,A},\, W_d) \quad \text{in } \mathbb{Z}.$$
Because $\operatorname{Res}(F_{S,A},\, 2 - X) = \pm(3^A - 2^S) = \mp D$:
1. $D \mid \operatorname{Res}(F_{S,A}, W_d)$ holds identically as an integer divisibility (even tighter: check common factors with $2 - X$ when $S$ is small or $\Phi_3 \mid F_{S,A}$).
2. Whenever $\operatorname{Res}(F_{S,A}, C) \ne 0$, $|\operatorname{Res}(F_{S,A}, C)| \ge 1$ because $C \in \mathbb{Z}[X]$ has integer coefficients — so $D \le |\operatorname{Res}(F_{S,A}, W_d)|$.

### Step B — Root-Spectrum Decomposition (`sympy` / `mpmath` Experiment)
For convergent pairs $(S, A)$ of $\log_2 3$ and quasi-balanced $m$-circuit words:
1. Compute all $S$ roots $\{\zeta_1, \dots, \zeta_S\}$ of $(z + 1)^A = z^S$ and factor $F_{S,A}$ into irreducible $\mathbb{Q}[X]$ factors.
2. Separate the product $\prod_{j=1}^S |W_d(\zeta_j) / (2 - \zeta_j)|$ into three zones:
   - the real Perron root $\rho \in (1, 2)$,
   - exterior non-real roots ($|\zeta_j| > 1$),
   - interior unit-disk roots ($|\zeta_j| < 1$).
3. Measure:
   - How much cancellation $W_d(\zeta_j)$ gets inside $|\zeta_j| < 1$ compared to the naive `{0, 1}` coefficient triangle bound.
   - How small $|2 - \zeta_j|$ can get near $z = 2$ (is $\rho$ the unique close approach, or do conjugate roots cluster near $2$?).
   - Whether $\gcd(F_{S,A}, C) = 1$ holds unconditionally for non-trivial Collatz words (rule out $\operatorname{Res}(F_{S,A}, C) = 0$!).

### Step C — Couple to `ScalePeel` and $\{0, 1\}$-Coefficient Positivity
1. Notice $C(X)$ has **nonnegative** coefficients (`mixedBkCarryPoly_nonnegCoeff`), whereas an arbitrary polynomial in $\mathbb{Z}[X]$ does not. Test in SymPy/LP whether nonnegativity of $C$ forbids $\operatorname{Res}(F_{S,A}, C) = 0$ on factors where roots have positive real parts.
2. Combine any upper bound on $|\operatorname{Res}(F_{S,A}, W_d)|$ with `ScalePeel.peel23` residuals $R$ (`wordC + c D = 2^g 3^a R`) to check if the combined Mahler-measure + $S$-unit squeeze beats `Rhin` ($\kappa = 14$) on convergent blocks.

### Step D — 4-Foil Gate
- **`ghostWord57` ($S = 4, A = 2, D = 7$):** Observe $\Phi_3 \mid F_{4,2}$; verify $\operatorname{Res}(F_{4,2}, W_d)$ is divisible by $7$ cleanly or see why $-5/7$ escapes in $\mathbb{Z}[1/6]$ (`bridge2_ghost_five_sevenths_foil`) while failing nonnegative carry realization in $\mathbb{N}$.
- **`3n - 1` (`[5, 7, 10]`):** Verify $(X + 1)P_n - 1 - X P_{n'}$ fails `mixedBkCarryPoly` quotient / sign laws.
- **`5n + 1`:** Verify $(z + 4)^A = z^S$ shifts the Perron root above $2$, breaking $|2 - \zeta|$ signs and Mahler ratio bounds.

---

## 5. Reachable Intermediate Milestones

- **Milestone W2.1 (SymPy / `mpmath` Resultant Lab):** Compute $\operatorname{Res}(F_{S,A}, W_d)$, root zone contributions, and `gcd(F_{S,A}, C)` across convergent words up to $S \approx 60$ + `ghostWord57`.
- **Milestone W2.2 (Galois Resultant Divisibility Theorem in Lean):** Formalize $D \mid \operatorname{Res}((X+1)^A - X^S, \text{wordCPolyX1 } S\, w)$ and non-vanishing / $\Phi_3$-factor conditions for $\operatorname{Res}(F_{S,A}, C) \ne 0$.
- **Milestone W2.3 (Either Improved Squeeze or Barrier `B-30`):** Either prove an improved multi-root bound shrinking the admissible `m`-circuit window, or prove a crisp barrier if Mahler measure over all roots yields no sharper $D$ lower bound than the single Perron root.

<!-- APAF Bioinformatics | wall2_galois_resultant_sunit_20261129_110913.md | Approved | 2026-11-29 -->
