# Experimental Results: Five Candidate Collatz Ideas (`test_five_ideas.py`)

All five experiments from `NEW_MATHEMATICAL_IDEAS.md` were executed sequentially via `python3 simulations/barriers/test_five_ideas.py` (`Command exited with code 0`). Below are the verified measurements, exact counterexamples/witnesses, and mathematical verdicts carried forward into `CollatzSynthesis/CollatzSynthesis/Stage6ExperimentalValidation.lean`.

---

## Experiment 1 — Breuil–Kisin $\frac{d}{dX}\big|_{X=1}$ & Roots of Unity ($X = -1, i, \zeta_3$)
- **Verdict:** **Partially Survived (Exact New Conservation Laws; Not an $m$-Free Contradiction)**
- **Verified Identities:**
  1. **$X = -1$ Ternary Law (`syracuseStep_bk_eval_neg_one`):**
     $$1 - (-1)^{v_2(3z+1)}\,P_{S(z)}(-1) = 3\,C_z(-1).$$
     Verified across odd integers up to `134,217,801` (alongside $X = i$ and $X = \zeta_3 = e^{2\pi i/3}$).
  2. **$\frac{d}{dX}\big|_{X=1}$ Bit-Moment Loop Conservation (`periodic_syracuse_bk_bit_moment_conservation`):**
     Around any $o$-step closed Syracuse orbit (`iterSyracuse o x = x`),
     $$C_{\text{loop}}'(1) + \sum_{i=0}^{o-1} v_i\,s_2(x_{i+1}) = P_{\text{loop}}'(1) + 2\,P_{\text{loop}}(1) + o.$$
- **Numerical Diagnostics (`test_five_ideas.py`):**
  - `3n + 1` (trivial `1`): Syracuse len `1`, `sum_v = 2`, `sum_pop = 1`.
  - `3n - 1` (`seed = 5`, `17`): Syracuse len `2` (`sum_v = 3`, `sum_pop = 5`) and len `7` (`sum_v = 11`, `sum_pop = 26`).
  - `5n + 1` (`seed = 13`, `17`): Syracuse len `3`, `sum_v = 7`, `sum_pop = 9` / `10`.
- **Why Not Standalone Closure:** Because $\deg C_z \le \mathrm{bitLen}(z)$, $0 \le C_z'(1) \le \mathrm{bitLen}(z)\,C_z(1)$ scales with $\mathrm{bitLen}(x_i)$, matching the scale of $P_{\text{loop}}'(1)$ without giving a scale-free contradiction against `(30537, 48400)`.

---

## Experiment 2 — Tropical Minimum-Mean-Cycle Scaling $\lambda_L$
- **Verdict:** **Dichotomy Confirmed (Mod-$2^L$ Graphs Saturate at `1.0`; Archimedean Global-Popcount Escapes)**
- **Karp Minimum-Mean-Cycle Results (`L = 3..9`):**
  - For every `L ∈ {3, 4, 5, 6, 7, 8, 9}`, exact Karp evaluation on the mod-$2^L$ odd-residue graph gives **`lambda_pop = 1.0000`** and **`lambda_v2 = 1.0000`**.
  - **Root Cause (`mod_two_pow_ghost_plus_one_loop`, `mod_two_pow_ghost_minus_one_loop`):** Every mod-$2^L$ quotient graph admits two exact $2$-adic ghost self-loops:
    - `n = 2^(L + 2) + 1 ≡ 1 (mod 2^L)` (`popcount(n mod 2^L) = 1`, `v₂(3n + 1) = 2`, `S(n) ≡ 1 (mod 2^L)`).
    - `m = 2^(L + 1) - 1 ≡ 2^L - 1 (mod 2^L)` (`v₂(3m + 1) = 1`, `S(m) ≡ 2^L - 1 (mod 2^L)`).
- **Contrast Above `2^27` (`25,000` odd samples in `[134217729, 134267729)`):**
  Empirical 13-vertex minimum average `popcount` stratified by `start_pop`:
  `p=2 -> 6.7692`, `p=3 -> 6.8462`, `p=4 -> 6.9231`, `p=5 -> 5.7692`, `p=6 -> 5.6923`, `p=7 -> 5.6923`, `p=8 -> 4.8462`, `p=9 -> 4.7692`.
  Tracking *total archimedean `popcount`* (`Phases 31–34`) avoids $2$-adic ghost loops, whereas pure mod-$2^L$ finite-state truncation saturates at `1.0`.

---

## Experiment 3 — Multi-Point Real-Base Breuil–Kisin Control-Lyapunov Search
- **Verdict:** **Falsified (`K = 8` Linear `(g(n), popcount, onesRuns)` & Real-Base `binPoly(θ)` Counterexample)**
- **Explicit `> 2^27` Counterexample (`syracuse_eight_134238503_witness`):**
  - `n₀ = 134,238,503 > 134,217,728` has `iterSyracuse 8 134238503 = 215,024,129 > n₀`, while **`popcount = 8 → 8` (`Δ = 0`)** and **`onesRuns = 6 → 6` (`Δ = 0`)**.
  - Therefore **no** potential of the form $g(n) + \alpha\,s_2(n) + \beta\,\mathrm{onesRuns}(n)$ with strictly increasing $g$ can drop across $8$ Syracuse steps for all odd $n > 134{,}217{,}728$ (`no_eight_step_linear_popcount_runs_lyapunov_above_134m`).
- **Four Sign Quadrants (`K = 8`, `d_log2 > 0`) & Real-Base `P(θ)`:**
  - `(++)`: `seed = 10007` (`d_log2 = +0.6804`, `d_pop = +1`, `d_runs = +1`)
  - `(+-)`: `seed = 10087` (`d_log2 = +3.6799`, `d_pop = +4`, `d_runs = -1`)
  - `(-+)`: `seed = 10111` (`d_log2 = +1.6798`, `d_pop = -1`, `d_runs = +1`)
  - `(--)`: `seed = 10067` (`d_log2 = +0.6800`, `d_pop = -1`, `d_runs = -3`)
  - For `θ ∈ {1.25, 1.5, 1.75}`, both `2^28 - 1` and `134,238,503` simultaneously increase `log2(n)` and `log2(P_n(θ))` (`+0.8844`, `+1.3476`; `+2.3894`, `+1.0357`; `+3.6304`, `+0.8151`).

---

## Experiment 4 — Consecutive Steiner Circuit Bit-Burn
- **Verdict:** **Falsified (Parametric CRT Anti-Burn Witnesses for Arbitrary Rises `a₁, a₂`)**
- **Explicit `> 2^27` 2-Circuit Witness:**
  - `n = 1,792,966,655` (`q = 54,717`) yields consecutive shortcut circuits **`[(15, 1), (18, 1)]`** (`ratio = 2 / 33 = 0.0606`).
- **General Parametric Theorem (`two_circuit_crt_arbitrary_rises_single_fall`):**
  - Verified across all `a₁, a₂ ∈ [2, 12]` and formalized for all `a₁, a₂ ≥ 1` and arbitrary lower bound `M`: choosing $q \equiv -(3^{a_1})^{-1} \pmod{2^{a_2 + 2}}$ gives `n = 2^{a₁} q - 1 > M` with exact rising chain length `a₁`, a **single** falling step (`b₁ = 1`), and an immediate second rising chain of length `≥ a₂`. No fixed 2-circuit bit-burn drop holds globally.

---

## Experiment 5 — Fontaine $A_{\inf}$ Witt-Carry vs. Binary Bits & Cyclotomic Congruences
- **Verdict:** **Exact Isomorphism Proved; Cyclotomic Obstruction Inconclusive**
- **Verified Identity (`witt_natCast_coeff_eq_binary_bit`):**
  - Direct ghost-polynomial Witt addition in $W_2(\mathbb{F}_2)$ matches ordinary binary bits `(m / 2^k) % 2` identically across all `12` Witt coordinates for every `m = 1..64`.
- **Rational Convergent Checks:**
  - `(o, e) = (5, 8)` gives denominator `2^8 - 3^5 = 13` (`C_sample mod 13 = 3`); `(17, 27)` gives denominator `2^27 - 3^17 = 5,077,565` (`C_sample mod 5077565 = 2,069,966`).
  - Because `WittVector 2 (ZMod 2)` coordinates on $\mathbb{N}$ coincide bit-for-bit with ordinary base-$2$ digits, local Witt-component vanishing adds no new algebraic filter on `2^e - 3^o` beyond known integer/2-adic bit arithmetic.
