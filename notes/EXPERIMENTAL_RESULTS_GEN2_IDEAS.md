# Experimental Results: Generation-2 Candidate Ideas 6–9

> **Script:** `simulations/barriers/test_gen2_ideas.py` (executed cleanly, `exit 0`)  
> **Baseline:** Generation-1 findings in `notes/EXPERIMENTAL_RESULTS_FIVE_IDEAS.md` and `Stage6ExperimentalValidation.lean`.

---

## Summary Table

| Experiment | Generation-2 Idea | Empirical Outcome | Formalization Status (`Stage7Gen2Validation.lean`) |
| :--- | :--- | :--- | :--- |
| **Exp 6 (Idea 6)** | Circuit-trough variable-horizon $K(n) = a(n)+b(n)$ Lyapunov search | **Falsified above $2^{27}$:** `n₁ = 134,217,771` $\to$ trough `150,994,993` (`[(2,1)]`, `pop=5→5`, `runs=4→4`); all 4 $(\Delta\text{pop}, \Delta\text{runs})$ quadrants exist; 2-circuit `n₂ = 134,224,735` $\to$ `272,112,007` (`pop=11→11`, `runs=5→5`) | `one_circuit_trough_134217771_witness`, `no_one_circuit_trough_linear_lyapunov_above_134m`, `two_circuit_trough_134224735_witness` |
| **Exp 7 (Idea 7)** | Closed-cycle bit-budget vs. CRT minimal-fall cost | **Survived:** $v_2(3^a+1) \in \{1, 2\}$ forces pure Mersenne ($q=1$) troughs $2^a-1$ never to chain $b_1=1$ into $a_2 \ge 2$; global Phase 33/34 floor gives $e - o \ge 9{,}126$, forcing $\max b_i \ge 2$ on every nontrivial $m \le 9{,}125$ cycle | `three_pow_add_one_not_dvd_eight`, `mersenne_single_fall_not_allOddSteps_two`, `nontrivial_cycle_exists_multi_halving_fall_le_9125` |
| **Exp 8 (Idea 8)** | Higher Hasse-derivative moment tower $\mathcal{D}^{(k)}\big|_{X=1}$ ($k \ge 2$) | **Survived identically:** Exact all-$k$ binomial bit-moment conservation holds for $k = 2, 3, 4, 5$, together with Cauchy–Schwarz spatial dispersion $\mu_1^2 \le \mu_0(\mu_1 + 2\mu_2)$ | `periodic_syracuse_bk_higher_hasse_conservation` |
| **Exp 9 (Idea 9)** | Dual $(X=+1, X=-1)$ popcount–alternation automaton | **Partial Survivor:** Over $\mathbb{Z}$, $P_{S(z)}(-1) \equiv (-1)^{v_2(3z+1)} \pmod{3}$ ($3 \nmid P_{S(z)}(-1)$) and **both** $2$-adic ghost self-loops strictly change $P(-1)$ in 1 step; finite $(r \bmod 2^L, P(-1) \bmod 3)$ quotient still lifts back to $\lambda_L = 1.0$ | `syracuseStep_binPoly_eval_neg_one_not_dvd_three`, `ghost_plus_one_loop_breaks_eval_neg_one`, `ghost_minus_one_loop_breaks_eval_neg_one` |

---

## Detailed Observations

1. **Experiment 6 (Idea 6 — Variable-Horizon Circuit-Trough Lyapunov):**
   - `134,217,771` (`> 2^27`) executes one canonical $(2, 1)$ circuit to `150,994,993 > 134,217,771` with identical `popcount = 5` and `onesRuns = 4`.
   - All four sign quadrants `(++)`, `(+-)`, `(-+)`, `(--)` appear on rising 1-circuit troughs (`134,217,735`, `134,218,075`, `134,217,787`, `134,217,899`), and `134,224,735` rises across two circuits `[(5, 5), (7, 1)]` to `272,112,007` with `popcount = 11 → 11`, `onesRuns = 5 → 5`.
   - **Verdict:** Simply replacing fixed $K=8$ with circuit-trough horizons $K(n) = a(n)+b(n)$ does not yield a linear `(g(n), popcount, onesRuns)` Lyapunov function.

2. **Experiment 7 (Idea 7 — Closed-Cycle Minimal-Fall Obstruction):**
   - Because $3^a \equiv 3 \pmod 8$ for odd $a$ and $3^a \equiv 1 \pmod 8$ for even $a$, $v_2(3^a + 1) \in \{1, 2\}$ always, so $2^a - 1$ never transitions across $b_1 = 1$ into $a_2 \ge 2$ without paying an external odd CRT cofactor $q > 1$.
   - Across any closed $m$-circuit cycle, $e - o = \sum_{i=1}^m b_i \ge 9{,}126$ unconditionally (from `nontrivial_cycle_min_period_40328`), so every cycle with $m \le 9{,}125$ circuits must contain at least one multi-halving fall $b_i \ge 2$.

3. **Experiment 8 (Idea 8 — Higher Hasse-Derivative Moment Tower):**
   - Because $\mathcal{D}^{(k)}(X + 1) = 0$, $\mathcal{D}^{(k)}(1) = 0$, and $\mathcal{D}^{(k)}(2 - X) = 0$ for every $k \ge 2$, the closed-orbit Hasse conservation law at order $k \ge 2$ simplifies (after telescoping $\mathcal{D}^{(k)}P_i - \mathcal{D}^{(k)}P_{i+1}$) to:
     $$\mathcal{D}^{(k)}C_{\text{loop}}(1) - \mathcal{D}^{(k-1)}C_{\text{loop}}(1) + \sum_{i=0}^{o-1}\sum_{j=1}^{k} \binom{v_i}{j}\,\mathcal{D}^{(k-j)}P_{x_{i+1}}(1) = \mathcal{D}^{(k)}P_{\text{loop}}(1) + \mathcal{D}^{(k-1)}P_{\text{loop}}(1).$$

4. **Experiment 9 (Idea 9 — Dual $(+1, -1)$ Automaton):**
   - Tracking integer-valued $P(-1)$ destroys both `mod 2^L` ghost self-loops ($n_+ = 2^{L+2} + 1 \mapsto S(n_+)$ changes $P(-1)$ from $(-1)^L + 1$ to $1$; $n_- = 2^{L+1} - 1 \mapsto S(n_-)$ shifts $P(-1)$ by $-2(-1)^L$) and forbids $3 \mid P_{S(z)}(-1)$, though projecting $P(-1) \bmod 3$ alone still admits 1-bit periodic lifts ($\lambda_L = 1.0$).

<!-- APAF Bioinformatics | EXPERIMENTAL_RESULTS_GEN2_IDEAS.md | Approved -->
