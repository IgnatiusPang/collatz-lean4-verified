# Candidate Mathematical Ideas for Attacking the Remaining Collatz Walls

> **Scope & Context:** Across the standalone `CollatzLean` library (138 modules, verified up to $2^{27} = 134{,}217{,}728$ in `CollatzLean/StreamSieve134MB.lean`) and the `perfectoid_bridge/` Mathlib4 subproject (`Stage1BreuilKisin.lean` through `Stage6ExperimentalValidation.lean`), we have isolated both the exact mathematical barriers and the two open walls over $\mathbb{Z}_{>0}$. Sections 1–3 record the Generation-1 hypotheses and their experimental validation (`notes/EXPERIMENTAL_RESULTS_FIVE_IDEAS.md`); Sections 4–6 record the immediate known-mathematics frontier and the four surviving Generation-2 hypotheses designed to be **tested computationally first** before any Lean 4 formalization.

---

## 1. Current Baseline: Barriers & Open Walls

### Two No-Go Filters (`Stage5BarriersAndControl.lean`)
1. **Conway FRACTRAN / Minsky Non-Halting Barrier (`conway_fractran_nontrivial_loop_barrier`, `conway_fractran_divergent_orbit_barrier`):** Generalized residue-class affine maps admit both periodic cycles and unbounded divergence, so no arithmetic-blind functional-graph argument can establish Collatz.
2. **Phase Transitions & Measure-Zero Exception Blindness (`bulk_density_one_blind_to_bounded_exceptions`, `tao_almost_bounded_blind_to_bounded_exceptions`):** Both natural density `1` and logarithmic density `1` (including `TaoAlmostBoundedOrbits`) ignore bounded-set counterexamples such as a finite nontrivial cycle.

### Two Unsolved Walls Over $\mathbb{Z}_{>0}$
1. **`NoNontrivialCycles` for all circuit counts $m \ge 1$:** Existing linear-forms-in-logarithms bounds (`EffectiveBaker23` / `EffectiveLaurent23`) eliminate bounded $m$ (e.g., $m \le 18$ under `LaurentDeterminantCertificate`), because the Diophantine upper bound weakens exponentially in $m$ while convergent lower bounds grow linearly in $m$.
2. **`NoDivergentOrbits` / `BreuilKisinDegreeDropAbove 134217728`:** Proving universal convergence requires controlling worst-case long-horizon binary carry correlations (`bkCarryPoly` / `collatzTiltDefect`) for *every* odd $n > 134{,}217{,}728$, not only natural-density-$1$ or logarithmic-density-$1$ sets.

---

## 2. Five Falsifiable New Mathematical Ideas

### Idea 1: Derivative & Root-of-Unity Specializations of the Breuil–Kisin Loop Identity
- **Target Wall:** `NoNontrivialCycles` (all $m \ge 1$) and carry-position coupling.
- **Mathematical Formulation:**
  By `bkOrbitStepDiffPoly_eq_eisenstein` (`Stage5BarriersAndControl.lean`), every $o$-step Syracuse orbit satisfies the exact polynomial identity in $\mathbb{Z}[X]$:
  $$\sum_{i=0}^{o-1} \Big((X + 1)P_i(X) + 1 - X^{v_i} P_{i+1}(X)\Big) = (2 - X)\,C_{\text{loop}}(X),$$
  where $P_i(X) = \mathrm{binPoly}(x_i)$ and $v_i = v_2(3x_i + 1)$.
  Previously only $X = 2$, $X = 1$, and reduction mod $2$ were evaluated. Two untouched specializations remain:
  1. **First & higher derivatives at $X = 1$:** Applying $\frac{d}{dX}\big|_{X=1}$ cancels boundary $P_i'(1)$ terms on a closed cycle up to $-v_i P_{i+1}(1)$, yielding a closed-orbit bit-moment identity coupling bit positions $\sum P_i(1)$, $\sum v_i s_2(x_{i+1})$, and weighted carry heights $C_{\text{loop}}'(1)$:
     $$\sum_{i=0}^{o-1} s_2(x_i) - \sum_{i=0}^{o-1} v_i\,s_2(x_{i+1}) = -C_{\text{loop}}(1) + C_{\text{loop}}'(1).$$
  2. **Roots of unity ($X = -1, i, \zeta_r$):** Evaluating at $X = \zeta_r$ projects $X^{v_i}$ onto $v_i \bmod r$ while $(2 - \zeta_r) \ne 0$ preserves $C_{\text{loop}}(\zeta_r)$ as an exact algebraic integer quotient.
- **Fast Falsification Test:**
  1. Derive the exact algebraic signs/bounds on $C_{\text{loop}}'(1)$ vs. $C_{\text{loop}}(1)$ across finite trajectories and synthetic $(o, e)$ rational cycles ($3x + 1$ Lorenz points `C(w)/(2^e - 3^o)` and `3n - 1` / `5n + 1` real cycles).
  2. Test whether the bit-moment balance or alternating sum at $X = -1$ creates an $m$-independent contradiction with the Phase 34 convergent slope pinch `(30537, 48400)` (`NineteenThirdPopcountSynthesis.lean`).
- **Lean 4 Formalization Target:** `eval_deriv_one_bkOrbitStepDiffPoly` and `eval_neg_one_bkOrbitStepDiffPoly` extending `Stage5BarriersAndControl.lean`.

---

### Idea 2: Infinite-Lag Tropical Minimum-Mean-Cycle Eigenvalue Scaling ($\lambda_L$)
- **Target Wall:** `NoNontrivialCycles` (all-$m$ cycle-averaged popcount/carry obstruction).
- **Mathematical Formulation:**
  Across Phases 26–34 (`NineteenThirdPopcountSynthesis.lean`), finite-lag backward credit automata on odd states pushed the guaranteed cycle-averaged Hamming weight $s_2(x)$ upward with lag horizon $L$ (reaching $19/3 \approx 6.3333$ at $L = 12$ for odd states $\ge 134{,}217{,}729$).
  Formalize the exact finite-state transition automaton modulo $2^L$ (or bounded low-popcount quotient graph $G_L$) and compute its **tropical minimum-mean-cycle eigenvalue**
  $$\lambda_L = \min_{\gamma \in \text{Cycles}(G_L)} \frac{1}{|\gamma|} \sum_{u \in \gamma} w_L(u),$$
  measuring whether $\lambda_L$ grows without bound as $L \to \infty$ or saturates.
- **Fast Falsification Test:**
  1. Write a Python script executing Karp's $O(V \cdot E)$ minimum-mean-cycle algorithm on $G_L$ for $L = 4, 6, 8, 10, 12, \dots, 18$ (restricted to integers above threshold $M = 2^{27}$).
  2. Plot $\lambda_L$ vs. $L$: determine whether $\lambda_L = \Theta(L)$, $\Theta(\log L)$, or plateaus below an upper barrier; inspect the worst-case cyclic witness in $G_L$.
- **Lean 4 Formalization Target:** Generic reflected Karp minimum-mean-cycle certificate validator generalizing `SyracuseNineteenThirdAutomaton.lean`.

---

### Idea 3: Multi-Point Real-Base Breuil–Kisin Control-Lyapunov Search
- **Target Wall:** `NoDivergentOrbits` (`CarryLyapunovAt 134217728` / `BreuilKisinDegreeDropAbove 134217728`).
- **Mathematical Formulation:**
  Pure polynomial degree `(binPoly n).natDegree + 1 = bitLen n` fails on odd upward glides because $+1$ and $\times 3$ carries can push total bit-length upward while locally draining trailing `1`-runs. Consider a parametrized switched Control-Lyapunov candidate interpolating between `popcount` ($\theta = 1$) and integer magnitude ($\theta = 2$), penalized by `onesRuns(n)` and tail `val2`:
  $$V_{\alpha, \beta, \theta}(n) = \log_2 n + \alpha \log_2 \big(\mathrm{binPoly}(n)(\theta)\big) - \beta\,\mathrm{onesRuns}(n) + c_{\text{res}}(n \bmod 2^r).$$
- **Fast Falsification Test:**
  1. Collect adversarial glide trajectories ($n = 27$, Mersenne chains $2^a - 1$, and record stopping-time champions up to $10^8$).
  2. Solve a small linear program / convex feasibility check over $(\alpha, \beta, c_{\text{res}})$ for fixed $\theta \in (1, 2)$ and window $K \in \{4, 8, 16\}$ to check if any uniform strict descent $V(S^K(n)) < V(n)$ exists or exhibits immediate counterexamples.
- **Lean 4 Formalization Target:** Explicit discrete `CarryLyapunovAt 134217728` certificate instance in `perfectoid_bridge/` if a strictly contracting witness survives.

---

### Idea 4: Base-$2$ / Base-$3$ Bit-Run Burn-Off Across Consecutive Steiner Circuits
- **Target Wall:** `NoDivergentOrbits` (ruling out long rising chains without subsequent deflation) and low-$m$ cycle constraints.
- **Mathematical Formulation:**
  An $a$-step rising chain (`AllOddSteps a n`, `Steiner.lean`) satisfies $n + 1 = 2^a q \mapsto S^a(n) + 1 = 3^a q$ for odd $q$, while `no_infinite_odd_shortcut_rail` (`Stage5BarriersAndControl.lean`) already bounds $a \le \log_2(n+1)$. Because powers of $3$ cannot remain binary-sparse (binary-ternary incompatibility), a large rise $a$ injects high interior `1`-run density into $3^a q - 1$, forcing large subsequent falling halvings $b_1 + b_2$ across consecutive $(a_1, b_1), (a_2, b_2)$ circuits.
- **Fast Falsification Test:**
  1. Sweep adversarial inputs $n = 2^{a_1} q - 1$ for $a_1 \in [4, 40]$ and small/adversarial odd $q$, measuring the worst-case burn-off ratio $\frac{b_1 + b_2}{a_1 + a_2}$ over 2 and 3 consecutive Steiner circuits.
  2. Identify the exact $2$-adic congruence classes of $q$ achieving minimal $(b_1 + b_2)/(a_1 + a_2)$ to test whether a deterministic multi-circuit drop inequality holds above small $(a_1, a_2)$ thresholds.
- **Lean 4 Formalization Target:** Multi-circuit Steiner bit-burn lemmas extending `CollatzLean/SteinerTwoCircuitObstruction.lean` and `perfectoid_bridge/PerfectoidBridge/SparseFamilyEscape.lean`.

---

### Idea 5: Fontaine $A_{\inf}$ Witt-Carry vs. Cyclotomic Residue Obstructions on $x_w$
- **Target Wall:** `NoNontrivialCycles` (ruling out integer realizations of rational Lorenz fixed points $x_w = C(w) / (2^e - 3^o)$).
- **Mathematical Formulation:**
  Every parity word $w$ ($o$ odd, $e$ even, $3^o < 2^e$) defines a unique $6$-adic fixed point $x_w \in \mathbb{Z}_6$ (`SixAdicRingBorelAction.lean`) and, via `twoAdicEquivWitt` (`Stage2WittDeltaCarry.lean`), an element of $W(\mathbb{F}_2)$. For $x_w$ to lie in $\mathbb{Z}_{>0}$, both must hold simultaneously:
  1. **Finite Witt support:** Only finitely many Witt components in $W(\mathbb{F}_2)$ are nonzero.
  2. **Cyclotomic divisibility:** $(2^e - 3^o) \mid C(w)$ modulo every cyclotomic factor $\Phi_d(2)$ dividing $2^e - 3^o$ (or auxiliary small primes $p \mid 2^d - 1$), while each odd transition injects the Stage 3 $A_{\inf}$ carry cocycle `collatzTiltDefect_coeff_one` $= t x^2 + (t + 1) x$ (`Stage3FontaineAinf.lean`).
- **Fast Falsification Test:**
  1. Enumerate rational/2-adic Lorenz points at small convergent denominators $(o, e)$ such as $(5, 8)$ (`2^8 - 3^5 = 13`), $(12, 19)$ (`524288 - 531441` / higher convergents $(17, 27)$, $(41, 65)$, $(306, 485)$).
  2. Inspect the $W(\mathbb{F}_2)$ Witt-coordinate growth and $\bmod\,\Phi_d(2)$ obstructions to check whether `collatzTiltDefect_coeff_one` imposes non-trivial algebraic compatibility conditions beyond ordinary modular arithmetic.
- **Lean 4 Formalization Target:** Witt-coordinate periodicity & cyclotomic obstruction lemmas linking `Stage2WittDeltaCarry.lean` / `Stage3FontaineAinf.lean` to `LorenzCycle.lean`.

---

## 3. Ordered Experiment Checklist (Test One by One)

- [x] **Experiment 1 (Idea 1 — Breuil–Kisin $\frac{d}{dX}\big|_{X=1}$ & $\zeta_r$ Identities):** Derive explicit closed-form bit-moment and alternating sum formulas; test numerically on rational Lorenz cycles and $3n \pm 1$ / $5n + 1$ orbits.
- [x] **Experiment 2 (Idea 2 — Tropical Minimum-Mean-Cycle Scaling $\lambda_L$):** Run Karp's algorithm for $L = 4..18$ to measure exact $\lambda_L$ growth and inspect extremal cycles.
- [x] **Experiment 3 (Idea 3 — Real-Base Breuil–Kisin Control-Lyapunov Search):** Run LP/convex feasibility checks over worst-case glides and Mersenne chains to test $V_{\alpha,\beta,\theta}$ contraction.
- [x] **Experiment 4 (Idea 4 — Consecutive Steiner Circuit Bit-Burn):** Sweep $n = 2^{a_1} q - 1$ for worst-case $(b_1 + b_2)/(a_1 + a_2)$ over $2$–$3$ consecutive circuits.
- [x] **Experiment 5 (Idea 5 — Fontaine $A_{\inf}$ Witt-Carry vs. Cyclotomic Factors):** Compute $W(\mathbb{F}_2)$ Witt trajectories and $\Phi_d(2)$ congruences at small convergent $(o, e)$ denominators.

---

## 4. Immediate High-Leverage Known-Mathematics Frontier (`perfectoid_bridge/` & `CollatzLean/`)

Before chasing open-ended heuristics, three well-defined theorems in the current codebase represent the highest-leverage immediate milestones:

1. **Frontier A — Complete `LaurentSmallDetContradiction` (`LaurentAnalyticBound.lean` $\to$ `LaurentDeterminant.lean`):**
   - *Current state:* `laurentConfluentMatrix_det_triangle_split` bounds $|\det P| \le |\det Q| + L!\,L\,\delta\,B^L$, and `laurent_confluent_small_det_implies_certificate` reduces `EffectiveLaurent23` to producing one non-singular `(L, rows, cols)` with $|\det P| < 1$.
   - *Next step:* Prove (i) the complex Schwarz/Cauchy interpolation upper bound on $|\det Q|$ for `laurentConfluentIdealMatrix` at clustered nodes $Y_j = u_j S + v_j A$, and (ii) the Tijdeman–Laurent zero-multiplicity non-vanishing lemma (`laurentConfluentMatrix.det ≠ 0`) using `laurent_node_injective_of_coprime`.
   - *Payoff:* Unconditionally discharges `EffectiveLaurent23`, closing **all $1 \le m \le 18$-circuit non-trivial cycles** and proving **finiteness of cycles for every fixed $m$** in Lean with zero unproven assumptions.
2. **Frontier B — 3-Adic Fourier-Renewal Coupling (`SyracuseCharacterBridge.lean` $\to$ `LogarithmicDensity.lean`):**
   - *Current state:* Complex character orthogonality on $(\mathbb{Z}/3^k\mathbb{Z})^\times$ and Abel-summation dyadic shell bounds are formalized.
   - *Next step:* Formalize the renewal-process skew convolution step showing that, conditioned on 2-adic valuation tuples $(v_1, \dots, v_k)$, $n \mapsto 3^k n + C(v) \bmod 3^m$ equidistributes with high logarithmic probability, advancing `TaoAlmostBoundedOrbits`.
3. **Frontier C — Global-Popcount Automaton & Sieve Horizon Push (`NineteenThirdPopcountSynthesis.lean` & `StreamSieve134MB.lean`):**
   - Push the verified sieve floor beyond $2^{27}$ or extend the backward lag-credit certificate beyond lag $12$ (`19/3` $\to$ `7+` popcount per odd step) to raise the unconditional cycle floor past $98{,}807$ Syracuse $1$-bits and $m = 18$ circuits.

---

## 5. Four Generation-2 Falsifiable Mathematical Ideas

### Stage 6 Refutation Filters (`Stage6ExperimentalValidation.lean`)
Generation-1 experiments in `notes/EXPERIMENTAL_RESULTS_FIVE_IDEAS.md` (formalized in `Stage6ExperimentalValidation.lean`) ruled out four dead ends that Generation-2 ideas must avoid:
1. Pure $\bmod\,2^L$ finite-state automata plateau at $\lambda_L = 1.0$ (`mod_two_pow_ghost_plus_one_loop`, `mod_two_pow_ghost_minus_one_loop`).
2. Fixed-$8$-step linear combinations of `popcount` and `onesRuns` fail above $2^{27}$ (`syracuse_eight_134238503_witness`, `no_eight_step_linear_popcount_runs_lyapunov_above_134m`).
3. Open trajectories admit unbounded 2-circuit rise chains $[(a_1, 1), (a_2, 1)]$ via CRT (`two_circuit_crt_arbitrary_rises_single_fall`), at exponential input price $n \ge 2^{a_1 + a_2}$.
4. Raw $W_2(\mathbb{F}_2)$ Witt coordinates on $\mathbb{N}$ coincide with ordinary binary bits (`witt_natCast_coeff_eq_binary_bit`).

---

### Idea 6 (Gen-2.1): Variable-Horizon (Circuit-Trough) Control-Lyapunov Potentials
- **Target Wall:** `NoDivergentOrbits` (`CarryLyapunovAt 134217728`).
- **Mathematical Formulation:**
  Fixed-$K$ step potentials fail because witnesses like $n_0 = 134{,}238{,}503$ ride $8$-step $1$-run expansions before collapsing. However, `CarryLyapunovAt` (`Stage5BarriersAndControl.lean`) permits a **state-dependent stopping time $K(n) \ge 1$**. Evaluate the Lyapunov potential strictly at **circuit troughs** $K(n) = a(n) + b(n)$ (one full rise-then-fall Steiner circuit), where trailing $1$-runs have completely burned into $3^{a(n)}$ and `val2` slack $b(n)$ has been harvested:
  $$\Delta_{\text{circuit}} V_{\alpha,\beta}(n) = V_{\alpha,\beta}\!\big(S^{a(n)+b(n)}(n)\big) - V_{\alpha,\beta}(n), \qquad V_{\alpha,\beta}(n) = \log_2 n + \alpha\,s_2(n) - \beta\,\mathrm{onesRuns}(n).$$
- **Fast Falsification Test:**
  1. Collect stopping-time champions and long rising chains ($a \ge 8$) above $2^{27}$.
  2. Solve an LP over $(\alpha, \beta, c_{\text{res}})$ for strict contraction across single-circuit horizons $K(n) = a(n) + b(n)$ (and 2-circuit horizons) to check whether the variable stopping time eliminates the `134,238,503` obstruction.
- **Lean 4 Formalization Target:** Circuit-horizon `CarryLyapunovAt 134217728` certificate theorem in `perfectoid_bridge/`.

---

### Idea 7 (Gen-2.2): Closed-Cycle Bit-Budget vs. CRT Cost Obstruction
- **Target Wall:** `NoNontrivialCycles` (ruling out $m$-circuit loops dominated by minimal falls $b_i = 1$).
- **Mathematical Formulation:**
  By `two_circuit_crt_arbitrary_rises_single_fall` (`Stage6ExperimentalValidation.lean`), chaining minimal-fall circuits $[(a_1, 1), (a_2, 1), \dots, (a_m, 1)]$ on open orbits requires paying an exponential $2$-adic CRT input price $n \ge 2^{\sum a_i} - 1$. On a **closed $m$-circuit cycle**, however, the starting element $x_0 = C(w)/(2^e - 3^o)$ has **fixed** bit-length $\mathrm{bitLen}(x_0)$, while `trough_rising_chain_popcount_ge` (`SparseFamilyEscape.lean`) forces large $1$-bit density at troughs. Test whether CRT bit consumption around a periodic word bounds the count of $b_i = 1$ minimal falls below the Baker/Lorenz height $\log_2(C(w)/(2^e - 3^o))$.
- **Fast Falsification Test:**
  1. Compute exact minimum CRT bit-length required for $m$-circuit minimal-fall parity words $(a_1, 1), \dots, (a_m, 1)$ versus $\log_2\!\big(C(w)/|2^e - 3^o|\big)$ across low-$m$ convergent denominators $(o, e)$.
  2. Identify whether `bitLen(x_0) < CRT_cost(w)` holds uniformly when too many $b_i = 1$ circuits occur consecutively.
- **Lean 4 Formalization Target:** Periodic CRT bit-budget lower bound linking `SparseFamilyEscape.lean` and `LorenzCycle.lean`.

---

### Idea 8 (Gen-2.3): Higher Hasse-Derivative Moment Tower $\mathcal{D}^{(k)}\big|_{X=1}$ of the Breuil–Kisin Loop Identity
- **Target Wall:** `NoNontrivialCycles` (all-$m$ spatial bit/carry concentration bounds).
- **Mathematical Formulation:**
  At $X = 1$, $k = 0$ gives Kummer carry balance and $k = 1$ gives `periodic_syracuse_bk_bit_moment_conservation` (`Stage6ExperimentalValidation.lean`). Applying the $k$-th Hasse derivative $\mathcal{D}^{(k)} P(1) = \sum_{j} \binom{j}{k} b_j$ ($k = 2, 3, \dots$) to `bkOrbitStepDiffPoly_eq_eisenstein` yields exact algebraic identities coupling binomial bit-moments $\mu_k(x_i) = \mathcal{D}^{(k)} P_i(1)$, valuation powers $\binom{v_i}{r}$, and carry moments $\mathcal{D}^{(k)} C_{\text{loop}}(1)$. Combining $k = 0, 1, 2$ via Cauchy–Schwarz ($\mu_1^2 \le \mu_0(\mu_1 + 2\mu_2)$) constrains how sharply $1$-bits and carries can cluster across bit indices on any closed loop.
- **Fast Falsification Test:**
  1. Derive explicit closed-form $\mathcal{D}^{(2)}$ and $\mathcal{D}^{(3)}$ loop conservation identities in Python and verify them symbolically against exact integer polynomials on synthetic $3n \pm 1$ / $5n + 1$ cycles.
  2. Measure whether the resulting Cauchy–Schwarz carry-dispersion inequality yields a tighter lower bound on cycle length $o$ or popcount $\sum s_2(x_i)$ than `k = 0, 1` alone.
- **Lean 4 Formalization Target:** `periodic_syracuse_bk_hasse_moment_conservation` extending `Stage6ExperimentalValidation.lean`.

---

### Idea 9 (Gen-2.4): Dual $(X = +1, X = -1)$ Popcount–Alternation Automaton
- **Target Wall:** `NoNontrivialCycles` (breaking the `start_pop ∈ {8, 9}` ceiling from Experiment 2).
- **Mathematical Formulation:**
  Pair the global Hamming weight $s_2(z) = P_z(1)$ with the **even-odd bit-index imbalance** $\Delta_{\pm}(z) = P_z(-1)$, governed by `syracuseStep_bk_eval_neg_one` (`Stage6ExperimentalValidation.lean`):
  $$1 - (-1)^{v_2(3z+1)} P_{S(z)}(-1) = 3\,C_z(-1).$$
  Unlike raw $\bmod\,2^L$ projections (which collapse onto the $-1$ ghost loop), tracking `(s_2(z), P_z(-1) mod 3^r, z mod 2^L)` links global bit parity, alternating $3$-adic carry defect, and trailing $2$-adic residue in one finite quotient graph.
- **Fast Falsification Test:**
  1. Extend the Experiment 2 Karp minimum-mean-cycle DP to the product quotient `(low L bits, Δ_± mod 3^r)` for $L = 6..12$, $r = 1, 2$ above $2^{27}$ (and on bounded `start_pop` buckets `8, 9, 10`).
  2. Measure whether the certified minimum cycle-averaged popcount strictly beats `19/3 = 6.3333` at comparable state-space size.
- **Lean 4 Formalization Target:** Dual $(+1, -1)$ Karp credit automaton extending `SyracuseNineteenThirdAutomaton.lean`.

---

## 6. Generation-2 Ordered Experiment Checklist

- [x] **Experiment 6 (Idea 6 — Circuit-Trough Variable-Horizon Lyapunov):** Run LP/feasibility checks over $K(n) = a(n) + b(n)$ circuit troughs on adversarial glides above $2^{27}$ (including `134,238,503`).
- [x] **Experiment 7 (Idea 7 — Closed-Cycle Bit-Budget vs. CRT Cost):** Compare CRT minimal-fall bit consumption against $\log_2(C(w)/|2^e - 3^o|)$ across convergent $(o, e)$ pairs.
- [x] **Experiment 8 (Idea 8 — Higher Hasse-Derivative Moment Tower):** Symbolically derive and numerically test $\mathcal{D}^{(2)}, \mathcal{D}^{(3)}$ loop identities and Cauchy–Schwarz dispersion bounds.
- [x] **Experiment 9 (Idea 9 — Dual $(+1, -1)$ Popcount–Alternation Automaton):** Run Karp minimum-mean-cycle DP on `(low L bits, P(-1) mod 3^r)` to test improvement over `19/3`.

<!-- APAF Bioinformatics | NEW_MATHEMATICAL_IDEAS.md | Approved -->
