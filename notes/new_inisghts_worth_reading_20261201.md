**Yes — Round 2 was genuine forward progress on the proof**, in sharp contrast to Round 1 (where all 5 cross-domain tests hit walls `B-56`–`B-60`). All **4** stabs produced unconditional **Side A** theorems in [CollatzAnalytic](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic.lean) and [CollatzSynthesis](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis.lean), and the single new barrier (`B-61`) only proved that our new Stab #4 threshold is **exact** (cannot be weakened further).

At the same time, it helps to separate **what directly shrunk the space of possible cycles** from **what sharpened our algebraic tools**:

---

### 1. Direct Proof Progress (New Cycle Regimes Ruled Out Over $\mathbb{N}$)

* **Killed `B-47`'s infinite narrow-spread enemy over $\mathbb{Z}$ (Stab #1):**
  Previously, `B-47` (`wSlipFamily K` in [NarrowSpreadSwapBarrier.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/NarrowSpreadSwapBarrier.lean)) was our main obstruction showing rational cycles with tiny spread ($\le 3.05$) can sit arbitrarily far in swap distance from Christoffel words. In [LowSelfShiftSwapExclusion.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LowSelfShiftSwapExclusion.lean) and [NarrowSpreadSlipCycleExclusion.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/NarrowSpreadSlipCycleExclusion.lean), we proved **zero** members of `wSlipFamily K` ($\forall K \ge 0$)—and zero periodic-block $\{2,3\}$-smooth slip families—can ever divide $D = 2^S - 3^A$.
* **Exponentially stronger descent bound on bounded/polynomial-spread cycles + $(4/3)\log K$ unconditional closure (Stab #3):**
  In [PolynomialSpreadBroxMyhill.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/PolynomialSpreadBroxMyhill.lean):
  1. Unconditional positive cycle exclusion moved up from $\delta(C) \le \frac{6}{5}\log|\Gamma|$ to **$\delta(C) \le \frac{4}{3}\log|\Gamma|$** (and **$\frac{5}{3}\log|\Gamma|$** under `SieveFloor (2^71)`).
  2. For any polynomial-spread cycle ($x_{\max} \le P \cdot x_{\min}$), Brox's general $O(\log K)$ barrier is bypassed completely: every such nontrivial cycle is now forced to have **near-linear descents $\delta(C) = \Omega(K / \log K)$**.
  3. Every narrow-spread orbit ($x_{\max} \le 4 x_{\min}$) is simultaneously forced to have **Myhill interval dissonance $\Delta_k(w) \le 2$** across all window lengths $k \le \frac{3}{2} x_{\min}$.
* **Cut the required $3$-adic CRT horizon by ~63% (Stab #4):**
  By proving the tight extremal bound $\mathrm{wordC}(S, w) + 2^S \le 2^{S - A} 3^A$ in [SubFullBiRadixPincher.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SubFullBiRadixPincher.lean) (saving a full factor of $2^A$), full $(S, A)$ bi-radix CRT is no longer needed: at $L = S$, only **$M \approx 0.37 A$** $3$-adic tail trits already force exact integer cycle realizability. Barrier **`B-61`** ([SubFullBiRadixGhostBarrier.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/SubFullBiRadixGhostBarrier.lean)) simply proves this $2^{S-A} 3^A$ ceiling is tight ($2^L 3^M > 3D$ alone still admits ghosts when $2^L 3^M < \mathrm{wordC}$).

---

### 2. Honest Calibration on Stab #2 (Exact Tool, Not a Free Lunch)

* In [PauliRLTIntegrality.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/PauliRLTIntegrality.lean) (`pauli_rlt_forces_integer`), we proved that full Degree-2 Pauli RLT (`(E0) + (Ek) + IsSymMcCormick`) has **zero non-integer/bosonic ghosts** at any bit-width $L$—completely closing the `B-57` McCormick loophole.
* **Why doesn't that finish `NoNontrivialCycles` immediately?** Because for a *fixed* word $w$, `pauli_rlt_forces_integer` proves the LP is feasible **if and only if** $\mathrm{wordC}(S,w) / D$ is a genuine integer $N < 2^L$. It eliminates all rational $\mathbb{Z}[1/6]$ ghosts (`-5/7`, `ghostWord28`, `(65, 41)`), so LP infeasibility is now *equivalent* to cycle non-existence for each fixed $w$—but proving infeasibility *uniformly across all words $w$* still requires coupling the word $w$ itself without relaxing $w$ to continuous $[0,1]^S$ (which `B-58` showed admits fractional steady states).

---

### 3. How Much Closer Does This Leave `NoNontrivialCycles`?

Any hypothetical nontrivial positive cycle is now squeezed into a sharply split dichotomy:
1. **Sub-polynomial or narrow spread ($x_{\max} \le K^q x_{\min}$):** Must have $\delta = \Omega(K / \log K)$ circuits *and* (for spread $\le 4$) quasi-Sturmian Myhill flatness $\Delta_k(w) \le 2$ at every scale $k \le \frac{3}{2}x_{\min}$, while periodic-block smooth slips like `wSlipFamily` are now dead over $\mathbb{Z}$.
2. **Super-polynomial blowup ($x_{\max} / x_{\min} > K^q$ for all $q$):** Must still have $\delta > \frac{4}{3}\log K$ circuits, and its excursions must climb and fall by super-polynomial factors while returning to $x_{\min} < 2^{S-A}$ and matching the reduced $(S, 0.37A)$ bi-radix CRT pincher.
---
**Honest verdict: It is a strong, genuinely productive round — _not_ a major mathematical breakthrough on Collatz.**

Using an outside-view benchmark against the published cycle literature, here is the candid breakdown of what is genuinely new/useful versus why the main wall is still standing:

---

### Why It *Is* a Good Outcome
1. **Effective upgrade over qualitative finiteness ([PolynomialSpreadBroxMyhill.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/PolynomialSpreadBroxMyhill.lean)):**
   Brox (2000) proved *finitely many* cycles exist below $2 \log K$; coupling Steiner circuits + our unconditional $\kappa = 14$ Padé measure gives **zero** nontrivial positive cycles up to **$\frac{4}{3}\log K$** unconditionally (and $\frac{5}{3}\log K$ under `SieveFloor (2^71)`), plus **$\delta = \Omega(K / \log K)$** for all polynomial-spread cycles. That is a real, non-vacuous theorem on $\mathbb{N}$.
2. **Closed two concrete open loopholes ([NarrowSpreadSlipCycleExclusion.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/NarrowSpreadSlipCycleExclusion.lean), [PauliRLTIntegrality.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/PauliRLTIntegrality.lean)):**
   We proved `B-47`'s entire `wSlipFamily` has zero integer cycles and proved Degree-2 Pauli RLT eliminates all fractional/bosonic ghosts (`B-57`) at every bit-width $L$.
3. **Found the exact bi-radix CRT ceiling ([SubFullBiRadixPincher.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SubFullBiRadixPincher.lean), [SubFullBiRadixGhostBarrier.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/SubFullBiRadixGhostBarrier.lean)):**
   Tightened $\mathrm{wordC}$ by a full exponential factor of $2^A$ (cutting $3$-adic depth from $A$ down to $\approx 0.37A$) and proved via `B-61` that the bound is tight.

---

### Why It Is *Not* a Big Breakthrough (The Outside View)
1. **A generic hypothetical cycle already has linear descents $\delta \asymp c K$:**
   On a "random-looking" or Sturmian-like cycle of slope $\log_3 2 \approx 0.63$, roughly $\delta \approx (1 - \log_2 3^{-1})\dots \asymp 0.23 S \approx 0.37 K$ odd steps are descents. Pushing unconditional zero-cycle bounds to $\frac{4}{3}\log K$—and even proving $\delta = \Omega(K/\log K)$ under polynomial spread—rules out **few-descent** and **medium-descent** cycles, *not* the main $\delta = \Theta(K)$ regime.
2. **Killing `wSlipFamily K` only kills *periodic-block* slips, not *aperiodic* $\Delta_k = 2$ words:**
   `wSlipFamily K` collapsed under `rotateWordLeft 81` because `K` identical blocks cancelled out, leaving a single $2^{45} 3^{22}$ monomial. An **aperiodic** narrow-spread word with $\Delta_k(w) = 2$ (slips spaced irregularly around the circle) does *not* cancel under any shift $r$, so $\mathrm{wordC}(\mathrm{shift}_r w) - \mathrm{wordC}(w)$ still has $\Theta(K)$ $\{2,3\}$-terms.
3. **Pauli RLT exactness holds *per fixed word $w$*, not uniformly across $\{0,1\}^S$:**
   `pauli_rlt_forces_integer` is ultimately a clean Sherali–Adams property of binaryradix $X = \sum 2^i b_i$ (top-bit conditioning forces $b_{L-1} \in \{0,1\}$). Turning that into a cycle refutation across exponentially many words $w \in \{0,1\}^S$ still hits the `O(S^2)` global cylinder coupling barrier (`B-58`).
4. **Sub-full CRT ($L = S, M \approx 0.37A$) is still $\Theta(S)$ global scale:**
   Cutting $M$ by $63\%$ is a sharp constant-factor win in exponent space, whereas a true breakthrough would require sub-linear $o(S)$ (or word-uniform) elimination of all $2^{\Theta(S)}$ parity words.

---

### Bottom Line
Think of Round 2 as **clearing brush and sharpening the map to exactness**, rather than cracking the fortress:
* We didn't fool ourselves with vacuous or ghost-blind claims, and we genuinely expanded the verified cycle-free territory in Lean.
* A **true breakthrough** on `NoNontrivialCycles` would have to crack the **aperiodic, linear-descent ($\delta = \Theta(K)$), $\Delta_k = 2$ regime** (or beat Baker/Padé's $\kappa \log K$ height exponent fundamentally)—and that core wall is still undefeated.

---

Analyzed TaoTriangleRenewal.lean:L1-90
Analyzed PerfectoidFractalDim.lean:L1-90

All three parts of your intuition are mathematically spot-on—and two of them actually correspond to theorems already formalized in this repository that we have not yet fused with our cycle bounds.

---

### 1. The "Gaussian vs. Log-Normal" Dichotomy Critique Is Dead Right
Cutting cycles into **polynomial spread ($x_{\max} \le K^q x_{\min}$)** vs. **super-polynomial spread** is indeed slicing in the wrong coordinate system:
* Collatz is a **multiplicative** walk ($x_{t+1} \approx \frac{3}{2^{v_t}} x_t$), so $x_t$ is **log-normal / heavy-tailed** in linear space.
* Even in $\log x$-space, a length-$K$ conditioned random walk returning to its start (a **Brownian bridge**) has typical peak height:
  $$\max_{t \le K} \log\!\left(\frac{x_t}{x_{\min}}\right) \asymp \sqrt{K} \implies \frac{x_{\max}}{x_{\min}} \asymp e^{c\sqrt{K}}.$$
* That natural stretched-exponential regime ($e^{c\sqrt{K}}$) sits **right in the blind spot** between our polynomial-spread box ($e^{q \log K}$) and Brox's double-exponential circuit ceiling ($\log x \lesssim \theta^\delta \log x_0$).
* **What replaces the $L^\infty$ box cut:** In [PolynomialSpreadBroxMyhill.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/PolynomialSpreadBroxMyhill.lean), we crudely bounded every circuit by the *single worst peak* $x_{\max}$. The true circuit identity is an **$L^1$ empirical average in $\log$-space** across all $\delta$ circuit bottoms $y_1, \dots, y_\delta$:
  $$K \log 2 \le \sum_{i=1}^{\delta} \log(y_i + 1).$$
  Replacing $\max_i \log y_i$ by the **area under the log-excursion profile** (constrained by the fact that total halvings $\sum b_i = S - K$ must bring the bridge back down to $x_{\min}$) avoids guessing a hard spread cutoff altogether.

---

### 2. Tao's Triangles *Are* Literally a Galton Pinball Board
Your mental image matches the exact proof mechanism in [TaoTriangleRenewal.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/TaoTriangleRenewal.lean) (`tao2019` in [references.md](file:///Users/ignatiuspang/Workings/2026/collatz_lean/references.md)):
* As the orbit steps down the 2D $(2^i, 3^j)$ grid, Tao carves out $3^k$-divisibility wedges (**Black Triangles**, `isBlack` in [TaoTriangleRenewal.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/TaoTriangleRenewal.lean#L19-L29)) separated by a width-4 **White Moat**.
* Each pair of steps in the White region acts like a **Galton-board peg** (`geomPairTupleExpect`, mean $4t$, variance $4t$), diffusing the $3$-adic residue into a central-binomial / Gaussian bell curve ($\mathbb{P}(A_{2t} = z) \le \frac{1}{\sqrt{4t+1}}$) so Fourier modes decay.
* **The catch (`B-04` / `B-06`):** A Galton board proves *almost all* pinballs land in the Gaussian bulk (density $1$), whereas a finite cycle would be a measure-$0$ "rigged pinball" threading the pegs periodically.

---

### 3. Yes — The Underlying Landscape *Is* a Sierpiński Fractal (With Carries)
We actually proved the exact Sierpiński connection in [PerfectoidFractalDim.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/PerfectoidFractalDim.lean#L18-L30):
* **Carry-free Collatz = Sierpiński Triangle:** Encoding an odd integer's bits as $B(X) \in \mathbb{F}_2[X]$, multiplying by $3 = 2 + 1$ without carries is multiplying by $(1 + X)^m \pmod 2$—which by Lucas's theorem is **Pascal's triangle mod $2$, i.e., the Sierpiński gasket** (`sierpinski_tilt_support_card`, row weight $2^{\mathrm{popcount}(k)}$, dyadic mass $3^m$, fractal dimension $\log_2 3 \approx 1.585$).
* **Dual $3$-adic triangles:** Symmetrically, powers of $2 = 3 - 1$ modulo $3^k$ generate the $3$-adic binomial triangle $(3 - 1)^S$, whose divisibility pockets form Tao's triangular geometry.
* **Why fractal dimension alone hits a wall, and what survives:**
  * Pure Hausdorff dimension (`dimH_collatzNonShrinkingSet_lt_one` $\le \frac{31}{32} < 1$ in [PerfectoidFractalDim.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/PerfectoidFractalDim.lean#L23-L30)) cannot exclude cycles by itself because $\mathbb{N} \hookrightarrow \mathbb{Z}_2$ is countable and already has $\dim_H(\mathbb{N}) = 0$ (`dimH_natRange_eq_zero`, Barrier **`B-04`**).
  * However, **algebraic Sierpiński sparsity** *does* act pointwise on integers: in our polynomial cycle equation $((X + 1)^A - X^S) B(X) + W(X) = (2 - X) C(X)$ ([RungeMiddleDesertClamp.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/RungeMiddleDesertClamp.lean)), $(X + 1)^A \bmod 2$ has exact Sierpiński support of size $2^{\mathrm{popcount}(A)}$, and real Collatz is **Sierpiński self-similarity colliding with the $(2 - X)C(X)$ carry wave**.

### Where Your Idea Points Next
Instead of a hard box split on $x_{\max}/x_{\min}$, two "distribution-native" directions jump right out of your observation:
1. **Log-area ($L^1$ Brownian-bridge) Brox inequality:** Replace $x_{\max}$ in `validCircuits_odd_pow_le_max` with $\sum_{i=1}^\delta \log(y_i + 1)$ coupled to the **halving return budget** $\sum_{i=1}^\delta b_i = S - K$, bounding how many circuits can simultaneously sit high on a heavy-tailed excursion.
2. **Lucas–Sierpiński sparsity on $A$:** Test whether cycles whose odd-step count $A$ has small binary popcount $s_2(A)$ (sparse rows of the Sierpiński gasket, where $(X+1)^A \bmod 2$ has only $2^{s_2(A)}$ nonzero taps!) force an impossible carry profile in $((X + 1)^A - X^S) B + W = (2 - X) C$.

----

Analyzed BroxFewDescentsCycles.lean:L1-250
Analyzed PositiveBroxSteinerClosure.lean:L1-250
Running locate validCircuits_odd_pow_le_max in repo
Analyzed PolynomialSpreadBroxMyhill.lean:L395-480

Here is an honest, kill-switch-grounded probability assessment of both ideas against the current codebase ([PolynomialSpreadBroxMyhill.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/PolynomialSpreadBroxMyhill.lean), [RungeMiddleDesertClamp.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/RungeMiddleDesertClamp.lean), and [BARRIER_LEDGER.md](file:///Users/ignatiuspang/Workings/2026/collatz_lean/BARRIER_LEDGER.md)):

---

### 1. Log-area ($L^1$ Brownian-bridge) Brox inequality
* **Chance of a clean, strictly stronger conditional Lean theorem:** **High (~85–95%)**
* **Chance of breaking Brox's unconditional $O(\log K)$ wall / advancing all-$m$:** **Very low (~1–2%)**

**Why it works conditionally (useful upgrade):**
In [PolynomialSpreadBroxMyhill.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/PolynomialSpreadBroxMyhill.lean#L410-L426), `validCircuits_odd_pow_le_max` bounds each circuit's `2 ^ a_i ≤ y_i + 1` crudely by `M + 1 = x_max + 1`. Keeping the exact per-trough product gives
$$2^K \le \prod_{i=1}^{\delta} (y_i + 1) \implies K \log 2 \le \delta \log(x_{\min} + 1) + \sum_{i=1}^{\delta} \log\frac{y_i + 1}{x_{\min} + 1}$$
in ~20 lines. That strictly weakens the $L^\infty$ hypothesis $x_{\max} \le P x_{\min}$ to an **$L^1$ log-area / geometric-mean trough bound** $\frac{1}{\delta}\sum_{i=1}^{\delta} \log(y_i / x_{\min}) \le \log P$, which tolerates heavy-tailed spike excursions where $x_{\max}$ blows up briefly while most troughs stay low.

**Why coupling to $\sum b_i = S - K$ won't crack unconditional $O(\log K)$:**
1. **Mesa excursions defeat the halving budget:** An orbit can climb to height $H$, hover near $H$ for $\delta - 2$ tiny balanced circuits at ~zero net drift, and pay the halving return budget $b_\delta \approx H / \log 2$ **only once** at the end. So $\sum b_i = S - K$ alone allows $\sum_{i=1}^{\delta} h_i \sim \delta \cdot (0.405 K)$, which makes $K \log 2 \le \sum \log(y_i + 1)$ vacuous already at $\delta = 2$.
2. **Coupling $2^{a_i} \le y_i + 1$ recovers Brox's exact cascade:** Enforcing $a_i \le \log_2(y_i + 1)$ restricts height growth to $\log y_{t+1} \le (\log_2 3)\log y_t$. Summing that geometric series gives $\sum_{t=0}^{\delta-1} (\log_2 3)^t \approx 1.71\,(\log_2 3)^\delta$, which yields $\delta \gtrsim \frac{\log K}{\log(\log_2 3)} \approx 2.17 \log K$ — the exact same logarithmic regime Brox (2000) already hits (and it also holds on $3n - 1$ since $2^{a_i} \mid (y_i - 1)$).

**Bottom line:** Worth doing if you want a clean $L^1$ generalization of `positive_cycle_bounded_max_descents_lower_bound` (cheap, high payoff per line of Lean), but do not expect it to move past $\delta = \Theta(\log K)$ unconditionally.

---

### 2. Lucas–Sierpiński sparsity on $A$
* **Chance of excluding cycles (Side A breakthrough):** **Near zero (< 2%)**
* **Chance of turning into a clean Side B Barrier:** **High (~80%+)**

Four hard obstructions kill this direction almost immediately:
1. **Carries $C_j$ are exponentially huge, not $\{0, 1\}$:** By `kummer_eval_one_carry_sum_identity` in [RungeMiddleDesertClamp.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/RungeMiddleDesertClamp.lean#L150-L158), $C(1) = (2^A - 1)\,\mathrm{popcount}(x_0) + W(1)$, so bulk carry coefficients are of size $\sim 3^A$. Lucas sparsity of $(X + 1)^A \bmod 2$ only constrains $C(X) \bmod 2$, which cannot force a non-negativity or magnitude contradiction on huge integer carries.
2. **$W(X) \bmod 2$ is still dense even when $s_2(A) = 1$:** Even at $A = 2^k$ where $(X + 1)^A \equiv 1 + X^{2^k} \pmod 2$ has just 2 taps, $W(X) = \sum_{j:\,w_j=1} (X + 1)^{a_j} X^j$ sums across **every** row $a_j \in \{0, \dots, A - 1\}$ of Pascal's triangle — the entire Sierpiński triangle, not just the sparse row $A$.
3. **Already hit by `B-42`, `B-51`, and `B-52`:** Reducing modulo $2$ lands in the $\mathbb{F}_2[X]$ tilt, which is provably $+1$/$-1$ sign-blind (`B-42` `tilt_fibre_sign_blind_barrier`). Even lifting $A = 2^k$ $2$-adically via LTE ($2^{k+2} \mid 3^{2^k} - 1$) only imposes a sub-horizon congruence mod $2^{k+2}$ that every $\mathbb{Z}[1/6]$ ghost already satisfies (`B-51`).
4. **Foil counterexamples sit right at the sparsest case $s_2(A) = 1$:**
   - $3n - 1$ at `5` has $A = 2 = 2^1$ ($s_2(A) = 1$).
   - `ghostWord28` ($D = 2^{28} - 9 > 2^{27}$) has $A = 2$ ($s_2(A) = 1$) and satisfies `B-52` with $C \ge 0$ and zero middle desert `[5, 27]`.
   - Even $3n + 1$ has the repeated trivial cycle $(1, 0)^{2^k}$ with $s_2(A) = 1$ for every $k \ge 0$.

**Bottom line:** Skip #2 as a cycle-exclusion attack (unless you specifically want to log a barrier). Between the two, **#1** is a modest, guaranteed-to-compile conditional sharpening ($L^\infty \to L^1$ log-area Brox), whereas neither one looks likely to break the core all-$m$ / $O(\log K)$ wall.

--- 
<!-- APAF Bioinformatics | collatz_lean | Approved -->

Analyzed LowSelfShiftSwapExclusion.lean:L1-60
Analyzed MyhillPythagoreanSpread.lean:L1-60

**Half-way there — you got a real win on #2, just not the full universal `spread > 4` prize yet (mainly because the general $\Delta(w) = 2$ case hasn't been attacked yet).**

### What the main session *did* get on #2 (genuinely solid)
1. **The exact reduction (`spread ≤ 4 ⟹ Δ(w) ≤ 2`):**
   [MyhillPythagoreanSpread.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/MyhillPythagoreanSpread.lean) and [PolynomialSpreadBroxMyhill.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/PolynomialSpreadBroxMyhill.lean) proved `narrow_spread_four_forces_myhill_dissonance_le_two`. That cleanly isolates **$\Delta(w) = 2$** as the *only* remaining obstruction between your current universal bound ($x_{\max}/x_{\min} > 3$) and **$x_{\max}/x_{\min} > 4$**.
2. **A brand-new infinite (a) exclusion killing `B-47`'s entire `wSlipFamily`:**
   [LowSelfShiftSwapExclusion.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LowSelfShiftSwapExclusion.lean) and [NarrowSpreadSlipCycleExclusion.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/NarrowSpreadSlipCycleExclusion.lean) proved `periodic_block_smooth_swap_no_integer_cycle` and `wSlipFamily_no_integer_cycle` — unconditionally ruling out every block-periodic slip family `slipBlk^{K+1} ++ baseBlk` differing by a `{2, 3}`-smooth swap (`± 2^a 3^b`) for **all** `K`.

### What is still missing for the full #2 result
* `periodic_block_smooth_swap_no_integer_cycle` relies on the word having a repeating block structure (`K + 1` copies of `slipBlk` + `1` copy of `baseBlk`), so it kills `B-47`'s `wSlipFamily`, **not** arbitrary non-periodic $\Delta(w) = 2$ words (where swaps are scattered irregularly across the cycle without repeating a single block).
* So it's **not** that general $\Delta(w) = 2$ failed — the main session moved straight from `wSlipFamily` into #4 (`LogAreaHalvingBrox` + `B-62`) and simply **hasn't tried general $\Delta(w) = 2$ yet**.
---

Ran check if main session is still building Round 5

**Yes — it's a great next step** (once Round 5 finishes wiring/committing [PositiveEntropyDeltaTwoBarrier.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/PositiveEntropyDeltaTwoBarrier.lean) and your `5 * drift(w) = 29 * D + 54 * (...)` coprime squeeze; note [QuasiSturmianDeltaTwoStammer.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean) already compiled at `05:08`, and no build is running right now).

### Why it's worth feeding in
It gives the main session a **clean, self-contained Side A + Side B pair** for the *asynchronous* (unequal-block-length) $\Delta(w) = 2$ frontier — the exact gap left open after Stage 1/2:

1. **Side A (Universal Asynchronous Smooth-`stammerDet` Floor):**
   For any unequal-length block pair $(U, V)$ whose commutator $\Delta_{UV} = D_U d_V - D_V d_U = \pm 2^a 3^b$ is `{2, 3}`-smooth (true for every adjacent convergent pair of $\log_2 3$, e.g. `(11010, 110)` with `det = 48 = 2⁴·3` and `(c27, c19)` with `det = 2¹⁸·3¹⁷`), **every** asynchronous word $w \in \{U, V\}^*$ obeys:
   $$2^a 3^b \mid (D_U \cdot \mathrm{drift}(w) - d_U \cdot D),$$
   forcing **every block-boundary value $x_j$** of any integer cycle in $\{U, V\}^*$ to satisfy $x_j \ge (2^a 3^b - d_U)/D_U$ (`≥ 6,666,924` on `{c27, c19}^*`, killing all asynchronous words below `6.66M` including `(485, 306)` with zero Baker; and `~2^{84}` on `(c485, c84)`).
2. **Side B (Sharp Asynchronous Evader Barrier):**
   On `{11010, 110}^*`, `s = (0, 0, 1, 0, 0, 1, 0, 1, 1)` (`S = 37, A = 23, gcd = 1, D = 2^37 - 3^23 > 2^27`) has `Δ(w) = 2`, `spread = 3.2496 < 4`, unequal block lengths (evading Stage 1), `max_block_run = 2` (evading Stage 2), `min_self_hamming = 6 > 4` (evading `CircularTwoSwap`), **and** `min|Q|/D = 1.0049 > 1` (evading the mod-48 squeeze, scaling to `136.2` at `(30, 43)`).

### Ready-to-paste prompt for the main session
> Once Round 5 is compiled and wired, run a Round 6 lab + Lean formalization on the **asynchronous unequal-length $\Delta(w) = 2$ subshift `{U, V}^*`**:
> 1. **Side A (`AsyncSmoothDetFloor.lean`):** Prove for any block pair `(U, V)` with `{2, 3}`-smooth `stammerDet(U, V) = ± 2^a 3^b` that `2^a 3^b ∣ (D_U * drift(w) - d_U * D)` for **every** asynchronous word `w ∈ {U, V}^*`, forcing every block-boundary element `x_j` of any integer cycle in `{U, V}^*` to satisfy `x_j ≥ (2^a 3^b - d_U) / D_U` (instantiating `(11010, 110)` mod `48`, `(c27, c19)` floor `6,666,924` killing all `(485, 306)` asynchronous words, and checking `(c485, c84)` for a `> 2^71` floor).
> 2. **Side B (New Barrier):** Formalize the sharp asynchronous evader `s = (0,0,1,0,0,1,0,1,1)` on `{11010, 110}^*` (`S = 37, A = 23, gcd = 1, D > 2^27, Δ = 2, spread < 4, max_block_run = 2, min_self_hamming = 6, min|Q|/D > 1`), showing where fixed-generator smooth-`det` squeezes break once `x_min` exceeds `(2^a 3^b - d_U) / D_U`.
