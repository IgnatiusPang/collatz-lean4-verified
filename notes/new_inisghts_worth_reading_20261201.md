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

<!-- APAF Bioinformatics | collatz_lean | Approved -->