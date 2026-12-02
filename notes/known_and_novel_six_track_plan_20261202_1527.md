# Known Formalisation & Original Research Plan: Six-Track Collatz Programme (`K1–K3` + `N1–N3`)

**Timestamp:** `2026-12-02 15:27 AEDT`  
**Status:** 100% Complete — Frozen (2026-12-02)  
**Scope:** Top three **first-in-world Lean 4 (`v4.36.0`) formalisations** of peer-reviewed landmark theorems (`K1–K3`), followed by three **genuinely original, publishable mathematical and formalisation tracks** (`N1–N3`), all engineered to obey `collatz-anti-treadmill`, `BARRIER_LEDGER.md` (`B-01..B-75`), zero `sorryAx`, and zero `Lean.ofReduceBool` (`native_decide`).

---

## 1. Multi-Repository Routing Architecture

| Track Category | Primary PDF Target (`dist/papers/`) | Lean 4 Implementation Target | Fallback / Downstream Sync |
| :--- | :--- | :--- | :--- |
| **Known Papers (`K1–K3`)** | `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/dist/papers/<key>.pdf` (retrieved via `paper-finder` or sanctioned open-access repositories; never bypass paywalls/CAPTCHAs) | Standalone Lake package `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/<AuthorYear>/` (matching `Andaloro2000/`, `Korec1994/`, `Tao2022/`) | **Fallback:** If a full primary PDF cannot be obtained into `dist/papers/`, formalise cleanly inside `/Users/ignatiuspang/Workings/2026/collatz_lean` (`CollatzAnalytic/`). Also mirror core `Monks2006` definitions and main theorems into `collatz_lean` to anchor `N1`. Register bibliographic keys in `references.md`. |
| **Novel Results (`N1–N3`)** | Primary theorems proved cleanly inside `collatz_lean` | `/Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/` + `CollatzSynthesis/` + `BARRIER_LEDGER.md` / `BarrierRegistry.lean` | Extract flagship manuscript package(s) — starting with `ap-sufficiency-dichotomy/` (`K3 + N1`) — into `/Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/` (`lean4/`, `manuscript/`, `simulations/`). |

---

## 2. Anti-Treadmill Pre-Plan Gate (`collatz-anti-treadmill`)

| Track | Gate 1: Infinite / Universal Quantification? | Gate 2: Genuine Structural Mechanism (vs. `B-01..B-75`) | Status |
| :--- | :--- | :--- | :--- |
| **K1 (`Lagarias1990`)** | $\forall x_0 \in \mathbb{Z}_{(2)}, \forall w \in \{0,1\}^S$ ($S \ge 1$); exact cycle-period characterisation over all periods $S$. | Establishes exact parity-word primitivity $\leftrightarrow$ rational-cycle minimality bijection even when $\gcd(2^S - 3^A, \mathcal{C}(w)) > 1$. | **PASS** |
| **K2 (`MatthewsWatts1984`)** | $\forall d, \forall k \in \mathbb{N}$ clopen cylinders on $\mathbb{Z}_2$ / $\mathbb{Z}_d$ and all odd $(b, c)$ in $T_{2,b,c}$. | Proves exact Haar measure preservation, strong mixing, and metric entropy $\log 2$, contrasted explicitly against integer cycles in $5x + 1$ (`B-04`, `B-06`). | **PASS** |
| **K3 (`Monks2006`)** | $\forall A \in \mathbb{N}, \forall B \in \mathbb{N}_{>0}$, universally across every non-degenerate arithmetic progression $A + B\mathbb{N}$. | Combines $2$-adic forward peeling, $3$-adic Lifting-the-Exponent digit decoupling, and mod-$M$ inverse affine transitivity. | **PASS** |
| **N1 (`GenAPSufficiencyDichotomy`)** | $\forall b, c$ ($\gcd(c, 6) = 1$), $\forall A \in \mathbb{N}, \forall B \in \mathbb{N}_{>0}$: sharp $\iff$ boundary $\gcd(B, c) = 1$. | Proves divisor-strata isolation ($d \mid c$, `B-76`) on one side and inverse affine commutator $(\mathbb{Z}/M\mathbb{Z}, +)$ transitivity on the other. | **PASS** |
| **N2 (`UniversalSpreadDiscrepancy`)** | $\forall k \ge 1, \forall L \le S, \forall K \ge 1$: universal $M < 2^k m$ run-length exclusion, window discrepancy, and $\Delta \ge K$ witness family. | Replaces fixed-$\Delta$ analysis with an all-$k$ geometric spread-to-run-alphabet hierarchy plus unbounded-$c_K$ cycle realisability vs. Mersenne $\Delta = 1$. | **PASS** |
| **N3 (`NaturalAffineDecidability`)** | $\forall P \ge 1$ total maps `NaturalAffineCollatz P` and arbitrary Minsky $2$-counter machines $M$. | Separates uniform subcritical $K$-step contractive maps (provably decidable) from total positive-shift Minsky encodings ($\Pi_2^0$-universal / undecidable). | **PASS** |

---

## Part I — Top Three Known Landmark Results (`K1–K3`: First-in-World Lean 4 Formalisations)

### Track K1 — `Lagarias1990`: Rational Cycles & Parity-Word Primitivity (`lagarias1990`)
* **Citation Key:** `lagarias1990` — J. C. Lagarias, *"The set of rational cycles for the $3x + 1$ problem"*, *Acta Arithmetica* 56(1), pp. 33–53 (1990).
* **Phase K1.0 (Primary PDF Acquisition & Audit):**
  1. Attempt PDF download into `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/dist/papers/lagarias1990.pdf` and register `lagarias1990` in `references.md`.
  2. Read and tabulate every numbered Lemma/Theorem/Proposition from the audited PDF (fallback to `collatz_lean/CollatzAnalytic/` if full PDF cannot be obtained).
* **Phase K1.1 (Standalone Package Scaffold & $\mathbb{Z}_{(2)}$ Shortcut Dynamics):**
  * Target: `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/Lagarias1990/` (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, reusing `AdelicRationalCycle.lean`, `LorenzCycle.lean`, `TwoAdicConjugacy.lean`).
  * Formalise $\mathbb{Z}_{(2)} = \{u / d \in \mathbb{Q} : 2 \nmid d\}$ closure under $T(x) = x/2$ ($2 \mid \text{num}(x)$) and $T(x) = (3x + 1)/2$ ($2 \nmid \text{num}(x)$), exact parity-itinerary embedding $\Phi : \mathbb{Z}_{(2)} \to \mathbb{Z}_2$, and injectivity of $\Phi$ on $\mathbb{Z}_{(2)}$.
* **Phase K1.2 (Rational Cycle Formula & Primitivity Bijection):**
  * Prove `rational_cycle_eq_horner`: every $S$-periodic $\mathbb{Z}_{(2)}$ orbit along parity word $w \in \{0,1\}^S$ ($A$ ones) equals $x_0 = \mathcal{C}(w) / (2^S - 3^A)$ (or negative sign when $3^A > 2^S$).
  * Prove **`primitive_rational_cycle_iff_primitive_word`**: minimal rational orbit period $\text{minPer}(x_0) = S$ **if and only if** $w$ is primitive as a cyclic binary word, carefully handling reduced fractions where $\gcd(2^S - 3^A, \mathcal{C}(w)) > 1$.
  * Formalise the exact rational-cycle counting / parity-length uniqueness and denominator coprimality theorems from the audited PDF, plus `T_{2,b,c}` extension and a concrete `> 2^27` rational cycle witness (`ghostWord28`).
* **Phase K1.3 (Package Verification):**
  * Build with `lake build`, run compile-time `#print axioms` verification (`0 sorryAx`, `0 Lean.ofReduceBool`), and write a 1-to-1 theorem audit `README.md`.

---

### Track K2 — `MatthewsWatts1984` (+ `wirsching1998`): $\mathbb{Z}_2$ Haar Measure Preservation & Strong Mixing
* **Citation Keys:** `matthews1984` — K. R. Matthews & A. M. Watts, *"A generalization of Hasse's generalization of the Syracuse algorithm"*, *Acta Arithmetica* 43(2), pp. 167–175 (1984); `wirsching1998` — G. J. Wirsching, *The Dynamical System Generated by the $3n + 1$ Function* (1998).
* **Phase K2.0 (Primary PDF Acquisition & Audit):**
  1. Attempt PDF download into `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/dist/papers/matthewswatts1984.pdf` and register `matthews1984` / `wirsching1998` in `references.md`.
  2. Audit the exact theorem list from the primary PDF (fallback to `collatz_lean/CollatzAnalytic/` if PDF cannot be retrieved).
* **Phase K2.1 (Cylinder Algebra & Haar Measure Preservation):**
  * Target: `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/MatthewsWatts1984/` (building on `TwoAdicConjugacy.lean` and `ThreeAdicProfiniteMeasure.lean`).
  * Define generalised affine residue-class maps $T_{d, m_i, r_i}$ on $\mathbb{Z}_d$ (with clean specialisation to $T_{2,b,c}$ for odd $b, c \ge 1$) and finite clopen cylinder sets $C(a, k) = a + 2^k \mathbb{Z}_2$ (and $d$-adic cylinders $a + d^k \mathbb{Z}_d$) with exact Haar mass $\mu(C(a, k)) = 2^{-k}$.
  * Prove `preimage_cylinder_haar_preserving`: via the Bernstein–Lagarias conjugacy (`parityMap` $\leftrightarrow$ `shift2Adic`), $T_{2,b,c}^{-1}(C(a, k))$ is a disjoint union of $2$ cylinders of depth $k + 1$ (or $d$ cylinders of depth $k + 1$ in the general $d$-adic case when $\gcd(m_i, d) = 1$), yielding exact invariance $\mu(T^{-1}(E)) = \mu(E)$ on the cylinder algebra and its Borel completion.
* **Phase K2.2 (Strong Mixing, Metric Entropy, & `B-04`/`B-06` Integer Cycle Foil):**
  * Prove **`two_bc_z2_strong_mixing`**: for arbitrary cylinders $A$ of depth $k_A$ and $B$ of depth $k_B$, $\mu(T_{2,b,c}^{-n}(A) \cap B) = \mu(A) \cdot \mu(B)$ for all $n \ge k_B$ (exact endomorphism / Bernoulli mixing), establishing metric entropy $\log 2$.
  * Formalise the structural warning (`B-04`, `B-06`): prove **`five_x_plus_one_mixing_yet_cycles`**, certifying both strong $\mathbb{Z}_2$-Haar mixing of $T_{2,5,1}$ and its nontrivial integer cycles `{13, 17}` (alongside `> 2^27` cylinder preimage separation witnesses).
* **Phase K2.3 (Package Verification):**
  * Build standalone with `lake build`, verify `#print axioms`, and document 1-to-1 paper mapping in `README.md`.

---

### Track K3 — `Monks2006`: Universal Sufficiency of Every Arithmetic Progression (`monks2006`)
* **Citation Key:** `monks2006` — K. M. Monks, *"The sufficiency of arithmetic progressions for the $3x + 1$ conjecture"*, *Proc. Amer. Math. Soc.* 134(10), pp. 2861–2872 (2006).
* **Phase K3.0 (Primary PDF Acquisition & Audit):**
  1. Attempt PDF retrieval into `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/dist/papers/monks2006.pdf` and register `monks2006` in `references.md`.
  2. Extract and index every helper lemma and main theorem on pp. 2861–2872 (fallback to `collatz_lean` if PDF is unavailable; mirror core definitions into `collatz_lean/CollatzAnalytic/` regardless so Track `N1` builds directly on it).
* **Phase K3.1 (Sufficiency Calculus & Global Reductions):**
  * Target: `/Users/ignatiuspang/Workings/2026/collatz-ccchallenge/Monks2006/` (+ `collatz_lean` bridge anchored to `AndaloroCoalescence.lean`, `InverseTreeLyapunov.lean`, and `SixAdicProductCRT.lean`).
  * Formalise `IsSufficientSet T S`: $\forall x \ge 1, \exists y \in S, \exists i\, j \in \mathbb{N},\, T^{[i]}(x) = T^{[j]}(y)$, plus stronger `IsForwardSufficientSet` and exact reductions (`collatz_iff_sufficient`, `no_nontrivial_cycles_of_sufficient`, `no_divergent_orbits_of_sufficient`).
* **Phase K3.2 (Three-Stage Number-Theoretic Proof of Monks's Main Theorem):**
  1. **Forward $2$-Adic Modulus Peeling:** Factor $B = 2^r 3^s M$ ($\gcd(M, 6) = 1$) and trace forward $T$-steps to eliminate $2$-adic constraints and guarantee odd target residues coprime to $3$.
  2. **Backward Inverse Syracuse Tree & $3$-Adic LTE Lifting:** Extend `invSyracuse k z = (2^k z - 1)/3` (`InverseTreeLyapunov.lean`) with $3$-adic Lifting-the-Exponent (`val3 (2^(2 * 3^s) - 1) = s + 1`) so backward paths hit arbitrary target residues mod $3^s$ without disturbing mod-$M$ arithmetic.
  3. **Mod-$M$ Inverse Affine Transitivity ($\gcd(M, 6) = 1$):** Using backward steps $z \mapsto 2z$ and $z \mapsto (2z - 1)/3$ ($z \equiv 2 \pmod 3$), construct explicit backward generator pairs acting transitively on $\mathbb{Z}/M\mathbb{Z}$ via the shift commutator $\tau(z) = z + 3^{-1} \pmod M$.
  * Conclude **`monks_2006_ap_sufficient`**: $\forall A \in \mathbb{N}, \forall B \in \mathbb{N}_{>0}$, $(A + B\mathbb{N}) \cap \mathbb{N}_{>0}$ is sufficient for $3x + 1$, recovering `andaloro2000` (`1 + 16\mathbb{N}`) as a corollary, plus `> 2^27` explicit coalescence witnesses.
* **Phase K3.3 (Package Verification & `collatz_lean` Sync):**
  * Run `lake build`, compile-time `#print axioms`, and mirror `Monks2006` definitions/theorems cleanly into `collatz_lean` for Track `N1`.

---

## Part II — Top Three Original Mathematical Results (`N1–N3` in `collatz_lean` + Draft Manuscript)

### Track N1 — Exact Arithmetic-Progression Sufficiency Dichotomy for General $T_{2,b,c}$
* **Target Module:** `/Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/GenAPSufficiencyDichotomy.lean` + **Barrier `B-76`** in `BARRIER_LEDGER.md` & `BarrierRegistry.lean`.
* **Mathematical Discovery (Original Classification):** Unlike $3x + 1$ (`monks2006`), for $c > 1$ with $\gcd(c, 6) = 1$, arithmetic progressions **fail** to be sufficient whenever $\gcd(B, c) > 1$ because divisor strata $d\mathbb{N}_{>0}$ ($d \mid c$) form closed invariant sub-systems conjugate to $T_{2,b,c/d}$.
* **Deliverables:**
  1. **`gen_two_b_c_divisor_strata_invariance`:** For all odd $b, c \ge 1$ with $\gcd(b, c) = 1$ and every $d \mid c$ ($d > 1$), $\forall n \ge 1,\, d \mid n \iff d \mid T_{2,b,c}(n)$; both $d\mathbb{N}_{>0}$ and $\mathbb{N}_{>0} \setminus d\mathbb{N}_{>0}$ are strictly $T_{2,b,c}$-invariant, and $T_{2,b,c}\big|_{d\mathbb{N}_{>0}}$ is conjugate via $n \mapsto d n$ to $T_{2,b,c/d}$.
  2. **`gen_two_b_c_ap_not_sufficient_of_gcd_gt_one` (Barrier `B-76`):** Whenever $\gcd(b, c) = 1$ and $\gcd(B, c) > 1$, **zero** arithmetic progressions $A + B\mathbb{N}$ are sufficient for $T_{2,b,c}$. Certify two crisp $3x + 5$ counter-witnesses: $5\mathbb{N}_{>0}$ misses `{19, 31, 49, 76, 38}` and `{23, 37, 58, 29, 46}`, while $r + 5\mathbb{N}$ ($5 \nmid r$) misses the invariant stratum `{5, 20, 10}` (`B-76`).
  3. **`three_x_plus_c_ap_sufficient_iff_coprime`:** Complete if-and-only-if classification for $T_{2,3,c}$ ($\gcd(c, 6) = 1$): for all $A \in \mathbb{N}$ and $B \in \mathbb{N}_{>0}$, $(A + B\mathbb{N}) \cap \mathbb{N}_{>0}$ is sufficient for $T_{2,3,c}$ **if and only if $\gcd(B, c) = 1$** — proved via the generalised inverse affine commutator $\tau_c(z) = z + 3^{-1} c \pmod M$, which generates $(\mathbb{Z}/M\mathbb{Z}, +)$ precisely when $\gcd(c, M) = 1$, coupled with $3$-adic LTE digit lifting ($\gcd(c, 3) = 1$). Specialises at $c = 1$ to `monks_2006_ap_sufficient`.

---

### Track N2 — Universal $\forall k \ge 1$ Spread–Discrepancy, Run-Alphabet & Realisability Hierarchy
* **Target Module:** `/Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/UniversalSpreadDiscrepancyHierarchy.lean` (extending `GenSpreadAndDiscrepancy.lean` and `CircularTwoBalancedStructure.lean`).
* **Mathematical Discovery (Original Classification):** Generalises the $\Delta \le 2$ / spread-$< 4$ theory from fixed threshold $k = 2$ to **every** power-of-$2$ spread scale $M < 2^k m$ ($\forall k \ge 1$) and proves that for $T_{2,3,c}$, odd shifts $c$ realise arbitrarily high circular discrepancy $\Delta \ge K$.
* **Deliverables:**
  1. **`strict_pow_two_spread_run_bounds` ($\forall k \ge 1$):** Every positive periodic $T_{2,3,1}$ shortcut orbit confined to $[m, M]$ with strict spread $M < 2^k m$ forbids $k$ consecutive even steps (`0^k` absent cyclically) and bounds every maximal `1`-run length $r$ by $3^r < 2^{r+k}$ (recovering $k = 1 \Rightarrow z = 0, r \le 1$ and $k = 2 \Rightarrow \{10, 110, 1110\}$ without finite case enumeration). *(Verify carefully against $k = 2$ `x_min` corner steps before coding: e.g. $M < 2^k m$ vs. $T_{2,3,1}^k(M)$ monotonicity.)*
  2. **`strict_pow_two_spread_window_discrepancy`:** Combines $M < 2^k m$ with `gen_abc_window_discrepancy_spread_bound` to derive a universal pure-integer bound on circular $L$-window discrepancy $\Delta_L(w)$ for **every** $k \ge 1$ and **every** window length $L \le S$.
  3. **`unbounded_discrepancy_realised_by_three_x_plus_c`:** Explicit closed-form primitive block family $w_K = \texttt{1}^K\texttt{0}^{K+1}$ ($S_K = 2K + 1, A_K = K, 3^K < 2^{2K+1}$) proving that for **every** $K \ge 1$, setting $c_K = 2^{2K+1} - 3^K$ (with $\gcd(c_K, 6) = 1$) gives a genuine positive primitive $T_{2,3,c_K}$ cycle starting at $x_0(K) = 3^K - 2^K$ with exact spread $2^{K+1}$ and circular $K$-window discrepancy $\Delta_K(w_K) = K$ — contrasted cleanly with Mersenne $1$-circuits $\texttt{1}\texttt{0}^K$ of $T_{2,2^{K+1}-1,1}$, where spread grows as $2^K \to \infty$ while $\Delta = 1$ stays minimal.

---

### Track N3 — Sharp Decidable vs. Undecidable Boundary for Natural Total Affine Collatz Maps
* **Target Module:** `/Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/NaturalAffineDecidabilityBoundary.lean` (upgrading `ConwayFractran.lean` and complementing `GenSynchronousCycleBoundary.lean`).
* **Mathematical Discovery (Original Computability Boundary):** Closes the gap between partial FRACTRAN (`Option ℕ`, $b_r = 0$) in `ConwayFractran.lean` and **total** natural affine Collatz maps $g(n) = (a_{n \bmod P}\, n + b_{n \bmod P}) / d_{n \bmod P} : \mathbb{N} \to \mathbb{N}$, proving both a universal decidable contraction boundary and total positive-shift Minsky universality.
* **Deliverables:**
  1. **`NaturalAffineCollatz P` Total Structure:** Clean modular specification requiring $P \ge 1$, $d_r \ge 1$, $d_r \mid P$, and $d_r \mid (a_r r + b_r)$ for every $r < P$, guaranteeing $g : \mathbb{N} \to \mathbb{N}$ is total with zero rounding/truncation defects.
  2. **`decideUniformSubcriticalAffine_iff` (Sharp Decidable Subclass):** Prove that whenever there exists a finite horizon $K \ge 1$ such that every $K$-step residue walk indexed by `s < P^K` satisfies $A_K(s) < D_K(s)$, there is an explicit computable threshold $N_{\max}(g, K)$ above which every orbit strictly drops below itself within $\le K$ steps — yielding a kernel-verified `Bool` decision procedure (`decideTotalReachesOne g K`) certifying `∀ n ≥ 1, ∃ t, g.eval^[t] n = 1` and enumerating all integer cycles.
  3. **`totalAffineCollatz_reaches_one_iff_minsky_halts` (Total Positive-Shift Universality):** Construct an explicit compiler from any Minsky $2$-counter machine $M$ into a **total** `NaturalAffineCollatz P` map $g_M : \mathbb{N} \to \mathbb{N}$ (routing halting and ill-formed states via positive affine shifts $b_r \ge 1$ straight into the sink cycle at `1`, inspired by `kurtz-simon2007`), proving unconditionally that $M$ halts from $(c_1, c_2)$ **if and only if** $\exists t,\, g_M^{[t]}(\text{enc}(M, c_1, c_2)) = 1$.

---

## 3. Manuscript Extraction (`collatz-lean4-draft-manuscripts`)

Once Tracks `K3` and `N1` are fully kernel-verified, extract the standalone publication package **`/Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/ap-sufficiency-dichotomy/`**:
1. `lean4/` — Self-contained Lean 4 (`v4.36.0`) formalisation of `Monks2006` + `GenAPSufficiencyDichotomy` (`ManuscriptVerification.lean`, `MANIFEST.md`, `CROSSREF.md`, `AXIOM_AUDIT_LOG.txt`).
2. `simulations/` — Exact integer counterexamples (`3x+5`, `3x+7`), backward tree coverage scripts, 300 DPI figures, and automated `sync_lean_manuscript.py` + `verify_manuscript_claims.py` auditors.
3. `manuscript/` — LaTeX paper (`main.tex`, `references.bib`, `main.pdf`) compiled cleanly and checked against `PRE_ADVERTISEMENT_CHECKLIST.md`.

---

## 4. Verification & Kernel Audit Protocol

Every completed package and module must pass all of the following checks before completion:
1. **Lean 4 Build (`v4.36.0`):**
   - Standalone `collatz-ccchallenge/<AuthorYear>/`: `lake build` exits `0` with `#print axioms` confirming `[propext, Classical.choice, Quot.sound]` (or subsets) only.
   - `collatz_lean`: `lake build`, `cd CollatzAnalytic && lake build`, and `cd CollatzSynthesis && lake build` all exit `0`.
2. **Forbidden-Axiom Gate:** Zero `sorryAx` and zero `Lean.ofReduceBool` across every main theorem and witness.
3. **Barrier Synchronisation:** After registering `B-76` in Track `N1`, run `python3 simulations/barriers/ledger_sync_check.py` inside `collatz_lean` to confirm `LEDGER_SYNC_CHECK_ALL_PASSED (B-01 .. B-76)`.
4. **Non-Vacuity Witnesses:** Every track includes explicit kernel-verified witnesses strictly above $2^{27}$ (`134,217,728`).

---

## 5. Re-Plan Triggers

* Pause and re-plan immediately if a primary PDF for `K1`, `K2`, or `K3` cannot be legally obtained from open-access sources (automatically triggering the `collatz_lean` fallback for that track).
* Pause and re-plan if primary-PDF auditing of `Lagarias1990`, `MatthewsWatts1984`, or `Monks2006` reveals any theorem statement requiring an additional hypothesis or Mathlib measure-theory bridge not anticipated above.
* Reject any helper proof in `N1–N3` that falls back to finite-horizon `decide` tables instead of universal $\forall$ quantification (`collatz-anti-treadmill`).

<!-- APAF Bioinformatics | known_and_novel_six_track_plan_20261202_1527.md | Approved | 2026-12-02 -->
