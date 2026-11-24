# Master Plan: Attacking the Global Collatz Conjecture in Lean 4

> [!IMPORTANT]
> **Mathematical Reality Check:** Nobody—human or AI—knows how to prove the full, unconditional Collatz conjecture over $\mathbb{Z}_{>0}$ today. Even Conway (1972) proved that slightly generalized Collatz-style piecewise linear maps are **Turing-complete and algorithmically undecidable**, meaning any complete proof *must* exploit special arithmetic properties of $3n + 1$ and $n / 2$ that mathematics has not yet discovered.

This document tracks all **20 machine-verified Lean 4 modules** (Phases 1–10, compiled with zero `sorry`s, zero custom `axiom`s, and zero `native_decide`) alongside the **Langlands-style Rosetta Stone** in [COLLATZ_LANGLANDS.md](COLLATZ_LANGLANDS.md) and the two open global frontier problems (`NoDivergentOrbits` and `NoNontrivialCycles`).

---

## Verified Status Across All 20 Modules

| Phase & Module | Status | Verified Results |
| :--- | :--- | :--- |
| [CollatzLean/Basic.lean](CollatzLean/Basic.lean) | ✅ Verified | `collatzStep`, `iterCollatz`, open `CollatzConjecture`, `StoppingTimeConjecture`, and `collatz_iff_stopping_time`. |
| [CollatzLean/Structural.lean](CollatzLean/Structural.lean) | ✅ Verified | Powers of two (`collatz_two_pow`), odd two-step shortcut, 1-step even descent, and 3-step descent for $n \equiv 1 \pmod 4$. |
| [CollatzLean/Cycles.lean](CollatzLean/Cycles.lean) | ✅ Verified | `{1, 2, 4}` invariance, exclusion of 1-cycles and 2-cycles, uniqueness of `{1, 2, 4}` among positive 3-cycles. |
| [CollatzLean/Diophantine.lean](CollatzLean/Diophantine.lean) | ✅ Verified (Phase 2) | Bohm–Sontacchi identity ($2^{e_k} T^k(n) = 3^{o_k} n + C_k$), `cycle_ratio_bound` ($3^{o_p} < 2^{e_p}$), and `cycle_min_period_three`. |
| [CollatzLean/Steiner.lean](CollatzLean/Steiner.lean) | ✅ Verified (Phase 3) | Shortcut embedding, Steiner's rising/falling chains, 1-circuit equation, and exclusions for $b = 1$ and $a = 1$. |
| [CollatzLean/Parity.lean](CollatzLean/Parity.lean) | ✅ Verified (Phase 4) | `parityVec` and $2^k$-periodicity (`terras_parity_periodicity`, `parityVec_periodic`). |
| [CollatzLean/Blueprint.lean](CollatzLean/Blueprint.lean) | ✅ Verified (Phase 1) | Finite Pigeonhole Principle (`bounded_seq_repeats`) and `collatz_iff_dichotomy` (`CollatzConjecture ↔ NoDivergentOrbits ∧ NoNontrivialCycles`). |
| [CollatzLean/Bounded.lean](CollatzLean/Bounded.lean) | ✅ Verified (`≤ 5,000`) | Pure kernel `decide` verification up to `1,000` and `5,000` (`collatz_verified_up_to_5000`, `no_nontrivial_cycle_up_to_5000`). |
| [CollatzLean/MGF.lean](CollatzLean/MGF.lean) | ✅ Verified (Phase 5A) | Terras Parity Bijection, exact binomial MGF (`mgf_shortcut_identity`), and exponential decay $84{,}375^m |B_{8m}| \le 65{,}536^m 2^{8m}$. |
| [CollatzLean/FunctionField.lean](CollatzLean/FunctionField.lean) | ✅ Verified (Phase 5B) | Carry-free $\mathbb{F}_2[t]$ arithmetic, Frobenius doubling, and **unconditional global proof over $\mathbb{F}_2[t]$** (`poly_collatz_conjecture`). |
| [CollatzLean/LorenzCycle.lean](CollatzLean/LorenzCycle.lean) | ✅ Verified (Phase 5C) | Universal Rational Lorenz Cycle existence (`lorenz_rational_cycle_exists`), `integer_cycle_divisibility`, and 6-step ghost knot `5/7`. |
| [CollatzLean/NegativeCycles.lean](CollatzLean/NegativeCycles.lean) | ✅ Verified (Phase 6A) | Exact conjugacy to $3n - 1$, reversed ratio $2^{e_p} < 3^{o_p}$, nontrivial cycles at `5` (period 5) and `17` (period 18), and non-termination. |
| [CollatzLean/ConwayFractran.lean](CollatzLean/ConwayFractran.lean) | ✅ Verified (Phase 6B) | FRACTRAN equivalence to residue-class linear maps (`fractran_rule_depends_only_on_mod`) and exact Minsky simulation (`compileMinsky_simulates_steps`). |
| [CollatzLean/ModThreeMarkov.lean](CollatzLean/ModThreeMarkov.lean) | ✅ Verified (Phase 6C) | Syracuse $3\mathbb{Z}$-annihilation, Tao's $3^m$ memory-loss theorem, `chi3` multiplicativity, and Dobrushin contraction $5/7 < 1$ on $(\mathbb{Z}/9\mathbb{Z})^\times$. |
| [CollatzLean/LanglandsBridge.lean](CollatzLean/LanglandsBridge.lean) | ✅ Verified (Phase 7) | Unifying $\text{GL}_2$ Borel matrix representation, 1-cocycle law, Lorenz-knot spectral eigenvector theorem, lattice cycle equivalence, and mod-$3^m$ eigenvalue annihilation. |
| [CollatzLean/CarryDynamics.lean](CollatzLean/CarryDynamics.lean) | ✅ Verified (Phase 8) | Exact carry decomposition ($a + b = (a \oplus b) + 2(a \mathbin{\&} b)$), `collatzStep_eq_poly_plus_carry`, halving invariance of `popcount`, Kummer's identity $s_2(a+b) + \text{carries}(a,b) = s_2(a)+s_2(b)$, $+1$ trailing-ones carry avalanche, and zero-avalanche contrast for $3n - 1$. |
| [CollatzLean/CarryObstruction.lean](CollatzLean/CarryObstruction.lean) | ✅ Verified (Phase 9) | Zero-carry block decomposition (`popcount_add_mul_two_pow`), classification of odd $s_2 \le 3$, uniform $\le 9$-step escape (`odd_popcount_le_three_escapes_or_reaches_one`), global exclusion of all nontrivial cycles with $s_2 \le 3$ (`no_nontrivial_cycle_odd_popcount_le_three`), and contrast `minus_nontrivial_cycle_stays_popcount_le_three`. |
| [CollatzLean/PopcountFour.lean](CollatzLean/PopcountFour.lean) | ✅ Verified (Phase 10A) | Universal $k$-bit separation jump (`sparse_bits_jump_popcount`, $k \mapsto 2k-1$ in 1 step), classification of odd $s_2 = 4$, and global exclusion of all nontrivial cycles staying within $s_2 \le 4$ (`no_nontrivial_cycle_odd_popcount_le_four`). |
| [CollatzLean/Sieve.lean](CollatzLean/Sieve.lean) | ✅ Verified (Phase 10B) | Algebraic Mod-32 descent sieve (28 residues proved symbolically + 4 shortcut-checked), `collatz_verified_up_to_100000`, and `nontrivial_cycle_all_ge_100001`. |
| [CollatzLean/EliahouBound.lean](CollatzLean/EliahouBound.lean) | ✅ Verified (Phase 10C) | Pure-integer `eliahou_cycle_sandwich` ($3^o < 2^e$, $2^e M^o \le (3M+1)^o$) and kernel-verified minimum cycle bounds `nontrivial_cycle_min_period_2510` ($o \ge 971, e \ge 1{,}539, p \ge 2{,}510$). |

---

## Remaining Open Problems Over $\mathbb{Z}_{>0}$

1. **`NoNontrivialCycles`:** Show $(2^{e_p} - 3^{o_p}) \nmid C_p(w)$ for all non-repeating parity words (equivalently, $\widetilde{M}(w)$ has no integral lattice $2^{e_p}$-eigenvectors $\binom{n}{1}$ outside $\{1, 2, 4\}$). Phase 10 proves any nontrivial cycle must visit $s_2(x) \ge 5$, exceed $100{,}000$ at every step, and have period $p \ge 2{,}510$; extending carry obstructions to arbitrary $s_2$ while distinguishing $+1$ avalanches from $-1$ zero-carry steps remains open.
2. **`NoDivergentOrbits`:** Upgrade bulk MGF contraction ($0.7767^m \to 0$) and $3$-adic Dobrushin mixing ($5/7 < 1$) to eliminate measure-zero divergent trajectories across $\mathbb{Z}_{>0}$—which reduces via `CarryDynamics.lean` to discovering a deterministic **carry-potential / Lyapunov functional** bounding low-to-high-bit carry regeneration without retreating to statistical averages or hitting Conway's FRACTRAN undecidability barrier.
