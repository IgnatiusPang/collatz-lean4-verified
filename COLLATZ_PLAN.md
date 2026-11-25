# Master Plan: Attacking the Global Collatz Conjecture in Lean 4

> [!IMPORTANT]
> **Mathematical Reality Check:** Nobody—human or AI—knows how to prove the full, unconditional Collatz conjecture over $\mathbb{Z}_{>0}$ today. Even Conway (1972) proved that slightly generalized Collatz-style piecewise linear maps are **Turing-complete and algorithmically undecidable**, meaning any complete proof *must* exploit special arithmetic properties of $3n + 1$ and $n / 2$ that mathematics has not yet discovered.

This document tracks all **38 machine-verified Lean 4 modules** (Phases 1–14, compiled with zero `sorry`s, zero custom `axiom`s, and zero `native_decide`) alongside the **Langlands-style Rosetta Stone** in [COLLATZ_LANGLANDS.md](COLLATZ_LANGLANDS.md) and the two open global frontier problems (`NoDivergentOrbits` and `NoNontrivialCycles`).

---

## Verified Status Across All 38 Modules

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
| [CollatzLean/ResidueTree.lean](CollatzLean/ResidueTree.lean) | ✅ Verified (Phase 11A) | Reflected symbolic `affineDrops` prover and certified `93.75%` (`960 / 1024`) stopping-time density modulo `1024` (`stopping_time_density_mod_1024`). |
| [CollatzLean/Sieve500kA.lean](CollatzLean/Sieve500kA.lean) | ✅ Verified (Phase 11B) | Parallel reflected Mod-1024 sieve covering quotients `q ∈ [97, 293)`. |
| [CollatzLean/Sieve500kB.lean](CollatzLean/Sieve500kB.lean) | ✅ Verified (Phase 11B) | Parallel reflected Mod-1024 sieve covering quotients `q ∈ [293, 489)`. |
| [CollatzLean/SternBrocotEliahou.lean](CollatzLean/SternBrocotEliahou.lean) | ✅ Verified (Phase 11C) | `collatz_verified_up_to_500000`, pure-integer Bernoulli & Stern–Brocot engine pushing period to **`p ≥ 4,229`**, and Steiner 1-circuit bound **`a ≥ 13,101, p ≥ 33,866, n ≥ 2^13101 - 1`**. |
| [CollatzLean/MultiplierBarrier.lean](CollatzLean/MultiplierBarrier.lean) | ✅ Verified (Phase 11D) | `5n + 1` guardrail preserving $+1$ avalanches yet cycling at `13` and `17` (period `10`, `thirteen_never_reaches_one_5n1`). |
| [CollatzLean/CycleCarryLaw.lean](CollatzLean/CycleCarryLaw.lean) | ✅ Verified (Phase 12A) | Exact `addCarries n 1 = val2 (n + 1)`, cycle-averaged $\sum s_2(3x_i) + o = \sum s_2(x_i) + e$, run-block zero-gain `popcount_mul3_ones_block`, and `389 * o + 1 ≤ 665 * ∑ onesRuns`. |
| [CollatzLean/BakerSteiner.lean](CollatzLean/BakerSteiner.lean) | ✅ Verified (Phase 12B) | Steiner 1-circuit squeeze, conditional `EffectiveBaker23 → NoNontrivialOneCircuitCycles`, Simons–de Weger $m$-circuit sandwich, and unconditional 2-circuit bound (`a1+a2 ≥ 13,000, p ≥ 33,605`). |
| [CollatzLean/TerrasDensity.lean](CollatzLean/TerrasDensity.lean) | ✅ Verified (Phase 12C) | Unconditional proof of Terras's 1976 natural-density-1 stopping-time theorem (`terras_asymptotic_density_one`) and depth-16 binary `DropTree` certifying **96.77%** (`63,422 / 65,536`). |
| [CollatzLean/TwoAdicConjugacy.lean](CollatzLean/TwoAdicConjugacy.lean) | ✅ Verified (Phase 12D) | Projective $\mathbb{Z}_2$ Bernstein–Lagarias conjugacy (`parityMap_left_inv`, `parityMap_right_inv`, `bernstein_lagarias_conjugacy`) + `CarryLyapunov` completion bridges (`lyapunov_500k_implies_collatz`). |
| [CollatzLean/SimonsDeWeger.lean](CollatzLean/SimonsDeWeger.lean) | ✅ Verified (Phase 13A) | Canonical `m`-circuit decomposition, linear-form squeeze (`m ≤ 500,001`), unconditional `m ≤ 68` bound (`A ≥ 11,801, S ≥ 18,705, p ≥ 30,506`), and conditional `EffectiveBaker23` `m`-circuit rise bound. |
| [CollatzLean/ClusterAutomaton.lean](CollatzLean/ClusterAutomaton.lean) | ✅ Verified (Phase 13B) | Reflected Horner symbolic bit-cluster automaton (`certifyCluster_sound`) excluding all nontrivial cycles staying within `popcount ≤ 5` or `popcount ≤ 6` (`no_nontrivial_cycle_odd_popcount_le_six`). |
| [CollatzLean/Mod27Contraction.lean](CollatzLean/Mod27Contraction.lean) | ✅ Verified (Phase 13C) | Symbolic $3$-adic Lifting-the-Exponent theorem (`two_order_three_pow_lift`) and Dobrushin contraction `28,985 / 29,127 < 1` on $(\mathbb{Z}/27\mathbb{Z})^\times$. |
| [CollatzLean/AdelicCycleBridge.lean](CollatzLean/AdelicCycleBridge.lean) | ✅ Verified (Phase 13D) | Continuous $\mathbb{Z}_2$ shortcut Bohm–Sontacchi equation (`two_adic_shortcut_bohm_sontacchi`), `bernstein_lagarias_periodic_iff`, and `no_nontrivial_cycles_iff_two_adic_shift`. |
| [CollatzLean/Sieve2MA.lean](CollatzLean/Sieve2MA.lean) | ✅ Verified (Phase 14A-1) | Pruned binary `DropTree` Mod-65,536 quotient-range certifier covering `16k+7`, `16k+11`, `32k+15` up to `2^21`. |
| [CollatzLean/Sieve2MB.lean](CollatzLean/Sieve2MB.lean) | ✅ Verified (Phase 14A-2) | `collatz_verified_up_to_2097152` (`2^21`) and global period **`p ≥ 12,824`** (`o ≥ 4,961, e ≥ 7,863`). |
| [CollatzLean/Mod81Contraction.lean](CollatzLean/Mod81Contraction.lean) | ✅ Verified (Phase 14D) | Algebraic Dobrushin decay (`dobrushin_exponential_decay`), `two_primitive_root_mod_81` (order `54`), and `mod81_exponential_tv_decay` on $(\mathbb{Z}/81\mathbb{Z})^\times$. |
| [CollatzLean/LaurentSimonsDeWeger.lean](CollatzLean/LaurentSimonsDeWeger.lean) | ✅ Verified (Phase 14B) | `simons_de_weger_68_circuits_m2m_bound` (**`A ≥ 15,601, S ≥ 24,727, p ≥ 40,328`**), `EffectiveBaker23` `m ≤ 6` closure, and `EffectiveLaurent23` (`laurent_implies_no_nontrivial_one_circuit`, `laurent_m_circuit_odd_bound`). |
| [CollatzLean/PopcountSeven.lean](CollatzLean/PopcountSeven.lean) | ✅ Verified (Phase 14C) | Global `popcount ≤ 7` cycle exclusion (`8 ≤ popcount`), `5n+1` `popcount ≤ 4` cycle contrast, and `adelic_cycle_synthesis`. |

---

## Remaining Open Problems Over $\mathbb{Z}_{>0}$

1. **`NoNontrivialCycles` (and `EffectiveBaker23` / `EffectiveLaurent23`):** Show $(2^{e_p} - 3^{o_p}) \nmid C_p(w)$ for all non-repeating parity words (equivalently, rule out periodic `shift2Adic` points in $\mathbb{N} \setminus \{1, 2\}$ via `no_nontrivial_cycles_iff_two_adic_shift`). Phases 11–14 prove any nontrivial cycle must exceed `2,097,152`, visit `popcount ≥ 8`, have period `p ≥ 12,824` (and **`p ≥ 40,328`** whenever `m ≤ 68`), obey `389 * o + 1 ≤ 665 * (∑ s_2(x_i) - ∑ c_{×3}(x_i))`, reach `p ≥ 33,866` (`1`-circuit), and eliminate all `m ≤ 6`-circuit cycles under `EffectiveBaker23` (all `1`-circuit cycles under `EffectiveLaurent23`).
2. **`NoDivergentOrbits` (and `CarryLyapunovAt`):** Exhibit a deterministic `CarryLyapunovAt M` potential preventing measure-zero $2$-adic outliers from decoupling $p=2$ and $p=3$ permanently (`lyapunov_implies_no_divergent_orbits`, `lyapunov_500k_implies_collatz`).
