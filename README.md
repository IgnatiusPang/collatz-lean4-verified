# CollatzLean

A standalone Lean 4 (`v4.36.0`, no Mathlib) multi-disciplinary formalization of the Collatz conjecture across **68 modules** (Phases 1–20), unified under a Langlands-style $\text{GL}_2$ Borel representation in [COLLATZ_LANGLANDS.md](COLLATZ_LANGLANDS.md) and tracked against [COLLATZ_PLAN.md](COLLATZ_PLAN.md).

## Mathematical Honesty

The global **Collatz Conjecture** (`∀ n ≥ 1, ∃ k, iterCollatz k n = 1`) over $\mathbb{Z}_{>0}$ remains an **open problem in mathematics**. In `CollatzLean.Blueprint`, we prove `CollatzConjecture ↔ (NoDivergentOrbits ∧ NoNontrivialCycles)`, cleanly isolating the two open frontier hypotheses without claiming them as theorems or axioms. By contrast, in `CollatzLean.FunctionField`, we prove the **complete, unconditional Global Collatz Conjecture over $\mathbb{F}_2[t]$** (`poly_collatz_conjecture`).

Every theorem proved in this repository passes Lean 4's kernel with:
- **Zero `sorry`s**
- **Zero custom `axiom`s**
- **Zero `native_decide`** (all finite verification goes through pure kernel `decide`)

## Module Inventory (All 68 Modules)

| Module | Verified Highlights |
| :--- | :--- |
| `CollatzLean.Basic` | Positivity invariants, `iterCollatz_add`, strong-induction bounded reduction, and global Terras equivalence (`collatz_iff_stopping_time`). |
| `CollatzLean.Structural` | Powers of two (`collatz_two_pow`), odd two-step shortcut (`odd_two_steps`), 1-step even descent, and 3-step descent for `n % 4 = 1`. |
| `CollatzLean.Cycles` | `{1, 2, 4}` invariance, global exclusion of 1-cycles and 2-cycles, uniqueness of `{1, 2, 4}` among positive 3-cycles, and `periodic_reaches_one_in_trivial_cycle`. |
| `CollatzLean.Diophantine` | Bohm–Sontacchi Diophantine identity (`bohm_sontacchi_identity`), universal cycle bound `3^o < 2^e` (`cycle_ratio_bound`), and `cycle_min_period_three`. |
| `CollatzLean.Steiner` | Shortcut embedding (`iterShortcut_embeds`), Steiner's rising/falling chains, 1-circuit equation, and infinite-family exclusions for `b = 1` and `a = 1`. |
| `CollatzLean.Parity` | Terras `2`-adic parity vectors (`parityVec`) and $2^k$-periodicity (`terras_parity_periodicity`, `parityVec_periodic`). |
| `CollatzLean.Blueprint` | Finite Pigeonhole Principle (`bounded_seq_repeats`) and Global Dichotomy Theorem (`collatz_iff_dichotomy`). |
| `CollatzLean.Bounded` | Pure kernel `decide` verification up to `1,000` (`drops_verified_1000`) and `5,000` (`collatz_verified_up_to_5000`, `no_nontrivial_cycle_up_to_5000`). |
| `CollatzLean.MGF` | Opposite-parity pairing, Terras Parity Bijection, exact binomial MGF (`mgf_shortcut_identity`), and Chernoff–Terras exponential tail decay (`chernoff_terras_exponential_decay`). |
| `CollatzLean.FunctionField` | Carry-free `𝔽₂[t]` polynomial arithmetic (`f2Add`), Frobenius doubling (`frobenius_rising_pow_two`), and unconditional `𝔽₂[t]` convergence (`poly_collatz_conjecture`). |
| `CollatzLean.LorenzCycle` | Rational branch actions, Universal Rational Lorenz Cycle theorem (`lorenz_rational_cycle_exists`), `integer_cycle_divisibility`, and 6-step ghost knot `5/7` (`ghost_lorenz_cycle`). |
| `CollatzLean.NegativeCycles` | Conjugacy between `3x + 1` on `ℤ_{<0}` and `3n - 1` on `ℕ_{≥1}`, reversed ratio `2^e < 3^o`, nontrivial cycles at `5` (period 5) and `17` (period 18), and non-termination (`five_never_reaches_one`, `seventeen_never_reaches_one`). |
| `CollatzLean.ConwayFractran` | Equivalence of FRACTRAN to generalized Collatz maps (`fractran_rule_depends_only_on_mod`), Minsky register-machine compilation, and exact multi-step simulation (`compileMinsky_simulates_steps`). |
| `CollatzLean.ModThreeMarkov` | Odd-to-odd `syracuseStep`, annihilation of `3ℤ`, Tao's `3^m` memory-loss theorem (`tao_two_adic_cylinder_determines_mod_three_pow`), `chi3` multiplicativity, and Dobrushin contraction `90 / 126 = 5 / 7 < 1` on `(ℤ/9ℤ)ˣ`. |
| `CollatzLean.LanglandsBridge` | Unifying `BorelMat` monoid & 1-cocycle law, functoriality (`wordToBorel_append`), Lorenz-knot eigenvector theorem (`lorenz_knot_is_borel_eigenvector`), lattice cycle equivalence, and mod-`3^m` eigenvalue annihilation. |
| `CollatzLean.CarryDynamics` | Exact carry perturbation `a + b = f2Add a b + 2 * f2And a b`, `collatzStep_eq_poly_plus_carry`, halving invariance of `popcount`, Kummer's binary carry law (`kummer_popcount_add_carries`), Syracuse carry balance, and `+1` trailing-ones avalanche vs. `-1` zero-avalanche trap. |
| `CollatzLean.CarryObstruction` | Zero-carry block decomposition (`popcount_add_mul_two_pow`), odd `s₂ ≤ 3` classification, uniform `≤ 9`-step escape, unconditional global exclusion of nontrivial cycles with `popcount ≤ 3` (`no_nontrivial_cycle_odd_popcount_le_three`), and `3n - 1` sharpness contrast (`minus_nontrivial_cycle_stays_popcount_le_three`). |
| `CollatzLean.PopcountFour` | Universal `k`-bit separation jump (`sparse_bits_jump_popcount`, jumping `k ↦ 2k-1` in 1 step), odd `s₂ = 4` classification, and global exclusion of nontrivial cycles staying within `popcount ≤ 4` (`no_nontrivial_cycle_odd_popcount_le_four`). |
| `CollatzLean.Sieve` | Algebraic Mod-32 descent sieve (28 symbolic residues + 4 shortcut-checked), `collatz_verified_up_to_100000`, and `nontrivial_cycle_all_ge_100001`. |
| `CollatzLean.EliahouBound` | Pure-integer `eliahou_cycle_sandwich` (`3^o < 2^e` and `2^e M^o ≤ (3M+1)^o`) and global minimum cycle period `nontrivial_cycle_min_period_2510` (`o ≥ 971`, `e ≥ 1,539`, `p ≥ 2,510`). |
| `CollatzLean.ResidueTree` | Reflected symbolic affine shortcut prover (`affineDrops_sound`) and `93.75%` stopping-time density modulo `1024` (`stopping_time_density_mod_1024`). |
| `CollatzLean.Sieve500kA` | Reflected Mod-1024 sieve covering `surv1024` for quotients `97 ≤ q < 293`. |
| `CollatzLean.Sieve500kB` | Reflected Mod-1024 sieve covering `surv1024` for quotients `293 ≤ q < 489`. |
| `CollatzLean.SternBrocotEliahou` | `collatz_verified_up_to_500000`, Bernoulli & Stern–Brocot convergent engine proving `p ≥ 4,229` (`nontrivial_cycle_min_period_4229`), and Steiner 1-circuit astronomical bound (`a ≥ 13,101`, `p ≥ 33,866`, `n ≥ 2^13101 - 1`). |
| `CollatzLean.MultiplierBarrier` | `5n + 1` guardrail preserving `+1` carry avalanches yet cycling at `13` and `17` (period `10`, `thirteen_never_reaches_one_5n1`, `seventeen_never_reaches_one_5n1`). |
| `CollatzLean.CycleCarryLaw` | Exact `addCarries n 1 = val2 (n + 1)`, cycle-averaged `∑ s₂(3x_i) + o = ∑ s₂(x_i) + e` (`syracuse_cycle_mul3_expansion_eq`), contiguous `1`-block zero-gain (`popcount_mul3_ones_block`), and `389 * o + 1 ≤ 665 * ∑ onesRuns` (`nontrivial_cycle_carry_and_runs_bound`). |
| `CollatzLean.BakerSteiner` | Conditional 1-circuit closure (`EffectiveBaker23 → NoNontrivialOneCircuitCycles`), Simons–de Weger `m`-circuit sandwich (`simons_de_weger_m_circuit_sandwich`), and unconditional 2-circuit bound (`a1 + a2 ≥ 13,000`, `p ≥ 33,605`). |
| `CollatzLean.TerrasDensity` | Unconditional formal proof of Terras's 1976 natural-density-1 stopping-time theorem (`terras_asymptotic_density_one`) and depth-16 binary `DropTree` certifying `63,422 / 65,536` (`96.77%`, `stopping_time_density_mod_65536`). |
| `CollatzLean.TwoAdicConjugacy` | Projective `ℤ₂` Bernstein–Lagarias shift conjugacy (`parityMap_left_inv`, `parityMap_right_inv`, `bernstein_lagarias_conjugacy`) + conditional `CarryLyapunov` global completion bridges (`lyapunov_500k_implies_collatz`, `lyapunov_implies_no_divergent_orbits`). |
| `CollatzLean.SimonsDeWeger` | Canonical `m`-circuit decomposition (`canonical_circuit_decomposition`), general `m`-circuit linear-form squeeze (`m_circuit_linear_form_squeeze`), unconditional `m ≤ 68` bound (`simons_de_weger_68_circuits_bound`: `A ≥ 11,801`, `S ≥ 18,705`, `p ≥ 30,506`), and conditional `EffectiveBaker23` `m`-circuit rise bound. |
| `CollatzLean.ClusterAutomaton` | Reflected Horner symbolic bit-cluster automaton (`certifyCluster`, `certifyCluster_sound`) proving global `popcount ≤ 5` and `popcount ≤ 6` cycle obstructions (`no_nontrivial_cycle_odd_popcount_le_five`, `no_nontrivial_cycle_odd_popcount_le_six`: every nontrivial cycle must hit `7 ≤ popcount`). |
| `CollatzLean.Mod27Contraction` | Infinite `3`-adic Lifting-the-Exponent theorem (`two_order_three_pow_lift`), `two_primitive_root_mod_27`, and exact Dobrushin `ℓ¹` Markov contraction `521,730 / 524,286 = 28,985 / 29,127 < 1` on `(ℤ/27ℤ)ˣ` (`dobrushin_contraction_mod_27`). |
| `CollatzLean.AdelicCycleBridge` | Continuous `2`-adic shortcut Bohm–Sontacchi equation (`two_adic_shortcut_bohm_sontacchi`), periodic-point bijection (`bernstein_lagarias_periodic_iff`), and exact `2`-adic shift reformulation (`no_nontrivial_cycles_iff_two_adic_shift`). |
| `CollatzLean.Sieve2MA` | Pruned binary `DropTree` Mod-65,536 quotient-range certifier (`checkSubtreeQRange_sound`) proving `16k+7`, `16k+11`, `32k+15` branches up to `2,097,152`. |
| `CollatzLean.Sieve2MB` | Depth-6 Mod-65,536 `DropTree` completion proving `collatz_verified_up_to_2097152` (`2^21`), `nontrivial_cycle_all_ge_2097153`, and `nontrivial_cycle_min_period_12824` (`o ≥ 4,961`, `e ≥ 7,863`, `p ≥ 12,824`). |
| `CollatzLean.Mod81Contraction` | General algebraic Dobrushin contraction (`dobrushin_exponential_decay`), `two_primitive_root_mod_81` (order `54`), `dobrushin_contraction_mod_81`, and `mod81_exponential_tv_decay` on `(ℤ/81ℤ)ˣ`. |
| `CollatzLean.LaurentSimonsDeWeger` | Sharpened `simons_de_weger_68_circuits_m2m_bound` (`A ≥ 15,601`, `S ≥ 24,727`, `p ≥ 40,328`), `EffectiveBaker23` `m ≤ 6` exclusion (`baker_implies_no_nontrivial_le_six_circuits`), and Rhin/Laurent–Mignotte–Nesterenko `EffectiveLaurent23` closure (`laurent_implies_no_nontrivial_one_circuit`, `laurent_m_circuit_odd_bound`). |
| `CollatzLean.PopcountSeven` | Reflected `popcount ≤ 7` cycle exclusion (`no_nontrivial_cycle_odd_popcount_le_seven`, forcing `8 ≤ popcount`), `5n + 1` contrast (`five_n_plus_one_cycles_stay_popcount_le_four`), and `adelic_cycle_synthesis`. |
| `CollatzLean.KorecSublinear` | Allouche–Korec tilted `(13, 11)` `24m`-step MGF (`tilted_mgf_24_decay`) and strictly sublinear contraction `(iterCollatz s n)^10 < n^9` (`n^0.9`) for asymptotic natural density `1` (`korec_sublinear_asymptotic_density_one`). |
| `CollatzLean.CircuitTelescoping` | Sharp `(3/2)` & `(27/17)` circuit telescoping (`m_circuit_sharp_telescoping`), `EffectiveBaker23` cycle closure for `1 ≤ m ≤ 9` (`baker_implies_no_nontrivial_le_nine_circuits`), and `EffectiveLaurent23` explicit finiteness for all `m ≥ 1` (`laurent_implies_finiteness_for_every_m`). |
| `CollatzLean.PopcountEight` | Reflected 10-branch Horner `popcount ≤ 8` cycle exclusion (`no_nontrivial_cycle_odd_popcount_le_eight`, forcing `9 ≤ popcount`). |
| `CollatzLean.StationaryMod3Pow` | Non-uniformity of Haar measure modulo `9`, exact integer left-eigenvectors `π_9` & `π_27` with projective compatibility (`stationary_projective_compat_27_to_9`), and exponential `ℓ¹` stationary convergence (`stationary_exponential_convergence`). |
| `CollatzLean.InverseTreeLyapunov` | Crandall–Applegate–Lagarias inverse Syracuse preimages (`invSyracuse_sound`, `invSyracuse_injective`, `invSyracuse_infinite_branches`, `crandall_one_step_family_reaches_one`) and `2^21` core completion (`lyapunov_2m_implies_collatz`, `drift_contraction_above_2m_implies_collatz`). |
| `CollatzLean.ArbitrarySublinear` | Universal Korec `log₄(3)` sublinear contraction (`universal_mgf_tilt_gap`, `korec_arbitrary_exponent_density_one`): for every `3^q < 4^p`, `(iterCollatz s n)^q < n^p` at density `1` (`n^{0.80}`, `n^{0.793}`). |
| `CollatzLean.HigherConvergents` | Higher convergents `(15601, 24727)`..`(111202, 176251)`: `simons_de_weger_91_circuits_bound` (`m ≤ 91, p ≥ 40,328`), `simons_de_weger_low_circuits_high_period` (`m ≤ 22 ⇒ p ≥ 205,078`), `steiner_one_circuit_high_bound` (`a ≥ 111,203, p ≥ 287,455`), and `EffectiveBaker23` `m ≤ 12` closure. |
| `CollatzLean.StationaryMod81` | Exact 54-state `(ℤ/81ℤ)ˣ` left-eigenvector `stationaryMod81` (mass `2^54 - 1`), `uniform_not_stationary_mod_27`/`_81`, projective compatibility `81 → 27 → 9`, and geometric `ℓ¹` stationary convergence (`mod81_converges_to_stationary`). |
| `CollatzLean.MultiplierRigidity` | Universal odd-multiplier phase transition: `q = 1` global convergence (`collatz_one_reaches_one`), general MGF (`mgf_mult_identity`), and density-1 expansion for every odd `q ≥ 5` (`supercritical_multiplier_expands_density_one`). |
| `CollatzLean.SyracuseHeightLyapunov` | Multi-step inverse Syracuse completeness (`collatz_iff_inverse_syracuse_surjective`), exact Arakelov carry-height sandwich (`syracuse_bitLen_carry_sandwich`, `carry_avalanche_ge_three_drops_bitLen`), and unified `master_nontrivial_cycle_obstructions`. |
| `CollatzLean.Sieve4MA` | Pruned binary `DropTree` Mod-65,536 quotient-range certifier covering `16k+7`, `16k+11`, `32k+15` across `q ∈ [32, 64)` (`[2^21, 2^22)`). |
| `CollatzLean.Sieve4MB` | Depth-6 Mod-65,536 `DropTree` completion proving `collatz_verified_up_to_4194304` (`2^22`), `nontrivial_cycle_all_ge_4194305`, `lyapunov_4m_implies_collatz`, and `nontrivial_cycle_min_period_19700` (`o ≥ 7,621`, `e ≥ 12,079`, `p ≥ 19,700`). |
| `CollatzLean.Convergent492k` | Convergents `(111202, 176251)` & `(190537, 301994)` at `M = 2^22`: `simons_de_weger_183_circuits_bound` (`m ≤ 183 ⇒ p ≥ 40,328`), `simons_de_weger_45_circuits_205k_bound` (`m ≤ 45 ⇒ p ≥ 205,078`), `simons_de_weger_15_circuits_492k_bound` (`m ≤ 15 ⇒ p ≥ 492,531`), Baker `m ≤ 13`, and Laurent `m ≤ 5` closure. |
| `CollatzLean.AdelicRationalCycle` | Odd-unit cancellation (`mulNat2Adic_odd_injective`), prefix uniqueness (`unique_two_adic_periodic_of_prefix`), and `two_adic_periodic_ofNat_iff_lorenz_integrality` equating `ℤ₂` periodicity to `(2^p - 3^o) * n = D`. |
| `CollatzLean.UniversalHaarShift` | Universal `3`-adic non-stationarity (`∀ k ≥ 2`): exact column-sum factorization `universal_mod3pow_colsum_formula`, exact `8 : 1` skew (`universal_mod3pow_eight_to_one_skew`), and `uniform_not_stationary_all_mod_three_pow`. |
| `CollatzLean.PopcountNineA` | Nibble-based reflected Horner bit-cluster certifier (`certifyFast9`, leaf fuel `300`) discharging `g1 = 1` and `g1 ≥ 3` branches for `popcount = 9` (`pop9_branch_g1_eq_1`, `pop9_branch_g1_ge_3`). |
| `CollatzLean.PopcountNineB` | Completion of `popcount ≤ 9` Horner automaton (`odd_popcount_le_nine_escapes_or_reaches_one`) proving every nontrivial cycle visits an odd integer with double-digit Hamming weight `10 ≤ popcount` (`no_nontrivial_cycle_odd_popcount_le_nine`). |
| `CollatzLean.DropTreeMod262144` | Depth-18 binary `DropTree` modulo `262,144` (`dropsMod262144`) certifying `254,649 / 262,144` (`97.14%`) stopping-time density with `7,495` survivors (`stopping_time_density_mod_262144`). |
| `CollatzLean.SuperConvergent166M` | Two-stage `64`-bit rational continued-fraction accelerator + `2^68` telescoping bootstrap (`m_circuit_bootstrap_two_pow_68`): `simons_de_weger_16_circuits_166m_bound` (`m ≤ 16 ⇒ A ≥ 64,497,107, S ≥ 102,225,496, p ≥ 166,722,603`), `steiner_one_circuit_166m_bound` (`n ≥ 2^64497107 - 1`), and both Baker & Laurent `m ≤ 16` closures. |
| `CollatzLean.AdelicCocycleHeight` | Adelic `(2, 3)` Borel cocycle coprimality (`collatzDrift_mod_three_ne_zero`, `cycle_never_visits_multiple_of_three`, `odd_cycle_drift_coprime_six`), multi-step Arakelov carry-height laws (`iterSyracuse_bitLen_carry_sandwich`, `carry_sum_gt_two_steps_drops_value`), and `master_phase18_cycle_obstructions`. |
| `CollatzLean.Sieve8MA` | Depth-18 binary `DropTree` Mod-262,144 quotient-range certifier (`fuel = 45`, `sFuel = 300`) proving `16k+7`, `16k+11`, `32k+15` over `q ∈ [16, 32)` (`[2^22, 2^23)`). |
| `CollatzLean.Sieve8MB` | Full `2^23 = 8,388,608` verification (`collatz_verified_up_to_8388608`), `nontrivial_cycle_all_ge_8388609`, `lyapunov_8m_implies_collatz`, and `nontrivial_cycle_min_period_26576` (`o ≥ 10,281`, `e ≥ 16,295`, `p ≥ 26,576`). |
| `CollatzLean.Convergent8M` | `2^23` convergent escalation: `simons_de_weger_375_circuits_bound` (`m ≤ 375 ⇒ p ≥ 40,328`), `simons_de_weger_91_circuits_205k_bound` (`m ≤ 91 ⇒ p ≥ 205,078`), `simons_de_weger_68_circuits_205k_bound` (`m ≤ 68 ⇒ p ≥ 205,078`), and `simons_de_weger_30_circuits_492k_bound` (`m ≤ 30 ⇒ p ≥ 492,531`). |
| `CollatzLean.SuperConvergent29T` | `128`-bit rational CF cascade `c[12]..c[25]` + polymorphic unimodular advance (`cf_unimodular_advance`) and `2^68` bootstrap: `simons_de_weger_17_circuits_29t_bound` (`m ≤ 17 ⇒ A ≥ 11,571,718,688,839, S ≥ 18,340,740,190,704, p ≥ 29,912,458,879,543`), `steiner_one_circuit_29t_bound`, and both Baker & Laurent `m ≤ 17` closures. |
| `CollatzLean.AdelicCarrySynthesis` | Adelic `3 ∤ shortcutDrift`, `lorenz_denominator_coprime_six`, `syracuse_cycle_runs_and_carries_8m_floor` (`≥ 6,014` runs, `≥ 20,562` carries), `uniform_carry_avalanche_8m_implies_collatz`, and `master_phase19_cycle_obstructions`. |
| `CollatzLean.StreamDropTree2M` | Single-pass streaming binary `DropTree` (`streamDrops`, `streamSurvCount`) certifying **`1,021,248 / 1,048,576` (`97.39%`)** mod `2^20` and **`2,050,541 / 2,097,152` (`97.78%`)** mod `2^21` (`46,611` survivors). |
| `CollatzLean.AffineTelescoping485` | Affine-sharpened `(485/306)` circuit telescoping (`one_circuit_sharp_485_306`, `m_circuit_affine_telescoping_485`), `x_min_pow2_floor_18` (`e = 6,810`), and **`525,000,000 ≤ x_min + 1`** at `m ≤ 18` (`x_min_floor_525m_at_18_circuits`). |
| `CollatzLean.SuperConvergentOctillion` | `256`-bit CF cascade `c[12]..c[51]` + `2^145` bootstrap (`m_circuit_bootstrap_18_two_pow_145`): **`m ≤ 18 ⇒ A ≥ 870,121,826,425,948,596,728,844,073`**, **`p ≥ 2,249,232,292,370,079,883,216,574,725`** (`> 2.249` octillion!), `steiner_one_circuit_octillion_bound`, and both Baker & Laurent **`m ≤ 18`** closures. |
| `CollatzLean.UniversalMod3PowMixing` | Universal `(ℤ/3^kℤ)ˣ` mixing for **all `k ≥ 2`**: primitive generator `two_pow_generates_units_mod_three_pow`, positivity `syracForwardWeight_pos_all_mod_three_pow`, Dobrushin contraction `universal_dobrushin_contraction_all_mod_three_pow`, and exponential TV decay (`universal_mod3pow_exponential_tv_decay`). |
| `CollatzLean.AdelicValuationBridge` | Cycle `2`-adic drift invariance **`val2 (collatzDrift p x) = val2 x`** & coprime-`6` splitting (`cycle_collatzDrift_val2_and_oddPart`), octillion `m ≤ 18` runs/carries floor (`≥ 5.08 × 10²⁶` runs, `≥ 1.74 × 10²⁷` carries), and `master_phase20_cycle_obstructions`. |

## Build & Run

```powershell
cd collatz_lean
lake build
lake exe collatzlean
```
