# Collatz Barrier Ledger (`BARRIER_LEDGER.md`)

Permanent index of machine-checked no-go theorems, foils, and adversarial witnesses proved in this repository.

## How to Use This Ledger

1. **Check Before Exploring:** Before proposing or running an experiment, verify the target ansatz class is not already ruled out below.
2. **Trust Exact Quantifiers Only:** Read the exact Lean `∀` quantifiers of each barrier—do **not** over-generalize prose summaries into false negatives against stronger bases (e.g., a fixed-`8`-step linear 1-body barrier does *not* block variable-horizon `τ(n)` or 2-body gap kernels).
3. **Append Only `ℕ`/`ℚ`-Realized Lean Barriers:** Never record an unverified Python `"infeasible"` output or coarse-window phantom cycle. Every new row must name an explicit Lean theorem verified directly on `CollatzLean` dynamics plus its concrete witness.
4. **Regression Seed Bank:** Keep every concrete killer integer (`5`, `13`, `17`, `134238503`, etc.) in `notes/wall_climbing_lab.py` so future candidates fail fast in milliseconds.

---

## Canonical Machine-Checked Barriers

| ID | Ruled-Out Quantified Class | Killer Witness | Lean Theorem(s) & File | Minimum Escape Direction |
| :--- | :--- | :--- | :--- | :--- |
| **B-01** | `+1`-insensitive arguments (sign-blind drift, `2`-adic Haar, `(ℤ/3^Nℤ)^×` mixing) | `n = 5` (period `5`), `n = 17` (period `18`) under `3n - 1` | `minus_cycle_at_5`, `minus_cycle_at_17`, `minus_cycle_reversed_ratio_bound` (`CollatzLean/NegativeCycles.lean`) | Exploit `+1` trailing-`1` carry avalanches (`X = -1` / Eisenstein `(2 - X)`) |
| **B-02** | Pure `+1` carry-avalanche arguments ignoring `log₂ 3 < 2` contraction | `n = 13, 17` (period `10`) under `5n + 1` | `five_cycle_at_13`, `five_cycle_at_17`, `five_preserves_plus_one_avalanche` (`CollatzLean/MultiplierBarrier.lean`) | Couple `+1` carry dynamics with `3 < 4` archimedean contraction |
| **B-03** | Smooth/`{2,3,∞}`-only arguments blind to `p ≥ 5` poles, 2-step solvable `aff₁` Ratner heuristics, global `PGL₂` cross-ratios | Rational cycles with `p ≥ 5` poles (`-5/7`), `(1,2,5,8) ↦ (2,1,8,4)` | `s_int_inv_six_cycle_iff_integer_cycle`, `non_integer_lorenz_cycle_prime_ge_five_pole`, `aff1Bracket_derived_zero`, `shortcutStep_breaks_crossRatio` (`perfectoid_bridge/PerfectoidBridge/AdelicLieCrossRatio.lean`) | Enforce `ℕ` finiteness (`bitLength`) or prime-`p ≥ 5` divisibility of `2^S - 3^A` |
| **B-04** | Claiming `2`-adic Hausdorff dimension `< 1` (or `= 0`) rules out `ℕ` outliers | `ℕ ↪ ℤ_[2]` countable (`dimH = 0`) | `dimH_natRange_eq_zero`, `fractal_dimension_barrier` (`perfectoid_bridge/PerfectoidBridge/PerfectoidFractalDim.lean`) | Pair `2`-adic covers with Archimedean height or discrete cycle bounds |
| **B-05** | Arithmetic-blind residue-class piecewise affine halting (`FRACTRAN` / Minsky) | `loopFractran` (`5 ↔ 7`), `divergeFractran` (`5 * 2^k`) | `conway_fractran_nontrivial_loop_barrier`, `conway_fractran_divergent_orbit_barrier` (`perfectoid_bridge/PerfectoidBridge/Stage5BarriersAndControl.lean`) | Use exact `(3n + 1)/2^v` `S`-unit / binary carry identities |
| **B-06** | Upgrading bulk density-`1` (`HasNatDensityOne`, `HasLogDensityOne`, `TaoAlmostBoundedOrbits`) directly to pointwise `CollatzConjecture` | Any bounded exception set `Exc ⊆ [0, B]` or finite cycle (`density = 0`) | `bulk_density_one_blind_to_bounded_exceptions`, `tao_almost_bounded_blind_to_bounded_exceptions`, `cycle_orbit_hasNatAndLogDensityZero` (`perfectoid_bridge/PerfectoidBridge/Stage5BarriersAndControl.lean`) | Pointwise control-Lyapunov (`SyracuseControlLyapunovAbove`) or Diophantine resultant bounds |
| **B-07** | Fixed `8`-step decrease of `g(n) + α·popcount(n) + β·onesRuns(n)` above `2^27` (`∀ StrictMono g, ∀ α β : ℝ`) | `n = 134238503` (`iterSyracuse 8 134238503 = 215024129`, equal `popcount` and `onesRuns`) | `no_eight_step_linear_popcount_runs_lyapunov_above_134m` (`perfectoid_bridge/PerfectoidBridge/Stage6ExperimentalValidation.lean`) | State-dependent stopping horizon `τ(n) ≥ 1` (`SyracuseControlLyapunovAbove`) and/or 2-body inter-cluster gap kernels `K(g_i, l_i, l_{i+1})` |
| **B-08** | Bounded-cooldown heuristics assuming `a₁` rises + single `v₂` fall prevents `a₂` consecutive rises (`∀ a₁ a₂ ≥ 1, ∀ M`) | CRT family (`AllOddSteps a₁ n` $\to$ `1` even step $\to$ `AllOddSteps a₂`) | `two_circuit_crt_arbitrary_rises_single_fall` (`perfectoid_bridge/PerfectoidBridge/Stage6ExperimentalValidation.lean`) | Track full inter-cluster binary gap credit across collisions (`SyracuseLagAutomaton`) rather than local `v₂`-step memory |

<!-- APAF Bioinformatics | BARRIER_LEDGER.md | Approved | 2026-11-28 -->
