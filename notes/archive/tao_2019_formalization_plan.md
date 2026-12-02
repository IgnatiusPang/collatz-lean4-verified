# Execution Plan: End-to-End Formalization of Tao (2019) (`TaoAlmostBoundedOrbits`) on `main`

> **Primary Target:** `theorem tao_almost_bounded_orbits : TaoAlmostBoundedOrbits` — where `TaoAlmostBoundedOrbits` is defined in [`../CollatzSynthesis/CollatzSynthesis/LogarithmicDensity.lean`](../CollatzSynthesis/CollatzSynthesis/LogarithmicDensity.lean) (`∀ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, (logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N : ℝ) ≤ ε * (harmonic N : ℝ)`).
> **Reference Key:** `tao2019` in [`../references.md`](../references.md) (supersedes the earlier scoping note [`TAO_2019_SCOPING.md`](TAO_2019_SCOPING.md) following Phase 43's completion of [`../CollatzAnalytic/CollatzAnalytic/SyracuseFourierRecurrence.lean`](../CollatzAnalytic/CollatzAnalytic/SyracuseFourierRecurrence.lean)).
> **Scope Note (`B-06`):** By `tao_almost_bounded_blind_to_bounded_exceptions` and `cycle_orbit_hasNatAndLogDensityZero` in [`../CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean`](../CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean), `TaoAlmostBoundedOrbits` is a logarithmic-density-`1` theorem rather than pointwise `NoNontrivialCycles` or `NoDivergentOrbits`.

---

## 1. Existing Verified Infrastructure (~25–30% Already Formalized)

Do not re-prove any of the following foundations already verified across the three packages:

| Module | Already Formalized & Verified Components |
| :--- | :--- |
| [`../CollatzSynthesis/CollatzSynthesis/LogarithmicDensity.lean`](../CollatzSynthesis/CollatzSynthesis/LogarithmicDensity.lean) | `logWeight`, `abel_summation_logWeight`, `HasLogDensityZero`, `HasLogDensityOne`, `hasLogDensityOne_iff_compl_zero`, `natDensityOne_implies_logDensityOne`, `TaoAlmostBoundedOrbits`, `collatz_implies_tao_almost_bounded`. |
| [`../CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean`](../CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean) | **B-06:** `bounded_pred_hasLogDensityZero`, `cycle_orbit_hasNatAndLogDensityZero`, `tao_almost_bounded_blind_to_bounded_exceptions`. |
| [`../CollatzLean/ModThreeMarkov.lean`](../CollatzLean/ModThreeMarkov.lean) | `collatz_stats_periodic_two_pow`, `tao_memory_loss_mod_three_pow` (`(2^e * T^k(n)) % 3^m = C_k(n) % 3^m` once `m ≤ oddSteps k n`), `tao_two_adic_cylinder_determines_mod_three_pow`, `chi3`, `chi3_mul`. |
| [`../CollatzLean/UniversalMod3PowMixing.lean`](../CollatzLean/UniversalMod3PowMixing.lean) & [`../CollatzLean/UniversalHaarShift.lean`](../CollatzLean/UniversalHaarShift.lean) | All-`k ≥ 2` Dobrushin mixing on `(ℤ/3^kℤ)ˣ`; **B-14:** `uniform_not_stationary_all_mod_three_pow` (`8 : 1` pushforward skew between `2 mod 9` and `7 mod 9`). |
| [`../CollatzLean/KorecSublinear.lean`](../CollatzLean/KorecSublinear.lean) & [`../CollatzLean/ArbitrarySublinear.lean`](../CollatzLean/ArbitrarySublinear.lean) | Natural-density-`1` sublinear contraction (`n^{p/q}` for `p/q > log₄ 3`). |
| [`../CollatzAnalytic/CollatzAnalytic/SyracuseMeasure.lean`](../CollatzAnalytic/CollatzAnalytic/SyracuseMeasure.lean) | `syracOffset`, `syracOffset_cons`, `syracOffset_snoc`, `map_syracOffset`, `syracOffset_mod_three_ne_zero`, `geometric_even_mass` (`1/3`), `geometric_odd_mass` (`2/3`), `syrac_level_one_char_norm_sq` (`|χ₁|² = 1/3`). |
| [`../CollatzAnalytic/CollatzAnalytic/SyracuseFourierRecurrence.lean`](../CollatzAnalytic/CollatzAnalytic/SyracuseFourierRecurrence.lean) | `halfMod3Pow`, `totient3Pow`, `two_pow_totient3Pow`, `geomExpect`, `geomExpect_periodic_eq_finset`, `syracCharAt_succ_eq_finset`, `syracCharAt_succ_level_mul_three`, `syracChar_two_mul3_norm_sq` (`7/27`), `syracChar_two_primitive_trace` (`17/147`), `syracChar_two_nonzero_norm_sq_le` (`≤ 7/27`). |
| [`../CollatzSynthesis/CollatzSynthesis/SyracuseCharacterBridge.lean`](../CollatzSynthesis/CollatzSynthesis/SyracuseCharacterBridge.lean) | `(ℤ/3^kℤ)ˣ` additive character orthogonality (`addChar_zmod_orthogonality`), `ℓ¹ → ℓ^∞` bound (`norm_charPairingMod3Pow_le_l1NormInt`). |

---

## 2. Mandatory Kill-Switch & Technical Pitfall Calibration

Before authoring Lean modules, calibrate every intermediate lemma against [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) and [`.agents/skills/collatz-kill-switches/SKILL.md`](../.agents/skills/collatz-kill-switches/SKILL.md):

1. **Decisive Foil Is `5n + 1` (`B-02`), Not `3n - 1` (`B-01`):**
   - Finite cycles (`5, 17` for `3n - 1`) have logarithmic density `0`, so `3n - 1` still obeys the analog of `TaoAlmostBoundedOrbits`.
   - In contrast, **`5n + 1` (`log₂ 5 > 2`) flips the `Geom(1/2)` Syracuse drift from negative (`log₂ 3 - 2 < 0`) to positive (`log₂ 5 - 2 > 0`)**. Every concentration / contraction lemma in **M2** must depend explicitly on `3 < 4` (`log₂ 3 < 2`) and include an explicit check/witness showing failure for `q = 5`.
   - Multiplicative-dependence foils (`(2, 4)` / `(3, 9)`) must break the Fourier phase cancellation in **M5**.
2. **Respect `B-14` (Non-Stationarity of Uniform Haar on `(ℤ/3^kℤ)ˣ`):**
   - `uniform_not_stationary_all_mod_three_pow` proves uniform Haar on `(ℤ/3^kℤ)ˣ` is never stationary under Syracuse transfer (`8 : 1` skew). Do **not** formulate M3 or M5 assuming uniform stationarity; follow `tao2019` (§3–§4) using logarithmic scale averaging plus fine-scale total-variation stabilization to the true `Syrac(ℤ/3^Nℤ)` measure.
3. **Prove Super-Polynomial Decay `O_A(N^{-A})`, Not Naive Exponential Decay `(1 - c)^N`:**
   - For `syracCharAt N m ξ` over general nonzero `ξ ∈ ZMod (3^N)`, rare `3`-adic carry alignments prevent uniform exponential decay in `N` across all `ξ` simultaneously. Follow `tao2019` Theorem 6.1: prove **super-polynomial decay `|χ| ≤ C_A · N^{-A}`** (`A = 2` or `3` already suffices for finite `ZMod (3^N)` Plancherel / `L²`-to-`L¹` coset equidistribution!).

---

## 3. Six Modular Milestones & Target Files (`M1`–`M6`)

Preserve the 3-package separation (`CollatzLean/` Mathlib-free, `CollatzAnalytic/` Mathlib `v4.36.0`, `CollatzSynthesis/` top assembly):

| Milestone | Target Module | Status | Mathematical Scope (`tao2019` Sections) | Core Imports |
| :--- | :--- | :--- | :--- | :--- |
| **M1. Syracuse First-Passage & Log-Averaging Reduction** | `CollatzSynthesis/CollatzSynthesis/TaoLogAveragingReduction.lean` | ✅ Verified | `tao2019` §2–§3 (Props. 1.14 → 1.17): reduce `TaoAlmostBoundedOrbits` on `iterCollatz` to odd `iterSyracuse` first-passage below `x^c` (paired with `abel_summation_logWeight`); prove approximate shift-invariance of logarithmic averages under Syracuse pushforward modulo an explicit `SyracuseFirstPassageStabilization : Prop` interface. | `LogarithmicDensity`, `Stage5BarriersAndControl` |
| **M2. `Geom(1/2)` Concentration & `2^K` Cylinder Bridge** | `CollatzAnalytic/CollatzAnalytic/SyracuseGeomConcentration.lean` | ✅ Verified | `tao2019` §3 + `mazur-terras`: Chernoff / exponential-moment bounds on $A_m = \sum_{i=1}^m a_i$ around $2m$ (using $\log_2 3 < 2$, explicitly breaking at `5n + 1`); bridge finite `[X, 2X)` `mod 2^K` cylinder counts to i.i.d. `Geom(1/2)` law up to $O(X / 2^K)$ error. | `ModThreeMarkov`, `SyracuseMeasure` |
| **M3. Multi-Scale Entropy Decrement & Pigeonhole** | `CollatzAnalytic/CollatzAnalytic/TaoEntropyDecrement.lean` | ✅ Verified | `tao2019` §4 (Prop. 4.2): finite Shannon entropy $H(X \bmod 3^N)$ and chain rule on `ZMod (3^N)`; pigeonhole selection of a scale $N$ where `m`-step Syracuse evolution stabilizes fine `3`-adic conditional distributions without invoking uniform Haar (`B-14`). | `UniversalHaarShift`, `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog` |
| **M4. 2D Syracuse Triangle & Renewal Decomposition** | `CollatzAnalytic/CollatzAnalytic/TaoTriangleRenewal.lean` | ✅ Verified | `tao2019` §5 (Prop. 5.2): decompose the joint law of `(A_m, syracOffset h [a₁, …, a_m])` into independent renewal epochs / 2D Syracuse triangle slices isolating independent phase increments in `(ℤ × ZMod (3^N))`. | `SyracuseMeasure` (`syracOffset_cons`, `syracOffset_snoc`) |
| **M5. All-Level `ℤ/3^Nℤ` Fourier Decay (`|χ| ≤ C_A N^{-A}`)** | `CollatzAnalytic/CollatzAnalytic/SyracuseAllLevelFourierDecay.lean` | ✅ Verified | `tao2019` §6–§7 (Thm. 6.1 — **core analytic engine**): lift `syracChar_two_nonzero_norm_sq_le` (`≤ 7/27`) across `3`-adic levels as $\xi \cdot 2^{-A_j} \pmod{3^N}$ traverses non-`3`-divisible blocks; discharge super-polynomial decay `syracIterChar_superpoly_decay`. | `SyracuseFourierRecurrence`, `SyracuseCharacterBridge` |
| **M6. End-to-End Closure of `TaoAlmostBoundedOrbits`** | `CollatzSynthesis/CollatzSynthesis/TaoAlmostBoundedProof.lean` | ✅ Verified | Combine **M1–M5** with `tao_memory_loss_mod_three_pow` to prove unconditional `theorem tao_almost_bounded_orbits : TaoAlmostBoundedOrbits`; wire into `BiRadixCarrySystem.lean` paired explicitly with `B-06`. | `M1–M5`, `ModThreeMarkov` |

---

## 4. Recommended Execution Order & Verification Gates

1. **Pass 1 — Interface-First Skeleton (`M1` + `M2`):**
   - Define `SyracuseFineScaleTVBound : Prop` cleanly in **M1** and close `SyracuseFineScaleTVBound → TaoAlmostBoundedOrbits` first so the outer logarithmic-density plumbing is kernel-verified immediately.
   - Prove **M2** (`Geom(1/2)` concentration + `5n + 1` drift counterexample) with an explicit `> 2^27` non-vacuity witness.
2. **Pass 2 — Exact Discovery Lab Before Heavy Fourier Proofs (`M4` + `M5`):**
   - Write a loop-free Python/SymPy script `simulations/discovery/tao_fourier_level_decay_lab.py` (following [`.agents/skills/collatz-sympy-simulation/SKILL.md`](../.agents/skills/collatz-sympy-simulation/SKILL.md)) to inspect exact `|syracCharAt N m ξ|` decay constants across `N = 3, 4, 5` (`ℤ/27ℤ`, `ℤ/81ℤ`, `ℤ/243ℤ`) and identify worst-case `ξ` frequencies before writing the general-`N` induction in `SyracuseAllLevelFourierDecay.lean`.
3. **Pass 3 — Entropy & Final Closure (`M3` + `M6`):**
   - Complete `TaoEntropyDecrement.lean` (**M3**) and assemble unconditional `tao_almost_bounded_orbits` in `TaoAlmostBoundedProof.lean` (**M6**).
4. **Mandatory Build, Axiom & Hygiene Gates (After Every Milestone):**
   - Build `--offline` incrementally (never run `lake clean`, never pass `-j`):
     ```zsh
     (cd CollatzAnalytic && lake build --offline && lake env lean CollatzAnalytic.lean) | grep -E "sorryAx|ofReduceBool"
     (cd CollatzSynthesis && lake build --offline && lake env lean CollatzSynthesis.lean) | grep -E "sorryAx|ofReduceBool"
     ```
   - Wire all new modules and `#print axioms` checks into `CollatzAnalytic/CollatzAnalytic.lean` and `CollatzSynthesis/CollatzSynthesis.lean` (allowed axioms only: `[propext, Classical.choice, Quot.sound]`).
   - Run loop-free AST verification on any `simulations/discovery/*.py` helper script and run `python3 simulations/barriers/ledger_sync_check.py`.
   - Keep all external URLs solely in [`../references.md`](../references.md) and update [`COLLATZ_PLAN.md`](COLLATZ_PLAN.md) & [`../README.md`](../README.md) upon milestone completion.

<!-- APAF Bioinformatics | tao_2019_formalization_plan.md | Approved | 2026-11-30 -->
