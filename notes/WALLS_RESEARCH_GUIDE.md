# Unified `(2, 3)` Walls Research Guide (`BiRadixCarrySystem` / v7)

> **Goal:** Keep the merged object generalized—not overfit to Collatz—by tackling **provable** and **open** `(2, 3)` walls together, closing standalone theorems where possible and recording every genuine obstruction as a universal Lean barrier (`B-35+`) in [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md).

---

## 1. Shared Core (`BiRadixCarrySystem` — Built & Certified at `2^28`; canonical single version since Phase 73)

Every wall below plugs into the object in [`BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean) (`biRadixCarrySystem_two_pow_28`; data layer `BiRadixState`; consequence theorem `nontrivial_cycle_profile`; audited by `cone_separates_all_four_foils` and `cone_audit_five_cases` in [`ConeKillSwitchAudit.lean`](../CollatzSynthesis/CollatzSynthesis/ConeKillSwitchAudit.lean) and synced against [`BarrierRegistry.lean`](../CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean); see [`Objects_List.md`](Objects_List.md)):

1. **Positive / Boundary Carry–Stokes Cone + Parametric Object #1:** [`BivariateCarryStokes.lean`](../CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean), [`SignedBivariateCarryStokes.lean`](../CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean) (`signed_bivariate_carry_stokes_identity`, `{0, 1}` digit positivity, `evalXNegOne` + south-boundary `n / 2^H = 1`), and [`GenAffineStep.lean`](../CollatzLean/GenAffineStep.lean) (`OverflowLaws q minus` parameterized by multiplier and `±1` sign).
2. **Unconditional `(2, 3)` Diophantine + Size Envelope Engine (Objects #2–#5, #7):** [`TwoLogMeasureSharp.lean`](../CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean) (`linear_form_kappa14_unconditional`, `scaledRhinForm23_kappa14` with `κ = 14`), [`CycleSUnitNonDegeneracy.lean`](../CollatzAnalytic/CollatzAnalytic/CycleSUnitNonDegeneracy.lean) (`valid_circuit_cycle_sunit_no_vanishing_subsum`), and Object #7 [`ExcursionEnvelopeObject.lean`](../CollatzLean/ExcursionEnvelopeObject.lean) (`ExcursionEnvelopeLaws`, `chain_succ_monomial_bound`, `cycle_start_envelope`, `excursionEnvelopeLaws_two_pow_28`).
3. **Size-Aware `(2, 3)` Carry Transducer (Objects #1, #6):** [`OverflowCarryTransducer.lean`](../CollatzLean/OverflowCarryTransducer.lean), [`OverflowTapeAncestorBridge.lean`](../CollatzLean/OverflowTapeAncestorBridge.lean) (`overflow_output_mod_three_pow_lock`), [`AdaptiveCarrySieve20.lean`](../CollatzLean/AdaptiveCarrySieve20.lean) (`adaptive_sieve20_density`), [`CycleMinimumSurvivor20.lean`](../CollatzLean/CycleMinimumSurvivor20.lean) (`cycle_min_mod_two_pow_20_unshielded`).

### Why Multi-Wall Testing Keeps `BiRadixCarrySystem` Generalized & Robust
- **Prevents Collatz overfitting (API discipline):** Requiring the same three engines to close independent problems (Walls 4–5) strips out `3n + 1`-only patches and keeps the `BiRadixCarrySystem` API reusable across iterations (`v7`, `v8+`).
- **Controlled factor ablation:** Each wall removes or perturbs one Collatz complication at a time (no `+1` branching in Walls 1, 5, 6; no orbit iteration in Walls 1, 4, 5; varied `(p, q, d)` in Wall 7), revealing which structural axiom (`ℕ` positivity, south-boundary normalization, `κ = 14`, or bounded extra halvings `e`) actually carries each theorem.
- **Cross-problem barrier inheritance:** Every Side B impossibility theorem (`B-30`–`B-34`, `B-35+`) permanently eliminates entire fragile mechanism classes across all future versions of the object—not just a single script.
- **Guaranteed standalone mathematical payoff:** Closing provable outside benchmarks yields reusable Lean 4 library theorems for number theorists and verification benchmarks even while Collatz remains open.

---

## 2. Master Scoreboard (3 Tested + 4 New Walls)

| Wall | Scope & Status | Verified Baseline & Barriers | Live Escape / v7 Target |
| :--- | :--- | :--- | :--- |
| **1. Erdős `2^H` in base 3** | Outside · Open (1979) | [`ErdosBase3MomentBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/ErdosBase3MomentBarrier.lean): **B-32** (boundary-blind), `14/18` mod 18 (`two_pow_base3_digit_two_of_mod_eighteen`), odd `H` via `X = -1` (`erdos_two_pow_odd_H_digit_two_via_stokes_neg_one`) | Uniform-in-`k` lifting over the `2^(k-1)` surviving classes mod `2·3^(k-1)` + south-boundary carry bounds (`H % 18 ∈ {0, 2, 4, 8}` or even-`H` lift). See [Wall 1](wall1_erdos_base23_stokes_20261129_110913.md). |
| **2. Galois Resultant & `{0, 1}` Cone** | Collatz · Open | [`GaloisResultantDivisibility.lean`](../CollatzAnalytic/CollatzAnalytic/GaloisResultantDivisibility.lean) (**B-30**), [`ScalePeelCompletenessBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/ScalePeelCompletenessBarrier.lean) (**B-33**), `no_nontrivial_cycles_le_twenty_nine_circuits` (`2^28`) → `no_nontrivial_cycles_le_thirty_four_circuits` (`m ≤ 34`, [`ExcursionCascade28Pairs.lean`](../CollatzLean/ExcursionCascade28Pairs.lean)) | Couple `{0, 1}` positivity (`binPoly`, `mixedBkCarryPoly`) with `valid_circuit_cycle_sunit_no_vanishing_subsum`; size/sign-lock alone holds for positive `ℚ` ghosts (lab); `m = 35` needs `AllPairs` at `K = 661`. See [Wall 2](wall2_galois_resultant_sunit_20261129_110913.md). |
| **3. Bidirectional `(2, 3)` Automaton** | Collatz · Open | `overflow_output_mod_three_pow_lock`, [`OverflowOutputSurjectivityBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/OverflowOutputSurjectivityBarrier.lean) (**B-31**), [`OverflowBoundedValuationBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/OverflowBoundedValuationBarrier.lean) (**B-34**) | **B-34** kills bounded-valuation `(e, output)` residue graphs too; live escape is archimedean repetition limits via `ExcursionEnvelopeLaws` + extending the shield by 1 step on `4,403 / 31,731` unshielded `W = 20` residues. See [Wall 3](wall3_bidirectional_23_automaton_20261129_110913.md). |
| **4. Effective Pillai `\|2^x - 3^y\| = c`** | Outside · **Closed (Phase 67)** | `linear_form_kappa14_unconditional` (`κ = 14`, zero assumptions) | Effective upper bound `max x y ≤ B(c)` for all `c ≥ 1` + complete small-`c` solver (starting with `c = 1`: Mihăilescu/Catalan `(2,1), (3,2)` via modular CRT). |
| **5. Senge–Straus / Stewart Growth** | Outside · **Baby case and `(2, 2)` case closed (Phase 67–68)** | [`Base3KummerBorrow.lean`](../CollatzLean/Base3KummerBorrow.lean), [`RadixCorrelationEnergy.lean`](../CollatzSynthesis/CollatzSynthesis/RadixCorrelationEnergy.lean), `TwoLogMeasureSharp.lean` | Finiteness of `{n \| popcount n ≤ B₂ ∧ base3Sum n ≤ B₃}` + explicit lower bound on `popcount n + base3Sum n` using `(2, 3)` `S`-unit separation. |
| **6. Mahler's `3/2` Problem (`Z`-numbers)** | Outside · Open (1968) | `BivariateCarryStokes.lean`, `OverflowCarryTransducer.lean` | Pure `(2, 3)` carry dynamics with **no `+1` term**: test bounded-window obstruction on `x ↦ (3/2)x mod 1` or certify a `B-35+` finite-horizon barrier. |
| **7. Parametric `(p, q, d)` Affine Family** | Generalization · Mixed | [`NegativeCycles.lean`](../CollatzLean/NegativeCycles.lean), [`MultiplierBarrier.lean`](../CollatzLean/MultiplierBarrier.lean), [`AdelicLieCrossRatio.lean`](../CollatzSynthesis/CollatzSynthesis/AdelicLieCrossRatio.lean), [`GenAffineStep.lean`](../CollatzLean/GenAffineStep.lean) (`OverflowLaws q minus`) | Extend `OverflowLaws q minus` (`±1` sign flag) to general odd `d`: auto-enforce 4-foil sensitivity + classify finite cycles for small odd `d`. |

### 2a. Outcomes of the Phase 67–68 pass (2026-11-29)

One exact lab and one Lean file per wall, all kernel-checked (zero `sorryAx`, zero `Lean.ofReduceBool`). Ledger rows `B-35`–`B-40` are in [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md).

| Wall | Result | Lean | Lab | What stays open |
| :--- | :--- | :--- | :--- | :--- |
| **1. Erdős `2^H`** | Side B, **B-38**: no predicate factoring through `2^H mod 3^k` at fixed `k` separates `{0, 2, 8}`; every `{0,1}` pattern with lowest trit `1` recurs at arbitrarily large even `H` | [`ErdosFixedDepthTritBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/ErdosFixedDepthTritBarrier.lean) (`erdos_fixed_depth_trit_barrier`, `erdos_window_predicate_blind`) | [`erdos_mod3k_even_H_lab.py`](../simulations/discovery/erdos_mod3k_even_H_lab.py) | Depth growing with `H` (couple the low window with the top trits), or a lifting lemma uniform in `k` |
| **2. `{0, 1}` cone / Galois** | Side B three times: **B-35** (non-negativity of the carry quotient is automatic), **B-36** (one cyclotomic factor of `D`, `d = 2`, is blind), **B-37** (bounded partial moduli are blind, pass set closed under concatenation); **B-42** (the `𝔽₂[X]` tilt of the step is sign-blind, so the perfectoid "prove it in the tilt" route fails the `+1`/`−1` foil); plus **B-40** (floor + any `κ` + rational size laws cannot give all `m`) | [`PolyConePositivityBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/PolyConePositivityBarrier.lean), [`CyclotomicWordCDivisibility.lean`](../CollatzAnalytic/CollatzAnalytic/CyclotomicWordCDivisibility.lean), [`ModularWordCValuationBarrier.lean`](../CollatzAnalytic/CollatzAnalytic/ModularWordCValuationBarrier.lean), [`KappaScalingMetaBarrier.lean`](../CollatzAnalytic/CollatzAnalytic/KappaScalingMetaBarrier.lean) | [`poly_cone_ghost_pole_lab.py`](../simulations/discovery/poly_cone_ghost_pole_lab.py), [`cyclotomic_wordC_divisibility_lab.py`](../simulations/discovery/cyclotomic_wordC_divisibility_lab.py), [`small_order_prime_power_wordC_lab.py`](../simulations/discovery/small_order_prime_power_wordC_lab.py), [`kappa_scaling_meta_barrier_lab.py`](../simulations/discovery/kappa_scaling_meta_barrier_lab.py) | Exact integrality `D ∣ wordC` word by word. Lab-only observation: no primitive word with `Φ_5 ∣ wordC` for `S ≤ 45` (neither barrier nor obstruction yet) |
| **3. Overflow automaton** | Side A: one-step overflow-drop shield certified for all 4,403 residues; unshielded classes mod `2^20` drop from 31,731 to 27,328. The lab shows 4,403 is the exact ceiling for a one-step shield at `W = 20` | [`OverflowDropShield20.lean`](../CollatzLean/OverflowDropShield20.lean) (`cycle_min_mod_two_pow_20_overflow_unshielded`, `overflow_drop_shield20_density`) | [`overflow_drop_shield_w20_lab.py`](../simulations/discovery/overflow_drop_shield_w20_lab.py) | Closed-walk repetition bound via `ExcursionEnvelopeLaws` (not attempted) |
| **4. Effective Pillai** | **Closed.** `max x y ≤ 2·⌊log₂ c⌋ + 376` for every `c ≥ 1` (Phase 69A; was `+ 640922`); complete solution lists for every `c ≤ 7` (`pillai_le_seven_classification`) | [`EffectivePillai23.lean`](../CollatzAnalytic/CollatzAnalytic/EffectivePillai23.lean) (`pillai_effective_max_le`, `pillai_one_classification`) | [`pillai_stewart_kappa14_lab.py`](../simulations/discovery/pillai_stewart_kappa14_lab.py) | Small-`c` solver below the bound (constant optimisation only) |
| **5. Senge–Straus / Stewart** | Baby case closed (`2^a + 2^b = 3^c + d` gap bound, `(2, 4)` foil). Next case **fully classified (Phase 69A):** `popcount n ≤ 2 ∧ base3Sum n ≤ 2 ↔ n ∈ {0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 36}` (`senge_straus_popcount_base3Sum_iff`; the earlier bound was `n ≤ 2^320765`) | [`SparseBase23DigitGap.lean`](../CollatzAnalytic/CollatzAnalytic/SparseBase23DigitGap.lean), [`SengeStrausTwoTwo.lean`](../CollatzAnalytic/CollatzAnalytic/SengeStrausTwoTwo.lean) (`sparse_two_term_gap_le`, `senge_straus_popcount_base3Sum_finite`) | [`pillai_stewart_kappa14_lab.py`](../simulations/discovery/pillai_stewart_kappa14_lab.py), [`senge_straus_22_lab.py`](../simulations/discovery/senge_straus_22_lab.py) | The ten-value list `{1, 2, 3, 4, 6, 9, 10, 12, 18, 36}` is lab-verified to exponent 400 but one residual shape is only bounded in Lean; general `(B₂, B₃)` induction |
| **6. Mahler `Z`-numbers** | Side B, **B-39**: no bounded horizon and no `⌊ξ⌋ mod 3^t` filter refutes `Z`-numbers. The guide's expected `mod 2^W` half is **false**: `⌊ξ⌋ ≡ 3 (mod 4)` dies at horizon 3 | [`MahlerFiniteHorizonBarrier.lean`](../CollatzSynthesis/CollatzSynthesis/MahlerFiniteHorizonBarrier.lean) (`no_finite_horizon_refutation`, `zHorizon_three_floor_mod_four`) | [`mahler_z_number_window_lab.py`](../simulations/discovery/mahler_z_number_window_lab.py) | The 2-adic parity itinerary of `g_k` with a horizon growing like `log ξ` (lab: `[1, 64)` is empty from `N = 26`) |
| **6. Mahler, 2-adic follow-up (Phase 70)** | Side A: itinerary law `g ↦ (3g + g mod 2)/2`, no two consecutive odd integer parts, at most `fib(W+2)` surviving classes mod `2^W`, no survivor of horizon `26` in `[1, 64)`. Side B, **B-41**: class filters at a fixed horizon cannot exclude large `ξ` | [`MahlerTwoAdicItinerary.lean`](../CollatzSynthesis/CollatzSynthesis/MahlerTwoAdicItinerary.lean) | [`mahler_2adic_itinerary_lab.py`](../simulations/discovery/mahler_2adic_itinerary_lab.py) | True count `≈ 1.55·(3/2)^W` and the longer forbidden words are lab-only; `ℝ` versions not written; horizon and modulus must grow with `ξ` |
| **6. Mahler, class count (Phase 71)** | Side A, all `W`: at most `3·(3/2)^W − 2` classes of `⌊ξ⌋ mod 2^W` survive horizon `W + 1` (was `fib(W+2)`); a real `Z`-number is determined by its integer part; fewer than `(9/2)·X^{log₂(3/2)}` `Z`-numbers lie below `X ≥ 1` (exponent `0.585…`). Side B: slope `5/2` breaks the count at `W = 4` | [`MahlerThreeHalvesCount.lean`](../CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) (`horizon_classes_card_le`, `zNumber_eq_of_floor_eq`, `zNumbers_below_two_pow`, `zNumbers_below_lt_rpow`) | [`mahler_32_count_lab.py`](../simulations/discovery/mahler_32_count_lab.py) | A density bound only: it excludes no single `ξ` (**B-41**). Leading constant `3` is not sharp (lab: about `1.55`); the exact count `N_W = F_0 + … + F_W` is lab-only |
| **7. Parametric `(p, q, d)`** | Harness extended to odd shift `d`; `d = ±1` recovered by `rfl`; scaling theorem and `+d` cycle equation; primitive cycles for `d = 5, 7, 13` | [`GenAffineStepOddD.lean`](../CollatzLean/GenAffineStepOddD.lean) (`oddShift_regression`, `overflowLawsD_one_iff`, `syracuse_cycle_scales`) | [`affine_odd_d_cycles_lab.py`](../simulations/discovery/affine_odd_d_cycles_lab.py) | `d = 13` satisfies the whole Object #1 law bundle (`overflowLawsD_three_plus_of_mod_twelve`) and still has primitive cycles; recorded as the fifth audit case in [`ConeKillSwitchAuditV8.lean`](../CollatzSynthesis/CollatzSynthesis/ConeKillSwitchAuditV8.lean) (`cone_audit_five_cases`: Object #1 blind, integrality `13 ∤ 211` breaks). Minus-sign cycle equation |

Collatz-side structural results from the same pass (all periods, all `m`): every nontrivial cycle has `x_max > 3·x_min` ([`UniformSpreadCycleExclusion.lean`](../CollatzAnalytic/CollatzAnalytic/UniformSpreadCycleExclusion.lean); a spread-form relative of the balanced-word exclusion, false on `3n - 1`), and no nontrivial cycle keeps `onesRuns ≤ 2` on every vertex ([`BoundedOnesRunsCycle.lean`](../CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsCycle.lean)). The constant 3 cannot be raised by word combinatorics: [`SturmianDiscrepancyCycles.lean`](../CollatzAnalytic/CollatzAnalytic/SturmianDiscrepancyCycles.lean) holds unbalanced ghosts with spread below `3 + 1/100`.

---

## 3. Concise Attack Guides

### Wall 1 — Erdős's `2^H` in Base 3 (Updated after Phase 65)
- **Why This Wall Strengthens `BiRadixCarrySystem`:** Isolates pure `(2, 3)` mixed-radix carry tension without `+1` branching; it already hardened the object by ruling out boundary-blind Stokes (`B-32`) and elevating the **south boundary + `X = -1`** into a core v7 primitive.
- **v7 Interface:** `evalXNegOne` Stokes identity + `base3Count2` + `mod 3^k` orbit tree on even `H ∈ 2ℕ` (remaining open residue classes mod 18 are `{0, 2, 4, 8}` or general even `H` since odd `H` is closed).
- **First Lab + Lean Milestone:** Run an exact `simulations/discovery/` sweep over `2^H mod 3^k` (`k ≤ 12`) to test which south-boundary `R_11 / D_11` Kummer invariants restrict the `2^(k-1)` surviving `{0, 1}`-trit classes; formalize any uniform-in-`k` carry-forcing lemma.
- **Barrier If Blocked:** Prove that fixed-depth `mod 3^k` `{0, 1}`-trit automata without archimedean top-digit clamping admit fake sequences matching density `(1/2)(2/3)^(k-1)`.
- **Foil Check:** Must preserve `H ∈ {0, 2, 8}` (`2^8 = 256`) and break under `(2, 4)`.

### Wall 2 — Galois Resultant & `{0, 1}` Positivity Cone (Updated after Phase 66: `m ≤ 34`, `B-30`, `B-33`)
- **Why This Wall Strengthens `BiRadixCarrySystem`:** Pruned unconstrained Galois-root and bare peel shortcuts (`B-30`, `B-33`), and Phase 66 (`sign_lock_cluster_gap_lab.py`) showed every word with `3^A < 2^S` has a positive `ℚ` solution passing all size laws—locking future iterations onto `{0, 1}` coefficient positivity + exact integrality (`D ∣ wordC`) alongside sign-locked `S`-units.
- **v7 Interface:** `valid_circuit_cycle_sunit_no_vanishing_subsum` + `cycle_min_mod_two_pow_20_unshielded` + `ExcursionEnvelopeLaws (2 ^ 28)` + nonnegativity of `mixedBkCarryPoly` (`GaloisCycleHeightBounds.lean`).
- **First Lab + Lean Milestone:** Stop searching for Galois/resultant shortcuts or generic size-only patterns; evaluate whether `{0, 1}` coefficient positivity + `S`-unit height sharpens lower bounds on `D = 2^S - 3^A`, or (if chasing `m ≥ 35`) note `m = 35` requires a new `AllPairs` certificate at `K = 661`.
- **Barrier If Blocked:** Formalize a `B-35+` barrier if any candidate height inequality is satisfied by negative-integer `3n+1` cycles (`-17`) or `ℤ[1/6]` positive ghosts (`ghostWord57`).
- **Foil Check:** Explicitly reject `ghostWord57` (`-5/7`), `3n - 1` (`5, 17`), and negative-cycle `-17` parity words.

### Wall 3 — Bidirectional `(2, 3)` Overflow Automaton (Updated after `B-31` & `B-34`)
- **Why This Wall Strengthens `BiRadixCarrySystem`:** Stress-tests the forward/backward transducer interface; `B-31` killed size-blind `(mod 2^W, mod 3^t)` pruning, and `B-34` (`overflow_bounded_valuation_residue_free`) showed even bounded-valuation `(e, output)` residue graphs are complete (`u ≥ U` realizes every `(e, r₁)`), forcing future versions onto archimedean repetition limits (`ExcursionEnvelopeLaws`) instead of local residue walks.
- **v7 Interface:** `overflow_carry_transfer` (`q_{r0} mod 3^t`) paired with `ExcursionEnvelopeLaws` cycle-repetition bounds and the Phase 66 lab finding that `4,403` of the `31,731` unshielded `W = 20` residues drop at the overflow step itself for every upper block.
- **First Lab + Lean Milestone:** Formalize the 1-step overflow-drop shield extension covering those `4,403` `W = 20` residues cleanly in `CollatzLean/`, and bound closed-walk repetitions `O(log R / |log(3^T / 2^S)|)` via `ExcursionEnvelopeLaws` rather than pruning single transitions.
- **Barrier If Blocked:** Any residual local residue-graph rule must pass CRT / `ℕ`-realizability triage and rule out `3n - 1` / `5n + 1` real cycles before Lean formalization.
- **Foil Check:** Must separate `3n + 1` from `3n - 1` (`5, 17`) and fail cleanly on `5n + 1`.

### Wall 4 — Effective Pillai for `(2, 3)`: `|2^x - 3^y| = c`
- **Why This Wall Strengthens `BiRadixCarrySystem`:** Pure acceptance test of the unconditional `κ = 14` Diophantine engine (`TwoLogMeasureSharp.lean`) with zero Collatz dynamics—proving the API closes a classical theorem end-to-end and refining constant/modular-descent ergonomics for all `(2, 3)` walls.
- **v7 Interface:** `linear_form_kappa14_unconditional` directly bounds `|x log 2 - y log 3| ≥ K⁻¹ · max(x, y)⁻¹⁴`.
- **First Lab + Lean Milestone:** Prove `pillai_effective_bound (c : ℕ) (hc : 1 ≤ c) : ∀ x y, |2^x - 3^y| = c → max x y ≤ ...` in `CollatzAnalytic/`, then verify `c = 1` (`2^x - 3^y = ±1 ⇒ (x, y) ∈ {(1,0),(2,1),(1,1),(3,2)}` via `mod 8` and `mod 9`) with a concrete `decide` check.
- **Barrier If Blocked:** None analytically—only constant optimization (resolved in Phase 69A: the constant is now `15·10^55`, so `max x y ≤ 2·⌊log₂ c⌋ + 376` and small `c` are enumerated directly in the kernel).
- **Foil Check:** Generalizes naturally to `|p^x - q^y| = c`, breaking cleanly when `p, q` are multiplicatively dependent (`(2, 4)`).

### Wall 5 — Senge–Straus / Stewart Joint Base-`(2, 3)` Digit-Sum Growth
- **Why This Wall Strengthens `BiRadixCarrySystem`:** Stress-tests the coupling between **Engine 1 (base-2/3 digit sums)** and **Engine 2 (`S`-unit separation + `κ = 14`)** without `+1` dynamics—forcing `CycleSUnitNonDegeneracy` to handle general sparse `(2, 3)` digit sums while blocking `B-26` vanishing subsums.
- **v7 Interface:** Represent a bounded-digit-sum integer `n` as two sparse `{2, 3}` `S`-unit sums (`∑ 2^{a_i} = ∑ d_j 3^{b_j}`, `d_j ∈ {1, 2}`), reuse non-vanishing subsum logic from `CycleSUnitNonDegeneracy.lean`, and bound gaps via `linear_form_kappa14_unconditional`.
- **First Lab + Lean Milestone:** Start with the **2-term + `k`-term** baby case (`2^a + 2^b = 3^c + d`, effective upper bound on gap `a - b` via `κ = 14`) before assembling full Stewart/Senge–Straus induction on `popcount n + base3Sum n`.
- **Barrier If Blocked:** Check whether naive `S`-unit formulations without split-scale ordering trigger `B-26`-style Corvaja–Zannier vanishing subsums (`2^k · 1 = 2^k`).
- **Foil Check:** Must fail on `(2, 4)` (`4^k` has `popcount = 1` and `base4Sum = 1` for all `k`).

### Wall 6 — Mahler's `3/2` Problem (`Z`-Numbers)
- **Why This Wall Strengthens `BiRadixCarrySystem`:** Controlled ablation of the `+1` shift inside real `(2, 3)` carry dynamics—verifying whether v7+ carry-cone invariants genuinely capture multiplicative `(2, 3)` carries rather than `+1` parity quirks, while guarding against finite-modulus blindness.
- **v7 Interface:** Frame the `3/2`-carry map `x_{k+1} = (3 x_k - c_k)/2` inside `BivariateCarryStokes.lean` (`(2, 3)` tiles with zero inhomogeneous `+1` shift, tracking fractional part vs integer carry tape).
- **First Lab + Lean Milestone:** Write a `simulations/discovery/` exact rational/Farkas LP probe checking bounded `mod 2^W × mod 3^t` invariants for `∃? ξ > 0, ∀ k, {(3/2)^k ξ} < 1/2`.
- **Barrier If Blocked:** Formalize a `B-35+` finite-modulus barrier showing every fixed-width `mod 2^W` or `mod 3^t` quotient misses `Z`-number non-existence (analogous to `B-13` / `B-31` / `B-34`).
- **Foil Check:** Compare against `(5/2)` (`< 1/2` density vs `> 1/2` expansion) and check `ℤ[1/6]` fractional ghosts.

### Wall 7 — Parametric `(p, q, d)` Affine Family (`3n + d`, `5n + 1`, Matthews)
- **Why This Wall Strengthens `BiRadixCarrySystem`:** Turns the four formal foils into an executable parameterized regression harness (`GenAffineStep.OverflowLaws q minus` + `ConeKillSwitchAudit`) so future versions (`v7`, `v8+`) cannot hardcode `3n + 1` or silently regress on sign (`d = -1`), slope (`q = 5`), or `ℤ[1/6]` ghost failures.
- **v7 Interface:** [`GenAffineStep.lean`](../CollatzLean/GenAffineStep.lean) already delivers `OverflowLaws (q : ℕ) (minus : Bool)` (`±1` sign flag); next step extends to general odd `d : ℤ` (`AffineCarrySystem p q d`).
- **First Lab + Lean Milestone:** Generalize `GenAffineStep.OverflowLaws` from `minus : Bool` (`±1`) to odd `d : ℤ`, then parameterize small-`m` circuit equations (`D = p^S - q^A`) via `linear_form_kappa14_unconditional` to classify finite cycle sets for `3n + 5` and `3n + 7`.
- **Barrier If Blocked:** Record where `d > 1` introduces genuine multiple cycles (testing anti-overfitting: a valid Collatz cycle argument *must* fail on `d = 5` or `d = -1`).
- **Foil Check:** This wall *is* the 4-foil regression harness generalized into a constructive family (`cone_separates_all_four_foils`).

---

## 4. Execution Order & Mandatory 4-Step Gate

1. **First (Quick Win Outside Collatz):** **Wall 4 (Effective Pillai)** — closes a classical standalone theorem end-to-end using `TwoLogMeasureSharp.lean`.
2. **Second (Shared `(2, 3)` Digit Core):** **Wall 5 (Senge–Straus baby case)** + **Wall 1** `mod 3^k` even-`H` south-boundary probe.
3. **Third (Dynamics & Anti-Overfitting):** **Wall 3** `ExcursionEnvelopeLaws` repetition limits & 4,403-residue shield extension + **Wall 6 (Mahler `3/2`)** + **Wall 7** odd-`d` extension of `GenAffineStep.OverflowLaws`.
4. **Fourth (Return to Collatz Cycles):** **Wall 2** `{0, 1}` positivity cone (`m ≥ 35` needs `K = 661` `AllPairs` or genuine integrality + positivity improvements beyond size bounds).

**Before writing Lean code on any wall:** (1) check [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md); (2) run the 4-foil test; (3) run **Side A (prove true)** and **Side B (find contradiction / disprove)** in parallel inside a loop-free Python/SymPy/LP lab (`simulations/discovery/`); (4) close in Lean (`rfl`/`decide` certificate + `∀ n : ℕ` soundness + `> 2^27` non-vacuity witness for Side A, or a universal `∀` Barrier Theorem + ledger row for Side B; zero `sorryAx`, zero `ofReduceBool`).

---

## 5. Safe Research Guardrails (Double-Sided Attack, Anti-Dilution & Closure)

### Double-Sided Attack Protocol (Prove True vs. Find Contradiction / Disprove)
Treat all Python, SymPy, and LP solver outputs (`feasible` or `infeasible`) strictly as **untrusted rumors** until kernel-verified in Lean:
- **Side A — Prove-True Side (Constructive / Anti–False-Positive):** Actively build the candidate certificate, lifting lemma, inequality, or potential to prove the target. Never accept floating-point slack or finite-seed sampling; close Side A only with an exact integer/rational `rfl`/`decide` certificate paired with a symbolic `∀ n : ℕ` soundness proof and an explicit `> 2^27` non-vacuity witness (zero `sorryAx`, zero `ofReduceBool`).
- **Side B — Find-Contradiction / Disprove Side (Adversarial / Anti–False-Negative):** Simultaneously red-team every ansatz by hunting counterexamples, Farkas dual rays, infinite fake families (e.g., `repunit3`, `preMersenneSeed`, `ghostWord57`), or modular surjectivity witnesses. Run CRT / `ℕ`-realizability triage on every apparent refutation:
  - *Phantom or `2`-adic ghost* (unrealizable on `ℕ` above threshold) → **refine the window or modulus** and feed the fix back to Side A instead of discarding the ansatz.
  - *Genuine `ℕ` contradiction* → formalize it immediately as a universal `∀` Lean **Barrier Theorem** (`B-35+`) directly on `iterSyracuse` / `iterCollatz` (or the target map) and append a row to [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) in the same turn.

### Role Split (Anti-Dilution)
- **Provable outside walls (Walls 4–5) are acceptance benchmarks:** `BiRadixCarrySystem` v7 must close them end-to-end using the shared `(2, 3)` core, without Collatz-specific patches.
- **Open outside walls (Walls 1 & 6) are time-boxed diagnostic probes:** Limit each pass to at most one exact lab plus either one Side A structural lemma or one Side B universal barrier (`B-35+`), so effort does not fragment across multiple open conjectures.
- **Wall 7 (`(p, q, d)`) stays lightweight:** Maintain it as an automated 4-foil regression harness, not a separate codebase.

### Hard Stop & Pivot Rules
- **Kill-Switch & Ledger Gate:** Abort immediately if a candidate duplicates an existing barrier in [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) or fails any of the 4 formal foils (`+1` vs `-1`, `ℕ` vs `ℤ[1/6]`, `3n + 1` vs `5n + 1`, density-`1`).
- **Compute Budget Cap:** Do not launch multi-hour kernel sieves (e.g., `2^29+` leaves) unless an exact solver first proves a structural step change rather than incremental brute-force bit grinding.

### Generalization & Repo Hygiene Discipline
- **Shared core first:** Place reusable lemmas in the shared `(2, 3)` engines and keep per-wall glue thin; preserve the 3-package boundary (`CollatzLean/` Mathlib-free, `CollatzAnalytic/`, `CollatzSynthesis/`), loop-free `simulations/` AST, zero local home-directory paths, and zero raw URLs outside [`../references.md`](../references.md).

<!-- APAF Bioinformatics | WALLS_RESEARCH_GUIDE.md | Approved | 2026-11-29 -->
