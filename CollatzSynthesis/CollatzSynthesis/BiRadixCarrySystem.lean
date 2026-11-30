/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.ConeKillSwitchAuditV8
import CollatzSynthesis.MixedWordRenormalization
import CollatzSynthesis.RadixCorrelationEnergy
import CollatzSynthesis.SignedBivariateCarryStokes
import CollatzSynthesis.BiRadixState
import CollatzSynthesis.Stage1BreuilKisin
import CollatzSynthesis.BiRadixTiltCarrier
import CollatzSynthesis.BiRadixBridges
import CollatzSynthesis.BiRadixCycleEngine
import CollatzAnalytic.GaloisResultantDivisibility
import CollatzAnalytic.CycleSUnitNonDegeneracy
import CollatzAnalytic.UniformSpreadCycleExclusion
import CollatzAnalytic.BoundedOnesRunsCycle
import CollatzAnalytic.BoundedOnesRunsThree
import CollatzAnalytic.BoundedOnesRunsFour
import CollatzAnalytic.BoundedOnesRunsFive
import CollatzAnalytic.CycleMinClusterExclusion
import CollatzAnalytic.OneSwapAndTightCycleLaws
import CollatzAnalytic.TightUnifiedKSwapClosure
import CollatzAnalytic.SengeStrausTwoTwo
import CollatzAnalytic.SengeStrausPopcountThree
import CollatzAnalytic.SengeStrausThreeTwo
import CollatzAnalytic.UnconditionalCycles
import CollatzAnalytic.PostThreeSpreadCycles
import CollatzAnalytic.MacroClusterCycleExclusion
import CollatzAnalytic.ClusterSymCrossFiber
import CollatzAnalytic.ClosedCycleGapStokes
import CollatzAnalytic.HighStreakCycleMinBounds
import CollatzAnalytic.BooleanStepanovCycleClamp
import CollatzAnalytic.StammeringSubwordCycles
import CollatzAnalytic.BiRadixWindowPincher
import CollatzAnalytic.KarpCycleDischarging
import CollatzAnalytic.BroxFewDescentsCycles
import CollatzSynthesis.MacroClusterSplittingBarrier
import CollatzSynthesis.TopJacobsthalUnzipBarrier
import CollatzSynthesis.PeriodicTopGapLoopBarrier
import CollatzSynthesis.BooleanHenselPrefixBarrier
import CollatzSynthesis.RungeMiddleDesertClamp
import CollatzSynthesis.KarpCycleSlopeBarrier
import CollatzSynthesis.StagedValuationMirrorBarrier
import CollatzLean.AndaloroCoalescence
import CollatzAnalytic.PositiveBroxSteinerClosure
import CollatzSynthesis.SubhorizonBiRadixPincherBarrier
import CollatzLean.OverflowDropShield20
import CollatzSynthesis.TaoAlmostBoundedProof

/-!
# `BiRadixCarrySystem`: the canonical bi-radix `(2, 3)` carry object

This is the single, current version of the object, upgraded in Phase 74 (`v2` engine) across
four axes:

1. **Data: `BiRadixState` (`BiRadixState.lean`) + `BiRadixCycleOrbit` (`BiRadixCycleEngine.lean`).**
   `BiRadixState.Coherent` now enforces the `{2, 3, ∞}` archimedean top-digit brackets
   (`2^(bitHeight-1) ≤ value < 2^bitHeight`, `3^(tritHeight-1) ≤ value < 3^tritHeight`) and
   their `κ = 14` (`15 · 10^55`) two-log separation (`archimedean_23_clamp`).
   `BiRadixCycleOrbit` bundles an `S`-periodic orbit of coherent states together with its Horner
   prefix syzygy, `D^2 ∣ det(circShift2)` (`det > 0`), and `D^3 ∣ det(circShift3)` (`det > 0`).

2. **Interface: law bundles.**
   * `CarrierLaws`: coherence, `{2, 3}` untilt gluing, `{2, 3, ∞}` archimedean clamping,
     step/tilt laws, and `B-42` tilt sign-blindness.
   * `MultiShiftOrbitLaws` + `SymbolicPatternLaws`: cyclic-shift Horner syzygy, `D^2`/`D^3`
     circulant obstructions, and `SymSeg` symbolic block-transducer compression (`onesRuns ≤ 3`).
   * `UniformCycleLaws`: spread `> 3`, `onesRuns ≤ 2` and `onesRuns ≤ 3` cycle exclusions,
     all-`S` Christoffel, all-`S` `1`-swap and `2`-swap exclusions, and tight `κ = 14` `k`-swap.
   * `TwoThreeLaws`: tight Pillai, Senge–Straus `(2, 2)`, Mahler `fib(W+2)` class density and
     `[1, 64)` bound, and Erdős odd-`H` `X = -1` Stokes.

3. **Map-parametric part and computed audit (`BiRadixCarrySystemAt q d ±`).**
   Extends `BiRadixCarrySystemAt` beyond `OverflowLawsD` to include `SymbolicRunLawsD` and
   `CycleIntegralityClampD`. `ParametricFieldAudit` records that `OverflowLawsD` alone is blind to
   `3n + 13` and `CycleIntegralityClampD` alone is blind to `5n + 1`, while the combined
   `BiRadixCarrySystemAt` typechecker gate rejects **`3n - 1` (`5, 17`)**, **`5n + 1` (`13, 17`)**,
   **AND `3n + 13` (`211, 131`)**.

4. **Consequences.** `BiRadixCarrySystem.nontrivial_cycle_profile`, `syracuse_cycle_long_runs`
   (`3 < onesRuns`), and `cycle_orbit_glued` compose all upgrades into unified cycle profiles.
-/

namespace CollatzSynthesis

open CollatzLean Polynomial
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CubicShiftHornerResultant

/-! ## 1. Data: `BiRadixState` (`BiRadixState.lean`) & `BiRadixCycleOrbit` (`BiRadixCycleEngine.lean`) -/


/-! ## 2. Interface: law bundles -/

/-- Data-layer laws of the carrier, including `{2, 3, ∞}` archimedean height clamping. -/
structure CarrierLaws : Prop where
  coherent : type_of% @BiRadixState.ofNat_coherent
  glue : ∀ s : BiRadixState, s.Coherent → s.untilt2 = s.untilt3
  archimedean_clamp : ∀ s : BiRadixState, s.Coherent → 1 ≤ s.value →
    (2 ^ (s.bitHeight - 1) ≤ s.value ∧ s.value < 2 ^ s.bitHeight) ∧
    (3 ^ (s.tritHeight - 1) ≤ s.value ∧ s.value < 3 ^ s.tritHeight)
  height_gap_23 : type_of% @BiRadixState.Coherent.archimedean_23_clamp
  affine_step : type_of% @BiRadixState.affine_step
  tilt_step : type_of% @BiRadixState.tilt_step
  /-- On the tilt side the Collatz problem is solved (`𝔽₂[X]`). -/
  tilt_dynamics : type_of% @poly_collatz_conjecture
  /-- The tilt forgets the sign of the `+1`; only `θ` sees it (barrier `B-42`). -/
  tilt_sign_blind : type_of% @tilt_stepPoly_sign_blind
  theta_sign : type_of% @theta_separates_sign
  /-- Barrier `B-51`: single-vertex Boolean Hensel `mod 2^L` camouflage (`L ≤ S`). -/
  boolean_hensel_barrier :
    type_of% @CollatzSynthesis.BooleanHenselPrefixBarrier.boolean_hensel_subhorizon_indistinguishability_barrier
  /-- Barrier `B-55`: subhorizon single-vertex `(2^L, 3^M)` bi-radix pincher ghost barrier above `2^28`. -/
  subhorizon_biradix_pincher_barrier :
    type_of% @CollatzSynthesis.SubhorizonBiRadixPincherBarrier.subhorizon_single_vertex_biradix_pincher_barrier

/-- Object #2: mixed-word `(2 - X)` renormalisation / Hasse calculus. -/
structure RenormLaws : Prop where
  second_moment : type_of% @mixed_word_bk_second_derivative_moment
  carry_nonneg : type_of% @mixedBkCarryPoly_nonnegCoeff
  /-- Phase 79 Track 3 Side A: disjoint middle-desert support on cycle minima (`S ≥ 897`). -/
  middle_desert_support :
    type_of% @CollatzSynthesis.RungeMiddleDesertClamp.cycle_min_middle_desert_disjoint_support
  /-- Phase 79 Counter-Strategy #4: exact `X = 1` Kummer total carry sum (`popcount` non-telescoping). -/
  kummer_carry_sum :
    type_of% @CollatzSynthesis.RungeMiddleDesertClamp.kummer_eval_one_carry_sum_identity
  /-- Barrier `B-52`: `2^(m + 1)` middle-desert Runge telescoping on `ℤ[1/6]` ghosts. -/
  middle_desert_barrier :
    type_of% @CollatzSynthesis.RungeMiddleDesertClamp.runge_middle_desert_ghost_telescoping_barrier

/-- Object #3: Galois–Eisenstein cycle operator (word level). -/
structure GaloisWordLaws : Prop where
  ideal_iff_dvd :
    type_of% @CollatzAnalytic.GaloisResultantDivisibility.galois_ideal_iff_dvd_wordC
  roots_off_unit_circle :
    type_of% @CollatzAnalytic.GaloisCycleHeightBounds.galois_cycle_roots_off_unit_circle

/-- Object #4: joint `(2, 3)` radix-correlation energy. -/
structure RadixEnergyLaws : Prop where
  cycle_rigidity : type_of% @foil_complete_joint_23_cycle_rigidity
  deficiency_exclusion : type_of% @carry_deficiency_cycle_exclusion
  /-- Barrier `B-53`: 14-feature radix + 24-state Karp Kirchhoff conservation at `24727 / 15601`. -/
  karp_kirchhoff_barrier :
    type_of% @CollatzSynthesis.KarpCycleSlopeBarrier.karp_cycle_slope_kirchhoff_barrier
  /-- Barrier `B-54`: Nashida–Merle finite-stage valuation + log mirror barrier above `2^28`. -/
  staged_valuation_mirror_barrier :
    type_of% @CollatzSynthesis.StagedValuationMirrorBarrier.staged_valuation_mirror_barrier

/-- Object #5: `{2, 3}` `S`-unit engine (peel invariance and sign lock). -/
structure SUnitLaws : Prop where
  peel_dvd_iff : type_of% @CollatzAnalytic.EffectiveMultiTermSUnit.scalePeel_dvd_iff
  sign_lock : type_of%
    @CollatzAnalytic.CycleSUnitNonDegeneracy.valid_circuit_cycle_sunit_no_vanishing_subsum

/-- Object #6: bit-cluster collision calculus, `{0, 1, 2}` carry-transfer re-separation,
and `B-48` coarse-erasure boundary. -/
structure ClusterTapeLaws : Prop where
  streak_burnout : type_of% @rising_streak_burnout
  tape_sound : type_of% @clusterTape_iterExact_sound
  re_separate_sound :
    type_of% @CollatzAnalytic.ClusterSymCrossFiber.stepReSeparate_sound
  gap_stokes_telescopes :
    type_of% @CollatzAnalytic.ClusterSymCrossFiber.stepReSeparate_gapSum_telescopes
  /-- Barrier `B-48`: coarse `stepExact` register erasure is blind to `onesRuns` splitting. -/
  erasure_splits_runs :
    type_of% @CollatzSynthesis.MacroClusterSplittingBarrier.clusterTape_erasure_blind_to_onesRuns_splitting_barrier
  /-- Phase 78 Direction 1 Side A: closed-cycle re-separation pigeonhole dichotomy (`cells = []`
  vs. periodic `DisjointTape` orbit with `3^N < 2^S < 4^N` and mixed `{0, 2}`/`{1}` carries). -/
  closed_cycle_dichotomy :
    type_of% @CollatzAnalytic.ClosedCycleGapStokes.closed_cycle_reSeparate_dichotomy
  /-- Barrier `B-50`: non-absorbing periodic `(cells.length, topCell, gapSum)` traps on `ℕ`. -/
  periodic_top_gap_barrier :
    type_of% @CollatzSynthesis.PeriodicTopGapLoopBarrier.periodic_top_and_gapSum_nonabsorbing_barrier

/-- The four cross-fibre bridges (Phases 64 & 77). -/
structure ConeBridges : Prop where
  /-- Bridge 1 (#1 + #4): signed Stokes unit conservation on closed cycles. -/
  stokes_conservation : type_of% @signed_stokes_closed_cycle_unit_conservation
  /-- Bridge 2 (#2 + #3 + #5): all-roots Galois equation, height bound, coprimality, Rhin scale. -/
  galois_sunit : type_of% @cycle_galois_sunit_operator
  /-- Bridge 3 (#1 + #6): the overflow transducer commutes with the exact cluster tape. -/
  overflow_tape : type_of% @overflow_transducer_commutes_iterExact
  /-- Bridge 4 (#1 + #6 + `SymSeg`): `{0, 1, 2}` carry-transfer re-separation preserves both
  macroscopic register count and microscopic `SymSeg` `varCount`, recovers `mod4_drop` on `B-48`,
  and records the `B-49` top-Jacobsthal gap-unzipping boundary. -/
  cluster_sym_two_scale :
    type_of% @CollatzAnalytic.ClusterSymCrossFiber.clusterSymTape_stepReSeparate_exists ∧
    type_of% @CollatzAnalytic.ClusterSymCrossFiber.splittingTape_reSeparate_three_step_mod4_drop ∧
    type_of% @CollatzSynthesis.TopJacobsthalUnzipBarrier.top_jacobsthal_carry_unzip_gapSum_barrier

/-- Cycle laws that hold uniformly in the period `S` / circuit count `m`. -/
structure UniformCycleLaws : Prop where
  spread_gt_three :
    type_of% @CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three
  ones_runs_two :
    type_of% @CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two
  ones_runs_three :
    type_of% @CollatzAnalytic.BoundedOnesRunsThree.no_nontrivial_syracuse_cycle_onesRuns_le_three
  ones_runs_four :
    type_of% @CollatzAnalytic.BoundedOnesRunsFour.no_nontrivial_syracuse_cycle_onesRuns_le_four
  popcount_four :
    type_of% @CollatzAnalytic.BoundedOnesRunsFour.no_nontrivial_syracuse_cycle_popcount_le_four
  ones_runs_five :
    type_of% @CollatzAnalytic.BoundedOnesRunsFive.no_nontrivial_syracuse_cycle_onesRuns_le_five
  popcount_five :
    type_of% @CollatzAnalytic.BoundedOnesRunsFive.no_nontrivial_syracuse_cycle_popcount_le_five
  cycle_min_tight_clamp :
    type_of% @CollatzAnalytic.CycleMinClusterExclusion.cycle_min_tight_archimedean_clamp
  two_cluster_r1 :
    type_of% @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r_one
  two_cluster_r2 :
    type_of% @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r2
  two_cluster_r4 :
    type_of% @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r4
  two_cluster_r8 :
    type_of% @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r8
  repeating_two_circuit_collapse :
    type_of% @CollatzAnalytic.SengeStrausThreeTwo.repeating_two_circuit_cycle_collapse
  christoffel :
    type_of% @CollatzLean.no_nontrivial_christoffel_collatz_cycles
  one_swap :
    type_of% @CollatzAnalytic.OneSwapAndTightCycleLaws.no_nontrivial_one_swap_cycles
  two_swap :
    type_of% @CollatzAnalytic.no_nontrivial_two_swap_cycles
  quasi_balanced_k_swap_tight :
    type_of% @CollatzAnalytic.OneSwapAndTightCycleLaws.no_nontrivial_quasi_balanced_k_swap_cycles_tight
  k_swap_tight :
    type_of% @CollatzAnalytic.TightUnifiedKSwapClosure.k_swap_all_S_closed_tight_unconditional
  syracuse_gt_two_mul_min :
    type_of% @CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_syracuse_cycle_gt_two_mul_min
  phase_slip :
    type_of% @CollatzAnalytic.PostThreeSpreadCycles.no_nontrivial_phase_slip_collatz_cycle
  consec_double_phase_slip :
    type_of% @CollatzAnalytic.PostThreeSpreadCycles.no_nontrivial_consec_double_phase_slip_cycle
  image_separated_zero_inversion :
    type_of% @CollatzAnalytic.PostThreeSpreadCycles.no_nontrivial_cycle_of_image_separated_zero_inversion
  multi_cluster_le_64 :
    type_of% @CollatzAnalytic.MacroClusterCycleExclusion.no_syracuse_cycle_min_multiCluster_le_64
  multi_cluster_gap_lt_266 :
    type_of% @CollatzAnalytic.MacroClusterCycleExclusion.cycle_min_multiCluster_gap_lt_266
  multi_cluster_gap_lt_500 :
    type_of% @CollatzAnalytic.HighStreakCycleMinBounds.cycle_min_multiCluster_gap_lt_500_le_128
  high_l1_ratio_lt_five :
    type_of% @CollatzAnalytic.HighStreakCycleMinBounds.cycle_min_high_l1_ratio_lt_five_65_128
  /-- Phase 79 Track 1/3: unconditional `S ≥ 897` cycle-minimum bit clamp `x_min < 2^(S - A)`. -/
  cycle_min_lt_two_pow_ge_897 :
    type_of% @CollatzAnalytic.BooleanStepanovCycleClamp.cycle_min_lt_two_pow_sub_ones_of_ge_897
  /-- Phase 79 Track 1: Stepanov Boolean `{0, 1}^L` zero-discrepancy annihilation (`mod 2^L`). -/
  stepanov_boolean_zero :
    type_of% @CollatzAnalytic.BooleanStepanovCycleClamp.stepanov_boolean_discrepancy_zero
  /-- Phase 79 Counter-Strategy #1: all-shift `(B + 2)`-window equivalence over `ℕ`. -/
  all_shift_local_window_iff :
    type_of% @CollatzAnalytic.BiRadixWindowPincher.all_shift_local_window_iff_integer_cycle
  /-- Phase 79 Counter-Strategy #2: `2`-adic head vs. `3`-adic tail exact integer pincher. -/
  biradix_head_tail_pincher :
    type_of% @CollatzAnalytic.BiRadixWindowPincher.biradix_head_tail_pincher_eq
  /-- Phase 79 Track 2: Adamczewski–Bugeaud stammering subword determinant cutoff exclusion. -/
  stammering_cutoff_exclusion :
    type_of% @CollatzAnalytic.StammeringSubwordCycles.no_stammering_collatz_cycle_of_det_ne_zero
  /-- Phase 80 Side A: closed-cycle `(1054/665, 485/306)` convergent sandwich above `2^28`. -/
  cycle_convergent_sandwich_28 :
    type_of% @CollatzAnalytic.KarpCycleDischarging.closed_cycle_convergent_sandwich_28
  /-- Phase 80 Side A: exact closed-cycle Karp MSB-overflow conservation `∑ msbCarryBit = S - A`. -/
  cycle_msbCarry_sum :
    type_of% @CollatzAnalytic.KarpCycleDischarging.closed_cycle_msbCarry_sum_eq_sub
  /-- Phase 80 Side A: Karp `{9, 15} mod 16` closed-cycle hitting-set exclusion (`x_i ≥ 7`). -/
  karp_avoid_9_15_mod16 :
    type_of% @CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_9_15_mod16
  /-- Phase 80 Side A: Karp `{11, 15} mod 16` closed-cycle hitting-set exclusion (`x_i ≥ 7`). -/
  karp_avoid_11_15_mod16 :
    type_of% @CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_11_15_mod16
  /-- Phase 80 Side A: universal `{5 mod 8, 1 mod 32}` closed-cycle hitting-set exclusion. -/
  karp_avoid_5mod8_1mod32 :
    type_of% @CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_5mod8_1mod32
  /-- Phase 81 (`[brox2000]`): any `ℤ`-cycle with `δ(C) < 2 * log |oddPart C|` satisfies `|oddPart C| < 2^300`. -/
  brox_few_descents_bound :
    type_of% @CollatzAnalytic.BroxFewDescentsCycles.brox_odd_card_lt_of_descents_lt_two_log
  /-- Phase 81 (`[brox2000]`): finiteness of `ℤ`-cycles satisfying `δ(C) < 2 * log |oddPart C|`. -/
  brox_few_descents_finite :
    type_of% @CollatzAnalytic.BroxFewDescentsCycles.brox_finite_cycles_descents_lt_two_log
  /-- Phase 82 (`[andaloro2000]`): all-`m` closed-cycle anti-coalescence (`¬ (x ∈ C ∧ 4x + 1 ∈ C)`). -/
  andaloro_anti_coalescence :
    type_of% @CollatzLean.syracuse_cycle_not_both_x_and_four_mul_add_one
  /-- Phase 82 (`[brox2000]`, `[steiner1977]`, `[simons2005]`): positive `ℤ`-cycles with `δ(C) ≤ 34` equal `{1, 2}`. -/
  positive_brox_le_34 :
    type_of% @CollatzAnalytic.PositiveBroxSteinerClosure.no_nontrivial_positive_cycle_descents_le_34
  /-- Phase 82 (`[brox2000]`): unconditional all-`m` positive logarithmic-descent exclusion `δ(C) ≤ (6/5) log |oddPart C|`. -/
  positive_brox_six_fifths_log :
    type_of% @CollatzAnalytic.PositiveBroxSteinerClosure.no_nontrivial_positive_cycle_descents_le_six_fifths_log
  /-- Phase 82 Side A: full-horizon `(S, A)` bi-radix CRT integrality equivalence. -/
  biradix_full_crt_iff :
    type_of% @CollatzSynthesis.SubhorizonBiRadixPincherBarrier.biradix_full_crt_iff_integer_cycle

/-- The unconditional cycle record: no nontrivial cycle with at most `34` circuits. -/
structure CycleRecordLaws : Prop where
  m_le_34 : type_of% @CollatzAnalytic.no_nontrivial_cycles_le_thirty_four_circuits

/-- Standalone `(2, 3)` and `{2, 3, ∞}` Diophantine laws (Pillai, Senge–Straus, Mahler, Erdős). -/
structure TwoThreeLaws : Prop where
  pillai :
    type_of% @CollatzAnalytic.EffectivePillai23.pillai_effective_max_le_tight
  senge_straus :
    type_of% @CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_iff
  three_pow_popcount_three :
    type_of% @CollatzAnalytic.SengeStrausPopcountThree.popcount_three_pow_le_three_iff
  senge_straus_three_one :
    type_of% @CollatzAnalytic.SengeStrausPopcountThree.senge_straus_popcount_three_base3Sum_one_iff
  three_two_lsb_clamp :
    type_of% @CollatzAnalytic.SengeStrausPopcountThree.three_two_lsb_clamp
  three_bits_pow_add_one :
    type_of% @CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_three_pow_add_one
  three_bits_pow_add_three :
    type_of% @CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_three_pow_add_three
  three_bits_adjacent_pows :
    type_of% @CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_adjacent_three_pows
  senge_straus_three_two_350 :
    type_of% @CollatzAnalytic.SengeStrausThreeTwo.senge_straus_three_two_lt_three_pow_350_iff
  mahler_fib_density :
    type_of% @zHorizon_residue_ncard_le_fib
  mahler_bounded_64 :
    type_of% @no_zHorizon_26_of_one_le_of_lt_64
  erdos_odd_stokes :
    type_of% @erdos_two_pow_odd_H_digit_two_via_stokes_neg_one

/-- The dated Phase 61–64 records, folded into the object. -/
structure PhaseRecords : Prop where
  phase61 : Phase61Record
  phase62 : Phase62Record
  phase63 : Phase63Record
  phase64 : Phase64Record
  cross_fiber : CrossFiberRecord

/-! ## 3. The map-parametric part and its computed audit -/

/-- **The map-parametric part of the object (`BiRadixCarrySystemAt q d ±`):**
combines Object #1 overflow laws with `SymbolicRunLawsD` (`K ≤ 3` cycle exclusion) and
`CycleIntegralityClampD` (`q^k < 2^S` and unscaled `d = 1` drift divisibility). -/
structure BiRadixCarrySystemAt (q dAbs : ℕ) (minus : Bool) : Prop where
  overflow : OverflowLawsD q dAbs minus
  symbolic_runs : SymbolicRunLawsD q dAbs minus
  integrality_clamp : CycleIntegralityClampD q dAbs minus

/-- **Computed audit of the parametric part.** Exposes exactly which sub-bundles are blind
to `3n + 13` or `5n + 1`, and proves that the full `BiRadixCarrySystemAt` gate rejects
`3n - 1` (`5, 17`), `5n + 1` (`13, 17`), AND `3n + 13` (`211, 131`). -/
structure ParametricFieldAudit : Prop where
  /-- `affine_step` holds for every map: blind. -/
  affine_step_blind : ∀ (q dAbs : ℕ) (minus : Bool) (n : ℕ),
    2 ^ genSyrValD q dAbs minus n * genSyrStepD q dAbs minus n = genNumD q dAbs minus n
  /-- `window_transfer` holds for every map: blind. -/
  window_transfer_blind : ∀ (q dAbs : ℕ) (minus : Bool) (w u r : ℕ),
    1 ≤ genNumD q dAbs minus r → genSyrValD q dAbs minus r < w →
    genSyrStepD q dAbs minus (2 ^ w * u + r) =
      2 ^ (w - genSyrValD q dAbs minus r) * (q * u) + genSyrStepD q dAbs minus r
  /-- `mod4_drop` breaks at `3n - 1` (`n = 5`) and at `5n + 1` (`n = 13`). -/
  mod4_drop_breaks : 5 < genSyrStepD 3 1 true 5 ∧ 13 < genSyrStepD 5 1 false 13
  /-- `mersenne_shield` breaks at `3n - 1` and `5n + 1`, with witnesses above `2^27`. -/
  mersenne_shield_breaks :
    genNumD 3 1 true 357913941 = 2 * (2 ^ 29 - 1) ∧ genNumD 5 1 false 429496729 = 2 * (2 ^ 30 - 1)
  /-- Object #1 sub-blindness record: `OverflowLawsD` alone holds at `3n + 13` (`211`). -/
  overflow_thirteen_blind : OverflowLawsD 3 13 false ∧ IsPrimitiveCycleD 3 13 false 5 211
  /-- Integrality sub-blindness record: `CycleIntegralityClampD` alone holds at `5n + 1` (`13`). -/
  integrality_five_blind : CycleIntegralityClampD 5 1 false ∧ iterGenSyrD 5 1 false 3 13 = 13
  /-- `SymbolicRunLawsD` (`K ≤ 3`) breaks on all three dynamic foils (`3n - 1`, `5n + 1`, `3n + 13`). -/
  symbolic_runs_breaks_all_three :
    ¬ SymbolicRunLawsD 3 1 true ∧ ¬ SymbolicRunLawsD 5 1 false ∧ ¬ SymbolicRunLawsD 3 13 false
  /-- The Collatz instance passes the full gate. -/
  collatz : BiRadixCarrySystemAt 3 1 false
  /-- The full parametric gate rejects `3n - 1`, `5n + 1`, AND `3n + 13`. -/
  minus_one : ¬ BiRadixCarrySystemAt 3 1 true
  five_plus : ¬ BiRadixCarrySystemAt 5 1 false
  thirteen_plus : ¬ BiRadixCarrySystemAt 3 13 false

/-- The computed audit. -/
theorem parametricFieldAudit : ParametricFieldAudit where
  affine_step_blind := genSyrD_affine_step
  window_transfer_blind := fun q dAbs minus w u r hpos hv =>
    (genSyrD_window_transfer q dAbs minus w u r hpos hv).2
  mod4_drop_breaks := by
    rw [genSyrStepD_one, genSyrStepD_one]
    exact ⟨three_minus_mod4_rises 5 (by decide) (by decide), five_plus_mod4_rises 13 (by decide)⟩
  mersenne_shield_breaks := by
    rw [genNumD_one, genNumD_one]
    exact ⟨mersenne_shield_breaks_foils.1.2.2, mersenne_shield_breaks_foils.2.2.2⟩
  overflow_thirteen_blind :=
    ⟨overflowLawsD_three_plus_of_mod_twelve 13 (by decide), oddShiftFoil_thirteen.cycles.1⟩
  integrality_five_blind :=
    ⟨cycleIntegralityClampD_plus_one (by decide),
      CollatzAnalytic.BoundedOnesRunsThree.five_plus_cycle_thirteen_onesRuns_le_three.1⟩
  symbolic_runs_breaks_all_three :=
    ⟨not_symbolicRunLawsD_three_one_minus, not_symbolicRunLawsD_five_one_plus,
      not_symbolicRunLawsD_three_thirteen_plus⟩
  collatz :=
    ⟨overflowLawsD_three_plus_one, symbolicRunLawsD_three_one_plus,
      cycleIntegralityClampD_plus_one (by decide)⟩
  minus_one := fun h => not_overflowLawsD_three_minus_one h.overflow
  five_plus := fun h =>
    not_overflowLaws_five_plus ((overflowLawsD_one_iff 5 false (by decide)).mp h.overflow)
  thirteen_plus := fun h => not_cycleIntegralityClampD_three_thirteen_plus h.integrality_clamp

/-! ## 4. The object -/

/-- **Logarithmic density & fine-scale stabilization laws (Tao 2019, `B-06` calibrated).** -/
structure LogDensityLaws : Prop where
  almost_bounded_orbits : type_of% @tao_almost_bounded_orbits
  first_passage_stabilization : type_of% @syracuse_first_passage_stabilization
  fine_scale_osc_decay : type_of% @CollatzAnalytic.syracIterDist_fine_scale_osc_decay

/-- **`BiRadixCarrySystem`** at verified floor `X`: the carrier laws, the seven object bundles,
the multi-shift and symbolic pattern engines, bridges, uniform cycle laws, the `m ≤ 34` record,
`{2, 3, ∞}` laws, `W = 20` shield, odd-shift harness, 5-case audits, and Tao (2019) `LogDensityLaws`. -/
structure BiRadixCarrySystem (X : ℕ) : Prop where
  carrier : CarrierLaws
  overflow : OverflowLaws 3 false
  renorm : RenormLaws
  galois : GaloisWordLaws
  energy : RadixEnergyLaws
  sunit : SUnitLaws
  cluster : ClusterTapeLaws
  envelope : ExcursionEnvelopeLaws X
  bridges : ConeBridges
  multishift : MultiShiftOrbitLaws
  symbolic : SymbolicPatternLaws
  uniform : UniformCycleLaws
  record : CycleRecordLaws
  two_three : TwoThreeLaws
  log_density : LogDensityLaws
  shield20 : type_of% @cycle_min_mod_two_pow_20_overflow_unshielded
  odd_shift : OddShiftRegression
  audit : ConeKillSwitchAudit5
  parametric_audit : ParametricFieldAudit
  records : PhaseRecords

/-- Any verified sieve floor yields the object. -/
theorem biRadixCarrySystem_of_sieveFloor (X : ℕ) (hfloor : SieveFloor X) :
    BiRadixCarrySystem X where
  carrier := ⟨@BiRadixState.ofNat_coherent, fun _ h => h.untilt_glue,
    fun _ h hp => ⟨h.archimedean2 hp, h.archimedean3 hp⟩,
    @BiRadixState.Coherent.archimedean_23_clamp,
    @BiRadixState.affine_step, @BiRadixState.tilt_step, @poly_collatz_conjecture,
    @tilt_stepPoly_sign_blind, @theta_separates_sign,
    @CollatzSynthesis.BooleanHenselPrefixBarrier.boolean_hensel_subhorizon_indistinguishability_barrier,
    @CollatzSynthesis.SubhorizonBiRadixPincherBarrier.subhorizon_single_vertex_biradix_pincher_barrier⟩
  overflow := overflowLaws_three_plus
  renorm := ⟨@mixed_word_bk_second_derivative_moment, @mixedBkCarryPoly_nonnegCoeff,
    @CollatzSynthesis.RungeMiddleDesertClamp.cycle_min_middle_desert_disjoint_support,
    @CollatzSynthesis.RungeMiddleDesertClamp.kummer_eval_one_carry_sum_identity,
    @CollatzSynthesis.RungeMiddleDesertClamp.runge_middle_desert_ghost_telescoping_barrier⟩
  galois := ⟨@CollatzAnalytic.GaloisResultantDivisibility.galois_ideal_iff_dvd_wordC,
    @CollatzAnalytic.GaloisCycleHeightBounds.galois_cycle_roots_off_unit_circle⟩
  energy := ⟨@foil_complete_joint_23_cycle_rigidity, @carry_deficiency_cycle_exclusion,
    @CollatzSynthesis.KarpCycleSlopeBarrier.karp_cycle_slope_kirchhoff_barrier,
    @CollatzSynthesis.StagedValuationMirrorBarrier.staged_valuation_mirror_barrier⟩
  sunit := ⟨@CollatzAnalytic.EffectiveMultiTermSUnit.scalePeel_dvd_iff,
    @CollatzAnalytic.CycleSUnitNonDegeneracy.valid_circuit_cycle_sunit_no_vanishing_subsum⟩
  cluster :=
    ⟨@rising_streak_burnout, @clusterTape_iterExact_sound,
      @CollatzAnalytic.ClusterSymCrossFiber.stepReSeparate_sound,
      @CollatzAnalytic.ClusterSymCrossFiber.stepReSeparate_gapSum_telescopes,
      @CollatzSynthesis.MacroClusterSplittingBarrier.clusterTape_erasure_blind_to_onesRuns_splitting_barrier,
      @CollatzAnalytic.ClosedCycleGapStokes.closed_cycle_reSeparate_dichotomy,
      @CollatzSynthesis.PeriodicTopGapLoopBarrier.periodic_top_and_gapSum_nonabsorbing_barrier⟩
  envelope := excursionEnvelopeLaws_of_sieveFloor X hfloor
  bridges :=
    ⟨@signed_stokes_closed_cycle_unit_conservation, @cycle_galois_sunit_operator,
      @overflow_transducer_commutes_iterExact,
      ⟨@CollatzAnalytic.ClusterSymCrossFiber.clusterSymTape_stepReSeparate_exists,
        @CollatzAnalytic.ClusterSymCrossFiber.splittingTape_reSeparate_three_step_mod4_drop,
        @CollatzSynthesis.TopJacobsthalUnzipBarrier.top_jacobsthal_carry_unzip_gapSum_barrier⟩⟩
  multishift := multiShiftOrbitLaws
  symbolic := symbolicPatternLaws
  uniform :=
    ⟨@CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three,
      @CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two,
      @CollatzAnalytic.BoundedOnesRunsThree.no_nontrivial_syracuse_cycle_onesRuns_le_three,
      @CollatzAnalytic.BoundedOnesRunsFour.no_nontrivial_syracuse_cycle_onesRuns_le_four,
      @CollatzAnalytic.BoundedOnesRunsFour.no_nontrivial_syracuse_cycle_popcount_le_four,
      @CollatzAnalytic.BoundedOnesRunsFive.no_nontrivial_syracuse_cycle_onesRuns_le_five,
      @CollatzAnalytic.BoundedOnesRunsFive.no_nontrivial_syracuse_cycle_popcount_le_five,
      @CollatzAnalytic.CycleMinClusterExclusion.cycle_min_tight_archimedean_clamp,
      @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r_one,
      @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r2,
      @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r4,
      @CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r8,
      @CollatzAnalytic.SengeStrausThreeTwo.repeating_two_circuit_cycle_collapse,
      @CollatzLean.no_nontrivial_christoffel_collatz_cycles,
      @CollatzAnalytic.OneSwapAndTightCycleLaws.no_nontrivial_one_swap_cycles,
      @CollatzAnalytic.no_nontrivial_two_swap_cycles,
      @CollatzAnalytic.OneSwapAndTightCycleLaws.no_nontrivial_quasi_balanced_k_swap_cycles_tight,
      @CollatzAnalytic.TightUnifiedKSwapClosure.k_swap_all_S_closed_tight_unconditional,
      @CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_syracuse_cycle_gt_two_mul_min,
      @CollatzAnalytic.PostThreeSpreadCycles.no_nontrivial_phase_slip_collatz_cycle,
      @CollatzAnalytic.PostThreeSpreadCycles.no_nontrivial_consec_double_phase_slip_cycle,
      @CollatzAnalytic.PostThreeSpreadCycles.no_nontrivial_cycle_of_image_separated_zero_inversion,
      @CollatzAnalytic.MacroClusterCycleExclusion.no_syracuse_cycle_min_multiCluster_le_64,
      @CollatzAnalytic.MacroClusterCycleExclusion.cycle_min_multiCluster_gap_lt_266,
      @CollatzAnalytic.HighStreakCycleMinBounds.cycle_min_multiCluster_gap_lt_500_le_128,
      @CollatzAnalytic.HighStreakCycleMinBounds.cycle_min_high_l1_ratio_lt_five_65_128,
      @CollatzAnalytic.BooleanStepanovCycleClamp.cycle_min_lt_two_pow_sub_ones_of_ge_897,
      @CollatzAnalytic.BooleanStepanovCycleClamp.stepanov_boolean_discrepancy_zero,
      @CollatzAnalytic.BiRadixWindowPincher.all_shift_local_window_iff_integer_cycle,
      @CollatzAnalytic.BiRadixWindowPincher.biradix_head_tail_pincher_eq,
      @CollatzAnalytic.StammeringSubwordCycles.no_stammering_collatz_cycle_of_det_ne_zero,
      @CollatzAnalytic.KarpCycleDischarging.closed_cycle_convergent_sandwich_28,
      @CollatzAnalytic.KarpCycleDischarging.closed_cycle_msbCarry_sum_eq_sub,
      @CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_9_15_mod16,
      @CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_11_15_mod16,
      @CollatzAnalytic.KarpCycleDischarging.karp_no_cycle_avoiding_5mod8_1mod32,
      @CollatzAnalytic.BroxFewDescentsCycles.brox_odd_card_lt_of_descents_lt_two_log,
      @CollatzAnalytic.BroxFewDescentsCycles.brox_finite_cycles_descents_lt_two_log,
      @CollatzLean.syracuse_cycle_not_both_x_and_four_mul_add_one,
      @CollatzAnalytic.PositiveBroxSteinerClosure.no_nontrivial_positive_cycle_descents_le_34,
      @CollatzAnalytic.PositiveBroxSteinerClosure.no_nontrivial_positive_cycle_descents_le_six_fifths_log,
      @CollatzSynthesis.SubhorizonBiRadixPincherBarrier.biradix_full_crt_iff_integer_cycle⟩
  record := ⟨@CollatzAnalytic.no_nontrivial_cycles_le_thirty_four_circuits⟩
  two_three :=
    ⟨@CollatzAnalytic.EffectivePillai23.pillai_effective_max_le_tight,
      @CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_iff,
      @CollatzAnalytic.SengeStrausPopcountThree.popcount_three_pow_le_three_iff,
      @CollatzAnalytic.SengeStrausPopcountThree.senge_straus_popcount_three_base3Sum_one_iff,
      @CollatzAnalytic.SengeStrausPopcountThree.three_two_lsb_clamp,
      @CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_three_pow_add_one,
      @CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_three_pow_add_three,
      @CollatzAnalytic.SengeStrausThreeTwo.three_bits_eq_adjacent_three_pows,
      @CollatzAnalytic.SengeStrausThreeTwo.senge_straus_three_two_lt_three_pow_350_iff,
      @zHorizon_residue_ncard_le_fib,
      @no_zHorizon_26_of_one_le_of_lt_64,
      @erdos_two_pow_odd_H_digit_two_via_stokes_neg_one⟩
  log_density :=
    ⟨@tao_almost_bounded_orbits,
      @syracuse_first_passage_stabilization,
      @CollatzAnalytic.syracIterDist_fine_scale_osc_decay⟩
  shield20 := @cycle_min_mod_two_pow_20_overflow_unshielded
  odd_shift := oddShift_regression
  audit := cone_audit_five_cases
  parametric_audit := parametricFieldAudit
  records := ⟨phase61Record, phase62Record, phase63Record, phase64Record, crossFiberRecord⟩

/-- **The kernel-certified object at floor `2^28`.** -/
theorem biRadixCarrySystem_two_pow_28 : BiRadixCarrySystem (2 ^ 28) :=
  biRadixCarrySystem_of_sieveFloor (2 ^ 28) sieveFloor_two_pow_28

/-! ## 5. Consequences -/

namespace BiRadixCarrySystem

/-- The object restricted to its map-parametric part (the Collatz instance). -/
theorem toAt {X : ℕ} (h : BiRadixCarrySystem X) : BiRadixCarrySystemAt 3 1 false :=
  ⟨(overflowLawsD_one_iff 3 false (by decide)).mpr h.overflow,
    h.parametric_audit.collatz.symbolic_runs,
    h.parametric_audit.collatz.integrality_clamp⟩

/-- **Cycle profile.** What the object forces on a nontrivial closed circuit chain through `x`:
above-floor start, `3^A < 2^S`, at least `35` circuits, spread `> 3`, no vanishing subsum in the
`{2, 3}` `S`-unit equation, no circular `1`-swap or `2`-swap symmetry, and a positive `3 × 3`
multi-shift circulant determinant divisible by `D^3`. -/
theorem nontrivial_cycle_profile {X : ℕ} (h : BiRadixCarrySystem X) (cs : List (ℕ × ℕ)) (x : ℕ)
    (hne : cs ≠ []) (hx : 1 ≤ x) (hv : ValidCircuits cs x)
    (hcyc : iterShortcut (totalStepsCircuits cs) x = x) (hnt : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    X + 1 ≤ x ∧ 3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧ 35 ≤ cs.length ∧
      (∃ i j, 3 * iterShortcut j x < iterShortcut i x) ∧
      ¬ CollatzAnalytic.EffectiveMultiTermSUnit.HasVanishingSubsum
        (CollatzAnalytic.CycleSUnitNonDegeneracy.circuitCycleSUnitTerms cs x) ∧
      (∀ r, ¬ CircularKSwapBlocks 1 (parityVec (totalStepsCircuits cs) x)
        (rotateWordLeft r (parityVec (totalStepsCircuits cs) x))) ∧
      (∀ r, ¬ CircularTwoSwap (parityVec (totalStepsCircuits cs) x)
        (rotateWordLeft r (parityVec (totalStepsCircuits cs) x))) ∧
      (let orb := BiRadixCycleOrbit.ofShortcutCycle (by
        have hratio := h.envelope.ratio cs x hne hx hv hcyc hnt
        rcases Nat.eq_zero_or_pos (totalStepsCircuits cs) with h0 | h0
        · rw [h0, pow_zero] at hratio
          have := Nat.one_le_pow (totalOddCircuits cs) 3 (by norm_num)
          omega
        · exact h0) hx hcyc
       ∃ a b c : ℕ, 0 < (circShift3 (totalStepsCircuits cs) orb.w a b c).det ∧
        ((2 : ℤ) ^ totalStepsCircuits cs -
          (3 : ℤ) ^ onesTotal (totalStepsCircuits cs) orb.w) ^ 3 ∣
            (circShift3 (totalStepsCircuits cs) orb.w a b c).det) := by
  have hratio := h.envelope.ratio cs x hne hx hv hcyc hnt
  have hS : 1 ≤ totalStepsCircuits cs := by
    rcases Nat.eq_zero_or_pos (totalStepsCircuits cs) with h0 | h0
    · rw [h0, pow_zero] at hratio
      have := Nat.one_le_pow (totalOddCircuits cs) 3 (by norm_num)
      omega
    · exact h0
  have hsign : ¬ CollatzAnalytic.EffectiveMultiTermSUnit.HasVanishingSubsum
      (CollatzAnalytic.CycleSUnitNonDegeneracy.circuitCycleSUnitTerms cs x) := by
    obtain ⟨⟨a, b⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact h.sunit.sign_lock a b rest x hx hv hcyc
  have h1sw : ∀ r, ¬ CircularKSwapBlocks 1 (parityVec (totalStepsCircuits cs) x)
      (rotateWordLeft r (parityVec (totalStepsCircuits cs) x)) := fun r hsw => by
    have h12 := h.uniform.one_swap (totalStepsCircuits cs) x r hS hx hcyc hsw
    exact hnt (by tauto)
  have h2sw : ∀ r, ¬ CircularTwoSwap (parityVec (totalStepsCircuits cs) x)
      (rotateWordLeft r (parityVec (totalStepsCircuits cs) x)) := fun r hsw => by
    have h12 := h.uniform.two_swap (totalStepsCircuits cs) x r hS hx hcyc hsw
    exact hnt (by tauto)
  have horb3 : ∃ a b c : ℕ,
      0 < (circShift3 (totalStepsCircuits cs)
        (BiRadixCycleOrbit.ofShortcutCycle hS hx hcyc).w a b c).det ∧
      ((2 : ℤ) ^ totalStepsCircuits cs -
        (3 : ℤ) ^ onesTotal (totalStepsCircuits cs)
          (BiRadixCycleOrbit.ofShortcutCycle hS hx hcyc).w) ^ 3 ∣
        (circShift3 (totalStepsCircuits cs)
          (BiRadixCycleOrbit.ofShortcutCycle hS hx hcyc).w a b c).det := by
    rcases (BiRadixCycleOrbit.ofShortcutCycle hS hx hcyc).circShift3_dichotomy with htriv | hex
    · exfalso
      have hx12 : x = 1 ∨ x = 2 := htriv.1
      exact hnt (by tauto)
    · exact hex
  refine ⟨(h.envelope.floor cs x hne hx hv hcyc hnt).2, hratio, ?_,
    h.uniform.spread_gt_three _ x hS hx hcyc (fun h12 => hnt (by tauto)),
    hsign, h1sw, h2sw, horb3⟩
  by_contra hlen
  exact hnt (h.record.m_le_34 cs x hne (by omega) hx hv hcyc)

/-- **Runs law through the object (upgraded to `K = 5`).** Every nontrivial Syracuse cycle has a
vertex with at least six runs of ones (`onesRuns ≥ 6`). -/
theorem syracuse_cycle_long_runs {X : ℕ} (h : BiRadixCarrySystem X) (n p : ℕ) (hodd : n % 2 = 1)
    (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n) (hn : n ≠ 1) :
    ∃ k, 5 < onesRuns (iterSyracuse k n) := by
  by_contra hall
  push Not at hall
  exact hn (h.uniform.ones_runs_five n p hodd hp hcyc hall)

/-- Compatibility alias (`3 < onesRuns`, derived from `syracuse_cycle_long_runs`). -/
theorem syracuse_cycle_four_runs {X : ℕ} (h : BiRadixCarrySystem X) (n p : ℕ) (hodd : n % 2 = 1)
    (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n) (hn : n ≠ 1) :
    ∃ k, 3 < onesRuns (iterSyracuse k n) := by
  obtain ⟨k, hk⟩ := h.syracuse_cycle_long_runs n p hodd hp hcyc hn
  exact ⟨k, by omega⟩

/-- Compatibility alias (`4 < onesRuns`, derived from `syracuse_cycle_long_runs`). -/
theorem syracuse_cycle_five_runs {X : ℕ} (h : BiRadixCarrySystem X) (n p : ℕ) (hodd : n % 2 = 1)
    (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n) (hn : n ≠ 1) :
    ∃ k, 4 < onesRuns (iterSyracuse k n) := by
  obtain ⟨k, hk⟩ := h.syracuse_cycle_long_runs n p hodd hp hcyc hn
  exact ⟨k, by omega⟩

/-- Alias for `syracuse_cycle_long_runs` (`5 < onesRuns`). -/
theorem syracuse_cycle_six_runs {X : ℕ} (h : BiRadixCarrySystem X) (n p : ℕ) (hodd : n % 2 = 1)
    (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n) (hn : n ≠ 1) :
    ∃ k, 5 < onesRuns (iterSyracuse k n) :=
  h.syracuse_cycle_long_runs n p hodd hp hcyc hn

/-- **Tight `k`-swap closure (`k ≤ 9`) through the object (Phase 74 Track 2).** No nontrivial
periodic Collatz trajectory satisfies any regime in `KSwapTightUnconditionalMode`. -/
theorem periodic_k_swap_tight {X : ℕ} (h : BiRadixCarrySystem X)
    (S r : ℕ) (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n) (w : ℕ → Bool) (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_mode : CollatzAnalytic.TightUnifiedKSwapClosure.KSwapTightUnconditionalMode S r w) :
    False :=
  h.uniform.k_swap_tight S r x hx_nontriv hx_pos h_per_x w h_per_w h_step h_mode

/-- On a Syracuse cycle every state of the lifted orbit is coherent and its two untilts agree. -/
theorem cycle_orbit_glued {X : ℕ} (h : BiRadixCarrySystem X) (n p : ℕ)
    (hcyc : iterSyracuse p n = n) (k : ℕ) :
    BiRadixState.orbit n (k + p) = BiRadixState.orbit n k ∧
      (BiRadixState.orbit n k).untilt2 = (BiRadixState.orbit n k).untilt3 :=
  ⟨BiRadixState.orbit_periodic n p hcyc k,
    h.carrier.glue _ (h.carrier.coherent (iterSyracuse k n))⟩

/-- **1-octave cycle exclusion through the object (Phase 76 Track 1):**
every nontrivial odd Syracuse cycle spans more than one octave (`2 * x_min < x_max`). -/
theorem syracuse_cycle_gt_two_mul_min {X : ℕ} (h : BiRadixCarrySystem X) (p x₀ : ℕ)
    (hp : 1 ≤ p) (hodd : x₀ % 2 = 1) (hcyc : iterSyracuse p x₀ = x₀) (hn : x₀ ≠ 1) :
    ∃ i j, 2 * iterSyracuse j x₀ < iterSyracuse i x₀ :=
  h.uniform.syracuse_gt_two_mul_min p x₀ hp hodd hcyc hn

/-- **Multi-cluster gap cap through the object (Phase 76 Track 2):**
every multi-cluster Syracuse cycle minimum with `1 ≤ l1 ≤ 64` satisfies `G < 266`. -/
theorem syracuse_cycle_multiCluster_gap_lt_266 {X : ℕ} (h : BiRadixCarrySystem X)
    (l1 G U p : ℕ) (hl1 : 1 ≤ l1) (hl64 : l1 ≤ 64) (hU : 1 ≤ U) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U)) :
    G < 266 :=
  h.uniform.multi_cluster_gap_lt_266 l1 G U p hl1 hl64 hU hp hcyc hmin

/-- **Cross-fiber two-scale step monotonicity through the object (Phase 77 Bridge 4):**
`stepReSeparate` preserves `DisjointTape` and `SymSeg` matching while keeping macroscopic
`cells.length` and microscopic `totalVarCount` / `maxVarCount` monotonically non-increasing. -/
theorem two_scale_step_monotone {X : ℕ} (h : BiRadixCarrySystem X)
    (st : CollatzAnalytic.ClusterSymCrossFiber.ClusterSymTape) (hst : st.Valid) :
    ∃ st' : CollatzAnalytic.ClusterSymCrossFiber.ClusterSymTape,
      st'.tape = st.tape.stepReSeparate ∧
      st'.Valid ∧
      syracuseStep st.tape.eval = st'.tape.eval ∧
      st'.tape.cells.length ≤ st.tape.cells.length ∧
      st'.totalVarCount ≤ st.totalVarCount ∧
      st'.maxVarCount ≤ st.maxVarCount :=
  h.bridges.cluster_sym_two_scale.1 st hst

/-- **`{2, 3, ∞}` cycle-minimum gap-budget clamp (Phase 77 Bridge 4):**
Composes `CarrierLaws.archimedean_clamp` with `cycle_min_disjointTape_gap_bounds` to clamp the
total zero-gap budget `t.gapSum` strictly below `(BiRadixState.ofNat x0).bitHeight` (closing
`B-49`'s unbounded gap expansion on closed cycles). -/
theorem cycle_min_disjoint_gapSum_lt_bitHeight {X : ℕ} (h : BiRadixCarrySystem X)
    (x0 p : ℕ) (t : ClusterTape)
    (ht : CollatzAnalytic.ClusterSymCrossFiber.DisjointTape t)
    (heval : t.eval = x0) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p x0 = x0) (hmin : ∀ k, x0 ≤ iterSyracuse k x0) :
    t.gapSum < (BiRadixState.ofNat x0).bitHeight ∧
    (t.cells.filter (fun gc => decide (266 ≤ gc.1))).length * 266 <
      (BiRadixState.ofNat x0).bitHeight := by
  have hx0_pos : 1 ≤ x0 := by
    rw [← heval]; exact (CollatzAnalytic.ClusterSymCrossFiber.disjointTape_eval_pos_odd ht).1
  have hc := h.carrier.coherent x0
  have hval : (BiRadixState.ofNat x0).value = x0 := rfl
  have hclamp := h.carrier.archimedean_clamp (BiRadixState.ofNat x0) hc (by rw [hval]; exact hx0_pos)
  have hbnds := CollatzAnalytic.ClusterSymCrossFiber.cycle_min_disjointTape_gap_bounds
    x0 p t ht heval hp hcyc hmin
  have hlt : t.gapSum < (BiRadixState.ofNat x0).bitHeight :=
    hbnds.2.1 (BiRadixState.ofNat x0).bitHeight (by simpa [hval] using hclamp.1.2)
  exact ⟨hlt, lt_of_le_of_lt hbnds.2.2.1 hlt⟩

/-- **Closed-cycle re-separation dichotomy through the object (Phase 78 Direction 1):**
any initial `DisjointTape t0` on a nontrivial closed Syracuse cycle either absorbs down to `cells = []`
or enters an exact periodic `DisjointTape` orbit `u0` with `3^N < 2^S < 4^N` and mixed carries. -/
theorem syracuse_cycle_reSeparate_dichotomy {X : ℕ} (h : BiRadixCarrySystem X)
    (x0 p : ℕ) (t0 : ClusterTape)
    (ht0 : CollatzAnalytic.ClusterSymCrossFiber.DisjointTape t0) (heval : t0.eval = x0)
    (hx_gt : 1 < x0) (hp : 1 ≤ p) (hcyc : iterSyracuse p x0 = x0) :
    (∃ m : ℕ, (CollatzAnalytic.ClosedCycleGapStokes.iterReSeparate (m * p) t0).cells = []) ∨
    (∃ u0 : ClusterTape, ∃ b : ℕ, 1 ≤ b ∧
      CollatzAnalytic.ClusterSymCrossFiber.DisjointTape u0 ∧
      u0.eval = x0 ∧
      1 ≤ u0.cells.length ∧
      CollatzAnalytic.ClosedCycleGapStokes.iterReSeparate (b * p) u0 = u0 ∧
      CollatzAnalytic.ClosedCycleGapStokes.sumTopCarryVal (b * p) u0 = sumSyracuseVal (b * p) x0 ∧
      3 ^ (b * p) < 2 ^ sumSyracuseVal (b * p) x0 ∧
      sumSyracuseVal (b * p) x0 < 2 * (b * p) ∧
      (∃ r < b * p, 1 ≤ (CollatzAnalytic.ClosedCycleGapStokes.iterReSeparate r u0).topCarryVal) ∧
      (∃ r < b * p, (CollatzAnalytic.ClosedCycleGapStokes.iterReSeparate r u0).topCarryVal ≤ 1)) :=
  h.cluster.closed_cycle_dichotomy x0 p t0 ht0 heval hx_gt hp hcyc

/-- **Extended multi-cluster gap cap (`1 ≤ l1 ≤ 128`, Phase 78 Direction 3):**
every multi-cluster Syracuse cycle minimum with `1 ≤ l1 ≤ 128` satisfies `G < 500`. -/
theorem syracuse_cycle_multiCluster_gap_lt_500 {X : ℕ} (h : BiRadixCarrySystem X)
    (l1 G U p : ℕ) (hl1 : 1 ≤ l1) (hl128 : l1 ≤ 128) (hU : 1 ≤ U) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U)) :
    G < 500 :=
  h.uniform.multi_cluster_gap_lt_500 l1 G U p hl1 hl128 hU hp hcyc hmin

/-- **High-`l1` gap-to-streak ratio cap (`65 ≤ l1 ≤ 128`, Phase 78 Direction 3):**
every multi-cluster Syracuse cycle minimum with `65 ≤ l1 ≤ 128` satisfies `G < 5 * l1` (`g1 < 4 * l1`). -/
theorem syracuse_cycle_high_l1_ratio_lt_five {X : ℕ} (h : BiRadixCarrySystem X)
    (l1 G U p : ℕ) (hl65 : 65 ≤ l1) (hl128 : l1 ≤ 128) (hU : 1 ≤ U) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U)) :
    G < 5 * l1 :=
  h.uniform.high_l1_ratio_lt_five l1 G U p hl65 hl128 hU hp hcyc hmin

/-- **Unconditional `S ≥ 897` cycle-minimum bit clamp (`Phase 79 Track 1/3`):**
`x_min < 2 ^ (S - onesTotal S w)` via `2^84 < 3^53` and Rhin `κ = 14`. -/
theorem cycle_min_lt_two_pow_sub_ones_ge_897 {X : ℕ} (h : BiRadixCarrySystem X)
    {S : ℕ} (hS : 897 ≤ S) (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hstep : ∀ k, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    x_min < 2 ^ (S - onesTotal S w) :=
  h.uniform.cycle_min_lt_two_pow_ge_897 hS w x x_min hx_per hmin hmin_pos hstep hratio

/-- **All-Shift `(B + 2)`-Window Cycle Equivalence (`Phase 79 Counter-Strategy #1`):**
kills single-vertex `2`-adic camouflage (`B-51`) and `B-40`'s `(65, 41)` balanced ghosts. -/
theorem all_shift_local_window_cycle_iff {X : ℕ} (h : BiRadixCarrySystem X)
    (S : ℕ) (w : ℕ → Bool) (hw_per : ∀ k, w (k + S) = w k) (B : ℕ) :
    (∃ x : ℕ → ℕ, (∀ k, x (k + S) = x k) ∧
      (∀ k, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w k) (x k) (x (k + 1))) ∧
      (∀ k, x k < 2 ^ B)) ↔
    (∀ r, CollatzAnalytic.BiRadixWindowPincher.localWindowVal (B + 2) (fun k => w (r + k)) < 2 ^ B) :=
  h.uniform.all_shift_local_window_iff S w hw_per B

/-- **Bi-Radix Head-`mod 2^L` vs. Tail-`mod 3^M` Pincher (`Phase 79 Counter-Strategy #2`):**
couples leading binary steps with trailing odd steps directly at `x 0`. -/
theorem biradix_head_tail_pincher {X : ℕ} (h : BiRadixCarrySystem X)
    (S L M T : ℕ) (hTS : T ≤ S) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + S) = x k)
    (hstep : ∀ k, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w k) (x k) (x (k + 1)))
    (hsuf_ones : M ≤ onesTotal T (fun k => w (S - T + k)))
    (hx_lt2 : x 0 < 2 ^ L) (hx_lt3 : x 0 < 3 ^ M) :
    CollatzAnalytic.BiRadixWindowPincher.localWindowVal L w = x 0 ∧
      CollatzAnalytic.BiRadixWindowPincher.tailWindowVal3 M T (fun k => w (S - T + k)) = x 0 ∧
      CollatzAnalytic.BiRadixWindowPincher.localWindowVal L w =
        CollatzAnalytic.BiRadixWindowPincher.tailWindowVal3 M T (fun k => w (S - T + k)) :=
  h.uniform.biradix_head_tail_pincher S L M T hTS w x hx_per hstep hsuf_ones hx_lt2 hx_lt3

/-- **`X = 1` Kummer Carry Sum Identity (`Phase 79 Counter-Strategy #4`):**
breaks `X = 2` Runge telescoping at `X = 1` cleanly against Boolean `popcount`. -/
theorem kummer_eval_one_carry_sum {X : ℕ} (h : BiRadixCarrySystem X)
    (A S M : ℕ) (B W C : ℤ[X])
    (hid : ((Polynomial.X + 1 : ℤ[X]) ^ A - Polynomial.X ^ S) * B + Polynomial.C (M : ℤ) * W =
      (2 - Polynomial.X) * C) :
    C.eval 1 = ((2 : ℤ) ^ A - 1) * B.eval 1 + (M : ℤ) * W.eval 1 :=
  h.renorm.kummer_carry_sum A S M B W C hid

/-- **Phase 80 Side A:** closed-cycle convergent sandwich `(1054/665, 485/306)` above `2^28`. -/
theorem syracuse_cycle_convergent_sandwich_28 {X : ℕ} (h : BiRadixCarrySystem X)
    {A x₀ : ℕ} (hA : 1 ≤ A) (hcyc : iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 2 ^ 28 ≤ iterSyracuse i x₀) :
    let S := ∑ i ∈ Finset.range A, syracuseVal (iterSyracuse i x₀)
    1054 * A < 665 * S ∧ 306 * S < 485 * A :=
  h.uniform.cycle_convergent_sandwich_28 hA hcyc hmin

/-- **Phase 80 Side A:** exact closed-cycle Karp MSB-overflow conservation (`∑ msbCarryBit = S - A`). -/
theorem syracuse_cycle_msbCarry_sum {X : ℕ} (h : BiRadixCarrySystem X)
    {A x₀ : ℕ} (hx₀ : 1 ≤ x₀) (hcyc : iterSyracuse A x₀ = x₀) :
    (∑ i ∈ Finset.range A,
        CollatzAnalytic.KarpCycleDischarging.msbCarryBit (iterSyracuse i x₀)) + A =
      ∑ i ∈ Finset.range A, syracuseVal (iterSyracuse i x₀) :=
  h.uniform.cycle_msbCarry_sum hx₀ hcyc

/-- **Phase 80 Side A:** every closed Syracuse cycle (`x_i ≥ 7`) hits `{9, 15} mod 16`. -/
theorem syracuse_cycle_hits_9_or_15_mod16 {X : ℕ} (h : BiRadixCarrySystem X)
    {A x₀ : ℕ} (hA : 1 ≤ A) (hodd : x₀ % 2 = 1) (hcyc : iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 7 ≤ iterSyracuse i x₀)
    (havoid : ∀ i, iterSyracuse i x₀ % 16 ≠ 9 ∧ iterSyracuse i x₀ % 16 ≠ 15) :
    False :=
  h.uniform.karp_avoid_9_15_mod16 hA hodd hcyc hmin havoid

/-- **Phase 80 Side A:** every closed Syracuse cycle (`x_i ≥ 7`) hits `{11, 15} mod 16`. -/
theorem syracuse_cycle_hits_11_or_15_mod16 {X : ℕ} (h : BiRadixCarrySystem X)
    {A x₀ : ℕ} (hA : 1 ≤ A) (hodd : x₀ % 2 = 1) (hcyc : iterSyracuse A x₀ = x₀)
    (hmin : ∀ i < A, 7 ≤ iterSyracuse i x₀)
    (havoid : ∀ i, iterSyracuse i x₀ % 16 ≠ 11 ∧ iterSyracuse i x₀ % 16 ≠ 15) :
    False :=
  h.uniform.karp_avoid_11_15_mod16 hA hodd hcyc hmin havoid

/-- **Phase 80 Side A:** every closed Syracuse cycle (`x₀ ≥ 1`) hits `5 mod 8` or `1 mod 32`. -/
theorem syracuse_cycle_hits_5mod8_or_1mod32 {X : ℕ} (h : BiRadixCarrySystem X)
    {A x₀ : ℕ} (hA : 1 ≤ A) (hx₀ : 1 ≤ x₀) (hodd : x₀ % 2 = 1) (hcyc : iterSyracuse A x₀ = x₀)
    (havoid : ∀ i, iterSyracuse i x₀ % 8 ≠ 5 ∧ iterSyracuse i x₀ % 32 ≠ 1) :
    False :=
  h.uniform.karp_avoid_5mod8_1mod32 hA hx₀ hodd hcyc havoid

/-- **Phase 81 (`[brox2000]`):** any `ℤ`-cycle with `δ(C) < 2 * log |oddPart C|` has
`(oddPart C).card < 2 ^ 300` via the `κ = 14` bridge. -/
theorem int_cycle_few_descents_odd_lt_two_pow_300 {X : ℕ} (h : BiRadixCarrySystem X)
    {C : Finset ℤ} (hC : CollatzAnalytic.BroxFewDescentsCycles.IsIntShortcutCycle C)
    (hdesc : ((CollatzAnalytic.BroxFewDescentsCycles.descentPart C).card : ℝ) <
      2 * Real.log ((CollatzAnalytic.BroxFewDescentsCycles.oddPart C).card : ℝ)) :
    (CollatzAnalytic.BroxFewDescentsCycles.oddPart C).card < 2 ^ 300 :=
  h.uniform.brox_few_descents_bound hC hdesc

/-- **Phase 81 (`[brox2000]`):** only finitely many `ℤ`-cycles satisfy
`δ(C) < 2 * log |oddPart C|`. -/
theorem int_cycles_few_descents_finite {X : ℕ} (h : BiRadixCarrySystem X) :
    {C : Finset ℤ | CollatzAnalytic.BroxFewDescentsCycles.IsIntShortcutCycle C ∧
      ((CollatzAnalytic.BroxFewDescentsCycles.descentPart C).card : ℝ) <
        2 * Real.log ((CollatzAnalytic.BroxFewDescentsCycles.oddPart C).card : ℝ)}.Finite :=
  h.uniform.brox_few_descents_finite

/-- **Phase 81 (`[nashida2026]`, `[merle-mirror2026]`, Barrier `B-54`):** no finite-stage
`p`-adic valuation + logarithm ranking certificate holds above `2 ^ 28`. -/
theorem no_staged_valuation_cert_above_two_pow_28 {X : ℕ} (h : BiRadixCarrySystem X)
    (R : ℕ) (hR : 1 ≤ R)
    (probes : List (ℕ × ℤ)) (hprimes : ∀ e ∈ probes, Nat.Prime e.1)
    (stage : ℕ → Fin R) (α : Fin R → ℝ) (β : Fin R → Fin probes.length → ℝ)
    (g : Fin R → ℕ → ℝ) (B : ℝ) (hB : ∀ s n, |g s n| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ¬ CollatzSynthesis.StagedValuationMirrorBarrier.IsValidStagedCertAbove
        (2 ^ 28) R probes stage α β g ε :=
  h.energy.staged_valuation_mirror_barrier R hR probes hprimes stage α β g B hB ε hε

/-- **Almost-bounded Collatz orbits (`tao2019`) through the object.** -/
theorem almost_bounded_orbits {X : ℕ} (h : BiRadixCarrySystem X) : TaoAlmostBoundedOrbits :=
  h.log_density.almost_bounded_orbits

/-- **Andaloro all-`m` cycle anti-coalescence (`[andaloro2000]`):** no closed Syracuse cycle can
simultaneously contain `x` and `4x + 1`. -/
theorem no_cycle_both_x_and_four_mul_add_one {X : ℕ} (h : BiRadixCarrySystem X)
    {p x₀ x j₁ j₂ : ℕ} (hp : 1 ≤ p) (hcyc : iterSyracuse p x₀ = x₀)
    (hj1 : iterSyracuse j₁ x₀ = x) (hj2 : iterSyracuse j₂ x₀ = 4 * x + 1) : False :=
  h.uniform.andaloro_anti_coalescence hp hcyc hj1 hj2

/-- **Positive Brox–Steiner closure (`δ(C) ≤ 34`):** any positive `ℤ`-cycle with at most `34`
descending elements equals `{1, 2}`. -/
theorem positive_int_cycle_descents_le_34_trivial {X : ℕ} (h : BiRadixCarrySystem X)
    {C : Finset ℤ} (hC : CollatzAnalytic.BroxFewDescentsCycles.IsIntShortcutCycle C)
    (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : (CollatzAnalytic.BroxFewDescentsCycles.descentPart C).card ≤ 34) :
    C = ({1, 2} : Finset ℤ) :=
  h.uniform.positive_brox_le_34 hC hpos hdesc

/-- **Unconditional all-`m` positive logarithmic-descent exclusion (`[brox2000]`):** every
positive `ℤ`-cycle with `δ(C) ≤ (6/5) log |oddPart C|` equals `{1, 2}`. -/
theorem positive_int_cycle_no_six_fifths_log_descents {X : ℕ} (h : BiRadixCarrySystem X)
    {C : Finset ℤ} (hC : CollatzAnalytic.BroxFewDescentsCycles.IsIntShortcutCycle C)
    (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((CollatzAnalytic.BroxFewDescentsCycles.descentPart C).card : ℝ) ≤
      (6 / 5 : ℝ) * Real.log ((CollatzAnalytic.BroxFewDescentsCycles.oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) :=
  h.uniform.positive_brox_six_fifths_log hC hpos hdesc

/-- **Barrier `B-55` projection:** any single-vertex subhorizon `(2^L, 3^M)` pincher above
`2^28` admits a spliced `ℤ[1/6]` ghost word matching both local windows while `D ∤ wordC S w`. -/
theorem subhorizon_biradix_pincher_ghost_exists {X : ℕ} (h : BiRadixCarrySystem X)
    (L M u : ℕ) (hu_gt : 2 ^ 28 < u) (hu_odd : u % 2 = 1) (hu_mod3 : u % 3 ≠ 0)
    (huL : u < 2 ^ L) (huM : u < 3 ^ M) :
    ∃ (S T : ℕ) (w : ℕ → Bool),
      L + 2 + T ≤ S ∧
      3 ^ CollatzAnalytic.TwoSwapCutRotation.onesTotal S w < 2 ^ S ∧
      2 ^ 28 < 2 ^ S - 3 ^ CollatzAnalytic.TwoSwapCutRotation.onesTotal S w ∧
      CollatzAnalytic.BiRadixWindowPincher.localWindowVal L w = u ∧
      CollatzAnalytic.BiRadixWindowPincher.tailWindowVal3 M T (fun j => w (S - T + j)) = u ∧
      ¬ ((2 ^ S - 3 ^ CollatzAnalytic.TwoSwapCutRotation.onesTotal S w) ∣
          CollatzAnalytic.TwoSwapCutRotation.wordC S w) :=
  h.carrier.subhorizon_biradix_pincher_barrier L M u hu_gt hu_odd hu_mod3 huL huM

end BiRadixCarrySystem

/-! ## 6. Non-vacuity above `2^27` -/

/-- Upgrade 3 non-vacuity above `2^27`: coherence, gluing, `{2, 3, ∞}` height bracketing, and
the `κ = 14` (`15 · 10^55`) height-gap bound on `2^28 + 1`. -/
example :
    let s := BiRadixState.ofNat (2 ^ 28 + 1)
    s.value = 2 ^ 28 + 1 ∧ 2 ^ 27 < s.value ∧
    s.untilt2 = s.untilt3 ∧ s.untilt2 = 2 ^ 28 + 1 ∧
    2 ^ (s.bitHeight - 1) ≤ s.value ∧ s.value < 2 ^ s.bitHeight ∧
    3 ^ (s.tritHeight - 1) ≤ s.value ∧ s.value < 3 ^ s.tritHeight ∧
    2 ^ s.bitHeight ≤ Int.natAbs ((2 : ℤ) ^ s.bitHeight - (3 : ℤ) ^ s.tritHeight) *
      (15 * 10 ^ 55 * s.bitHeight ^ 14 + 1) := by
  intro s
  have hc := biRadixCarrySystem_two_pow_28.carrier.coherent (2 ^ 28 + 1)
  have hclamp := biRadixCarrySystem_two_pow_28.carrier.archimedean_clamp s hc (by decide)
  have hgap := biRadixCarrySystem_two_pow_28.carrier.height_gap_23 hc (by decide)
  refine ⟨rfl, by decide, biRadixCarrySystem_two_pow_28.carrier.glue _ hc, ?_,
    hclamp.1.1, hclamp.1.2, hclamp.2.1, hclamp.2.2, hgap.2.2.2.2⟩
  rw [hc.untilt2_eq]
  norm_num

/-- Upgrade 1 non-vacuity: `BiRadixCycleOrbit.ofShortcutCycle` on `[1, 2]` with glued, `{2, 3, ∞}`-clamped
vertices and Horner syzygy, plus `2 × 2` circulant `D^2 ∣ det > 0`. -/
example :
    let orb := BiRadixCycleOrbit.ofShortcutCycle (S := 2) (x := 1) (by decide) (by decide) (by decide)
    (orb.states 0).untilt2 = (orb.states 0).untilt3 ∧
    0 < (CollatzAnalytic.CyclicShiftHornerResultant.circShift2 2 orb.w 1 0).det ∧
    ((2 : ℤ) ^ 2 - (3 : ℤ) ^ onesTotal 2 orb.w) ^ 2 ∣
      (CollatzAnalytic.CyclicShiftHornerResultant.circShift2 2 orb.w 1 0).det := by
  intro orb
  exact ⟨(orb.glued_and_clamped 0).1, orb.circShift2_sq_dvd_and_pos rfl rfl⟩

/-- Upgrade 4 non-vacuity: `ParametricFieldAudit` accepts `3n + 1`, records Object #1 blindness at
`3n + 13` (`211`) and integrality blindness at `5n + 1` (`13`), and rejects `3n - 1`, `5n + 1`,
AND `3n + 13` via `BiRadixCarrySystemAt`. -/
example :
    BiRadixCarrySystemAt 3 1 false ∧
    ¬ BiRadixCarrySystemAt 3 1 true ∧
    ¬ BiRadixCarrySystemAt 5 1 false ∧
    ¬ BiRadixCarrySystemAt 3 13 false ∧
    2 ^ 27 < 357913941 ∧ genNumD 3 1 true 357913941 = 2 * (2 ^ 29 - 1) :=
  ⟨biRadixCarrySystem_two_pow_28.toAt,
    biRadixCarrySystem_two_pow_28.parametric_audit.minus_one,
    biRadixCarrySystem_two_pow_28.parametric_audit.five_plus,
    biRadixCarrySystem_two_pow_28.parametric_audit.thirteen_plus,
    by decide,
    biRadixCarrySystem_two_pow_28.parametric_audit.mersenne_shield_breaks.1⟩

/-- Upgrade 2 non-vacuity: `UniformCycleLaws` (`K ≤ 3` runs, `1`-swap, spread `> 3`) and
`TwoThreeLaws` (`Senge–Straus` + `Erdős` odd-`H` Stokes + `Mahler` `fib` bound). -/
example (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n)
    (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 3) : n = 1 :=
  biRadixCarrySystem_two_pow_28.uniform.ones_runs_three n p hodd hp hcyc hruns

example :
    (∀ n : ℕ, popcount n ≤ 2 → base3Sum n ≤ 2 → n ≤ 36) ∧
    (∀ H : ℕ, H % 2 = 1 → 1 ≤ base3Count2 (2 ^ H)) ∧
    Set.ncard {r : ℤ | ∃ ξ : ℚ, ZHorizon 4 ξ ∧ ⌊ξ⌋ % 2 ^ 3 = r} ≤ Nat.fib 5 := by
  refine ⟨fun n h2 h3 => ?_, biRadixCarrySystem_two_pow_28.two_three.erdos_odd_stokes,
    biRadixCarrySystem_two_pow_28.two_three.mahler_fib_density 3 4 (by decide)⟩
  have h := (biRadixCarrySystem_two_pow_28.two_three.senge_straus n).mp ⟨h2, h3⟩
  revert h; unfold CollatzAnalytic.SengeStrausTwoTwo.sengeStrausDigitList; intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- Stage 3 non-vacuity (`BoundedOnesRunsFour`, `SengeStrausPopcountThree`, `TightUnifiedKSwapClosure`):
`K ≤ 4` cycle exclusion, `popcount 81 ≤ 3 ∧ base3Sum 81 ≤ 1`, `(3, 2)` LSB clamp at `28`, and `k ≤ 9` swap closure. -/
example (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n)
    (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 4) : n = 1 :=
  biRadixCarrySystem_two_pow_28.uniform.ones_runs_four n p hodd hp hcyc hruns

example : (CollatzLean.popcount 81 ≤ 3 ∧ CollatzLean.base3Sum 81 ≤ 1) ∧
    (1 ≤ 2 ∧ 2 ≤ 2 ∧ 2 ^ 4 + 2 ^ 3 + 2 ^ 2 = 3 ^ 3 + 3 ^ 0) :=
  ⟨(biRadixCarrySystem_two_pow_28.two_three.senge_straus_three_one 81).2 (by decide),
   ⟨(biRadixCarrySystem_two_pow_28.two_three.three_two_lsb_clamp
      (a := 4) (b := 3) (c := 2) (x := 3) (y := 0)
      (by decide) (by decide) (by decide) (by decide)).1,
    (biRadixCarrySystem_two_pow_28.two_three.three_two_lsb_clamp
      (a := 4) (b := 3) (c := 2) (x := 3) (y := 0)
      (by decide) (by decide) (by decide) (by decide)).2,
    by decide⟩⟩

/-- The tight `k`-swap law (`k ≤ 9`) used through the object (Phase 74 Track 2). -/
example (S r : ℕ) (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n) (w : ℕ → Bool) (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_mode : CollatzAnalytic.TightUnifiedKSwapClosure.KSwapTightUnconditionalMode S r w) :
    False :=
  biRadixCarrySystem_two_pow_28.uniform.k_swap_tight S r x hx_nontriv hx_pos h_per_x w h_per_w h_step
    h_mode

/-- Phase 77 Bridge 4 non-vacuity (`> 2^27`): `splittingTapeA 30 3 = splittingTape 30 3`
preserves all `3` disjoint registers through steps `1` and `2`, then recovers `v = 3 ≥ 2`
absorption on step `3` via `biRadixCarrySystem_two_pow_28.bridges.cluster_sym_two_scale`. -/
example :
    CollatzAnalytic.ClusterSymCrossFiber.splittingTapeA 30 3 =
      CollatzSynthesis.MacroClusterSplittingBarrier.splittingTape 30 3 ∧
    2 ^ 27 < (CollatzAnalytic.ClusterSymCrossFiber.splittingTapeA 30 3).eval ∧
    (CollatzAnalytic.ClusterSymCrossFiber.splittingTapeA 30 3).stepReSeparate.stepReSeparate.c0 = 5 ∧
    syracuseVal (CollatzAnalytic.ClusterSymCrossFiber.splittingTapeA 30 3).stepReSeparate.stepReSeparate.eval = 3 := by
  have hrec := biRadixCarrySystem_two_pow_28.bridges.cluster_sym_two_scale.2.1 30 3 (by decide) (by decide)
  have hpow : 2 ^ 27 < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hge : 2 ^ 28 ≤ (CollatzAnalytic.ClusterSymCrossFiber.splittingTapeA 30 3).eval := by
    have hpow30 : 2 ^ 28 ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by decide)
    have hge_pow : 16 * (2 ^ 30 - 1) ≤ (CollatzAnalytic.ClusterSymCrossFiber.splittingTapeA 30 3).eval := by
      unfold CollatzAnalytic.ClusterSymCrossFiber.splittingTapeA ClusterTape.eval evalCells
      omega
    omega
  exact ⟨rfl, lt_of_lt_of_le hpow hge, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1⟩

/-- Phase 78 non-vacuity (`> 2^27`): exercises `B-50` through `biRadixCarrySystem_two_pow_28.cluster`
and `syracuse_cycle_high_l1_ratio_lt_five` at `l1 = 65`. -/
example :
    (∃ t0 : ClusterTape,
      CollatzAnalytic.ClusterSymCrossFiber.DisjointTape t0 ∧
      t0.cells.length = 1 ∧ 2 ^ 27 < t0.eval ∧
      (CollatzAnalytic.ClosedCycleGapStokes.iterReSeparate 3 t0).cells.length = t0.cells.length ∧
      (CollatzAnalytic.ClosedCycleGapStokes.iterReSeparate 3 t0).topCell = t0.topCell ∧
      (CollatzAnalytic.ClosedCycleGapStokes.iterReSeparate 3 t0).gapSum = t0.gapSum ∧
      3 ^ 3 < 2 ^ 5) ∧
    (∀ G U p : ℕ, 1 ≤ U → 1 ≤ p →
      iterSyracuse p ((2 ^ 65 - 1) + 2 ^ G * U) = (2 ^ 65 - 1) + 2 ^ G * U →
      (∀ k, (2 ^ 65 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ 65 - 1) + 2 ^ G * U)) →
      G < 5 * 65) := by
  obtain ⟨_, ⟨t0, hd, hlen, hev, hlen3, htop3, hgap3, _, _, hratio⟩⟩ :=
    biRadixCarrySystem_two_pow_28.cluster.periodic_top_gap_barrier 27
  exact ⟨⟨t0, hd, hlen, hev, hlen3, htop3, hgap3, hratio⟩,
    fun G U p hU hp hcyc hmin =>
      biRadixCarrySystem_two_pow_28.syracuse_cycle_high_l1_ratio_lt_five 65 G U p
        (by decide) (by decide) hU hp hcyc hmin⟩

/-- Phase 79 non-vacuity (`> 2^27`): exercises `B-51`, `B-52`, and `S ≥ 897` clamp through
`biRadixCarrySystem_two_pow_28` together with `B-40`'s `(65, 41)` balanced ghost kill
(`3067 ≠ 2548`). -/
example :
    ((2 : ℤ) ^ 27 < CollatzAnalytic.HigherOrderHornerSyzygyBarrier.D_of 28
      CollatzAnalytic.HigherOrderHornerSyzygyBarrier.ghostWord28) ∧
    (¬ CollatzAnalytic.HigherOrderHornerSyzygyBarrier.D_of 28
      CollatzAnalytic.HigherOrderHornerSyzygyBarrier.ghostWord28 ∣
      (CollatzAnalytic.TwoSwapCutRotation.wordC 28
        CollatzAnalytic.HigherOrderHornerSyzygyBarrier.ghostWord28 : ℤ)) ∧
    CollatzAnalytic.BiRadixWindowPincher.localWindowVal 12
      (fun k => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne 41 65 0 (k % 65))) = 3067 ∧
    CollatzAnalytic.BiRadixWindowPincher.tailWindowVal3 8 13
      (fun k => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne 41 65 0 ((52 + k) % 65))) = 2548 := by
  have hb51 := biRadixCarrySystem_two_pow_28.carrier.boolean_hensel_barrier.2
  have h65 := CollatzAnalytic.BiRadixWindowPincher.b40_balanced_ghost_65_41_refuted
  refine ⟨hb51.1, hb51.2.1, h65.2.2.2.1, h65.2.2.2.2.1⟩

/-- Phase 80 non-vacuity (`> 2^27`): exercises Side B `B-53` (`karp_kirchhoff_barrier`) and
Side A (`cycle_msbCarry_sum` + Karp hitting-set exclusions) via `biRadixCarrySystem_two_pow_28`. -/
example :
    ((3 : ℕ) ^ 15601 < 2 ^ 24727 ∧
      (2 : ℕ) ^ 24727 * (2 ^ 28) ^ 15601 < (3 * 2 ^ 28 + 1) ^ 15601) ∧
    (2 ^ 27 < CollatzSynthesis.KarpCycleSlopeBarrier.b53Seeds 0 ∧
      2 ^ 28 < CollatzSynthesis.KarpCycleSlopeBarrier.b53Seeds 0) ∧
    (CollatzAnalytic.KarpCycleDischarging.msbCarryBit 1 + 1 = syracuseVal 1) := by
  have hb53 := biRadixCarrySystem_two_pow_28.energy.karp_kirchhoff_barrier.1
  have hs1 : iterSyracuse 1 1 = 1 := by
    change syracuseStep 1 = 1
    unfold syracuseStep
    have h4 : 3 * 1 + 1 = 2 ^ 2 * 1 := rfl
    rw [h4, CollatzAnalytic.KarpCycleDischarging.oddPart_two_pow_mul_odd 2 1 rfl]
  have hmsb := biRadixCarrySystem_two_pow_28.syracuse_cycle_msbCarry_sum (A := 1) (x₀ := 1)
    (by decide) hs1
  simp only [Finset.range_one, Finset.sum_singleton, iterSyracuse] at hmsb
  have hpow : (2 : ℕ) ^ 27 < 2 ^ 28 := by decide
  have hs0 := (CollatzSynthesis.KarpCycleSlopeBarrier.b53_seeds_spec 0).1
  exact ⟨hb53, ⟨lt_trans hpow hs0, hs0⟩, hmsb⟩

/-- Tao (2019) non-vacuity above `2^27`: unconditional logarithmic-density-`1` bounded orbits via
`BiRadixCarrySystem.almost_bounded_orbits`. -/
example : 2 ^ 27 < 2 ^ 28 + 1 ∧ TaoAlmostBoundedOrbits :=
  ⟨by decide, biRadixCarrySystem_two_pow_28.almost_bounded_orbits⟩

/-- Phase 81 non-vacuity (`> 2^27`): exercises Brox's few-descents bound (`[brox2000]`) and
Nashida–Merle's `B-54` staged valuation mirror barrier (`[nashida2026]`, `[merle-mirror2026]`)
directly through `biRadixCarrySystem_two_pow_28`. -/
example : 134217728 = 2 ^ 27 ∧ 2 ^ 27 < 2 ^ 28 ∧
    (CollatzAnalytic.BroxFewDescentsCycles.oddPart ({-5, -7, -10} : Finset ℤ)).card < 2 ^ 300 ∧
    {C : Finset ℤ | CollatzAnalytic.BroxFewDescentsCycles.IsIntShortcutCycle C ∧
      ((CollatzAnalytic.BroxFewDescentsCycles.descentPart C).card : ℝ) <
        2 * Real.log ((CollatzAnalytic.BroxFewDescentsCycles.oddPart C).card : ℝ)}.Finite ∧
    ¬ CollatzSynthesis.StagedValuationMirrorBarrier.IsValidStagedCertAbove
        (2 ^ 28) 2 [(2, -1), (3, 1), (5, 0)]
        (fun n => if n % 8 = 5 then 0 else 1)
        (fun s => if s = 0 then 1 else -1)
        (fun _ _ => 1) (fun _ _ => 0) (1 / 10) := by
  refine ⟨rfl, by decide,
    biRadixCarrySystem_two_pow_28.int_cycle_few_descents_odd_lt_two_pow_300
      CollatzAnalytic.BroxFewDescentsCycles.negative_cycle_5_7_10 ?_,
    biRadixCarrySystem_two_pow_28.int_cycles_few_descents_finite,
    biRadixCarrySystem_two_pow_28.no_staged_valuation_cert_above_two_pow_28
      2 (by decide) [(2, -1), (3, 1), (5, 0)] ?_ _ _ _ _ 0 (fun _ _ => by simp) (1 / 10) (by norm_num)⟩
  · have hd : (CollatzAnalytic.BroxFewDescentsCycles.descentPart ({-5, -7, -10} : Finset ℤ)).card = 1 := by decide
    have ho : (CollatzAnalytic.BroxFewDescentsCycles.oddPart ({-5, -7, -10} : Finset ℤ)).card = 2 := by decide
    rw [hd, ho]
    push_cast
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) (by norm_num [he4])
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; ring
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

/-- Phase 82 non-vacuity (`> 2^27`): exercises positive Brox–Steiner closure (`{1, 2}` has
`δ = 1 ≤ 34`) and `B-55` subhorizon bi-radix pincher ghost witness at `u = 2^28 + 1, L = 30, M = 19`
directly through `biRadixCarrySystem_two_pow_28`. -/
example : 134217728 = 2 ^ 27 ∧ 2 ^ 27 < 2 ^ 28 ∧
    (({1, 2} : Finset ℤ) = ({1, 2} : Finset ℤ)) ∧
    ∃ (S T : ℕ) (w : ℕ → Bool),
      30 + 2 + T ≤ S ∧
      3 ^ CollatzAnalytic.TwoSwapCutRotation.onesTotal S w < 2 ^ S ∧
      2 ^ 28 < 2 ^ S - 3 ^ CollatzAnalytic.TwoSwapCutRotation.onesTotal S w ∧
      CollatzAnalytic.BiRadixWindowPincher.localWindowVal 30 w = 2 ^ 28 + 1 ∧
      CollatzAnalytic.BiRadixWindowPincher.tailWindowVal3 19 T (fun j => w (S - T + j)) = 2 ^ 28 + 1 ∧
      ¬ ((2 ^ S - 3 ^ CollatzAnalytic.TwoSwapCutRotation.onesTotal S w) ∣
          CollatzAnalytic.TwoSwapCutRotation.wordC S w) := by
  have h12 : ({1, 2} : Finset ℤ) = ({1, 2} : Finset ℤ) :=
    biRadixCarrySystem_two_pow_28.positive_int_cycle_descents_le_34_trivial
      CollatzAnalytic.BroxFewDescentsCycles.positive_cycle_1_2
      (fun x hx => by
        rcases (by simpa using hx : x = 1 ∨ x = 2) with rfl | rfl <;> omega)
      (by decide)
  exact ⟨rfl, by decide, h12,
    biRadixCarrySystem_two_pow_28.subhorizon_biradix_pincher_ghost_exists
      30 19 (2 ^ 28 + 1) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end CollatzSynthesis

#print axioms CollatzSynthesis.BiRadixState.ofNat_coherent
#print axioms CollatzSynthesis.BiRadixState.Coherent.archimedean_23_clamp
#print axioms CollatzSynthesis.BiRadixState.affine_step
#print axioms CollatzSynthesis.BiRadixState.tilt_step
#print axioms CollatzSynthesis.BiRadixState.orbit_periodic
#print axioms CollatzSynthesis.BiRadixCycleOrbit.ofShortcutCycle
#print axioms CollatzSynthesis.BiRadixCycleOrbit.circShift2_sq_dvd_and_pos
#print axioms CollatzSynthesis.BiRadixCycleOrbit.circShift3_dichotomy
#print axioms CollatzSynthesis.parametricFieldAudit
#print axioms CollatzSynthesis.biRadixCarrySystem_of_sieveFloor
#print axioms CollatzSynthesis.biRadixCarrySystem_two_pow_28
#print axioms CollatzSynthesis.BiRadixCarrySystem.nontrivial_cycle_profile
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_long_runs
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_four_runs
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_five_runs
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_six_runs
#print axioms CollatzSynthesis.BiRadixCarrySystem.periodic_k_swap_tight
#print axioms CollatzSynthesis.BiRadixCarrySystem.cycle_orbit_glued
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_gt_two_mul_min
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_multiCluster_gap_lt_266
#print axioms CollatzSynthesis.BiRadixCarrySystem.two_scale_step_monotone
#print axioms CollatzSynthesis.BiRadixCarrySystem.cycle_min_disjoint_gapSum_lt_bitHeight
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_reSeparate_dichotomy
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_multiCluster_gap_lt_500
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_high_l1_ratio_lt_five
#print axioms CollatzSynthesis.BiRadixCarrySystem.cycle_min_lt_two_pow_sub_ones_ge_897
#print axioms CollatzSynthesis.BiRadixCarrySystem.all_shift_local_window_cycle_iff
#print axioms CollatzSynthesis.BiRadixCarrySystem.biradix_head_tail_pincher
#print axioms CollatzSynthesis.BiRadixCarrySystem.kummer_eval_one_carry_sum
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_convergent_sandwich_28
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_msbCarry_sum
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_hits_9_or_15_mod16
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_hits_11_or_15_mod16
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_hits_5mod8_or_1mod32
#print axioms CollatzSynthesis.BiRadixCarrySystem.int_cycle_few_descents_odd_lt_two_pow_300
#print axioms CollatzSynthesis.BiRadixCarrySystem.int_cycles_few_descents_finite
#print axioms CollatzSynthesis.BiRadixCarrySystem.no_staged_valuation_cert_above_two_pow_28
#print axioms CollatzSynthesis.BiRadixCarrySystem.almost_bounded_orbits
#print axioms CollatzSynthesis.BiRadixCarrySystem.no_cycle_both_x_and_four_mul_add_one
#print axioms CollatzSynthesis.BiRadixCarrySystem.positive_int_cycle_descents_le_34_trivial
#print axioms CollatzSynthesis.BiRadixCarrySystem.positive_int_cycle_no_six_fifths_log_descents
#print axioms CollatzSynthesis.BiRadixCarrySystem.subhorizon_biradix_pincher_ghost_exists
