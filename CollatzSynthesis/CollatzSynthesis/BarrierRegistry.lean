/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.NegativeCycles
import CollatzLean.MultiplierBarrier
import CollatzLean.UniversalHaarShift
import CollatzLean.Base3KummerBorrow
import CollatzLean.WangTileCylinderDischarging
import CollatzAnalytic.CyclicShiftHornerResultant
import CollatzAnalytic.KoopmanMomentBarrier
import CollatzAnalytic.CoarseQuasiOrbitBarrier
import CollatzAnalytic.MultiTermSUnitCluster
import CollatzAnalytic.EffectiveMultiTermSUnit
import CollatzAnalytic.GaloisResultantDivisibility
import CollatzSynthesis.AdelicLieCrossRatio
import CollatzSynthesis.BiRadixTiltCarrier
import CollatzSynthesis.PerfectoidFractalDim
import CollatzSynthesis.Stage5BarriersAndControl
import CollatzSynthesis.Stage6ExperimentalValidation
import CollatzSynthesis.TwoBodyControlBarrier
import CollatzSynthesis.NAFEisensteinTransducer
import CollatzSynthesis.Stage7Gen2Validation
import CollatzSynthesis.SmoothContinuationBarrier
import CollatzSynthesis.Base6DeBruijnBarrier
import CollatzSynthesis.BreuilKisinGoldenSpectral
import CollatzSynthesis.UnitCircleMahlerBarrier
import CollatzSynthesis.MultiScale23Renormalization
import CollatzSynthesis.RadixCorrelationEnergy
import CollatzSynthesis.PreMersenneWhipBarrier
import CollatzSynthesis.OverflowOutputSurjectivityBarrier
import CollatzSynthesis.ErdosBase3MomentBarrier
import CollatzSynthesis.ScalePeelCompletenessBarrier
import CollatzSynthesis.OverflowBoundedValuationBarrier
import CollatzSynthesis.PolyConePositivityBarrier
import CollatzSynthesis.ErdosFixedDepthTritBarrier
import CollatzSynthesis.MahlerFiniteHorizonBarrier
import CollatzSynthesis.MahlerTwoAdicItinerary
import CollatzAnalytic.CyclotomicWordCDivisibility
import CollatzAnalytic.ModularWordCValuationBarrier
import CollatzAnalytic.KappaScalingMetaBarrier
import CollatzSynthesis.OverflowWalkRepetitionBarrier
import CollatzAnalytic.HigherOrderHornerSyzygyBarrier
import CollatzSynthesis.SymbolicConveyorBeltBarrier
import CollatzAnalytic.SengeStrausThreeTwo
import CollatzSynthesis.NarrowSpreadSwapBarrier
import CollatzSynthesis.MacroClusterSplittingBarrier
import CollatzSynthesis.TopJacobsthalUnzipBarrier
import CollatzSynthesis.PeriodicTopGapLoopBarrier
import CollatzSynthesis.BooleanHenselPrefixBarrier
import CollatzSynthesis.RungeMiddleDesertClamp
import CollatzSynthesis.KarpCycleSlopeBarrier
import CollatzSynthesis.StagedValuationMirrorBarrier
import CollatzSynthesis.MyhillWindowGhostBarrier
import CollatzSynthesis.PauliBooleanCarryBarrier
import CollatzSynthesis.CausalConeLPBarrier
import CollatzSynthesis.DharBurningCoreBarrier
import CollatzSynthesis.KrawtchoukReversalBarrier
import CollatzSynthesis.SubFullBiRadixGhostBarrier
import CollatzSynthesis.SubhorizonBiRadixPincherBarrier
import CollatzSynthesis.SingleExcursionPlateauBarrier
import CollatzSynthesis.CylinderPauliRLTLift
import CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier
import CollatzSynthesis.BiRadixBroxCascadeBarrier
import CollatzSynthesis.PositiveEntropyDeltaTwoBarrier
import CollatzSynthesis.AsyncSmoothDetEvaderBarrier
import CollatzSynthesis.CFTowerRenormBarrier
import CollatzSynthesis.CylinderLasserre2SDPBarrier
import CollatzSynthesis.MahlerDyadicShellAndClusterBarrier
import CollatzSynthesis.GL3FrozenPivotBarrier
import CollatzSynthesis.DifferenceDispersionBarrier
import CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier
import CollatzSynthesis.CylinderDegree3AdderBarrier
import CollatzAnalytic.GenSynchronousCycleBoundary
import CollatzAnalytic.GenAPSufficiencyDichotomy

/-!
# Phase 66 (C4): machine-checked registry of `BARRIER_LEDGER.md`

One line per ledger row `B-01` … `B-55`, naming the row's primary Lean theorem. Renaming or
deleting a barrier theorem breaks this file, so the ledger cannot silently drift from the code.
`simulations/barriers/ledger_sync_check.py` checks that every ledger row has a line here and that
the IDs are contiguous. **Append a line here in the same turn as any new ledger row.**
-/

namespace CollatzSynthesis.BarrierRegistry

example := @CollatzLean.minus_cycle_at_5 -- B-01
example := @CollatzLean.five_cycle_at_13 -- B-02
example := @CollatzSynthesis.s_int_inv_six_cycle_iff_integer_cycle -- B-03
example := @CollatzSynthesis.dimH_natRange_eq_zero -- B-04
example := @CollatzSynthesis.conway_fractran_nontrivial_loop_barrier -- B-05
example := @CollatzSynthesis.bulk_density_one_blind_to_bounded_exceptions -- B-06
example := @CollatzSynthesis.no_eight_step_linear_popcount_runs_lyapunov_above_134m -- B-07
example := @CollatzSynthesis.two_circuit_crt_arbitrary_rises_single_fall -- B-08
example := @CollatzSynthesis.no_one_step_two_body_run_gap_lyapunov_above_134m -- B-09
example := @CollatzAnalytic.CyclicShiftHornerResultant.hornerShiftMatrix_det_eq_zero -- B-10
example := @CollatzSynthesis.naf_134217803_witness -- B-11
example := @CollatzSynthesis.no_one_circuit_trough_linear_lyapunov_above_134m -- B-12
example := @CollatzSynthesis.mod_two_pow_ghost_plus_one_loop -- B-13
example := @CollatzLean.uniform_not_stationary_all_mod_three_pow -- B-14
example := @CollatzSynthesis.continuous_collatz_spurious_fixed_point_barrier -- B-15
example := @CollatzSynthesis.no_symmetric_base6_lyapunov_above_threshold -- B-16
example := @CollatzSynthesis.no_positive_spectral_binPoly_lyapunov_above_threshold -- B-17
example := @CollatzAnalytic.KoopmanMomentBarrier.c19_rational_koopman_ghost_barrier -- B-18
example := @CollatzSynthesis.no_unit_circle_modulus_lyapunov_above_threshold -- B-19
example := @CollatzLean.base3Sum_three_mul_sub_one_of_mod3_ne_zero -- B-20
example := @CollatzAnalytic.CoarseQuasiOrbitBarrier.c19_coarse_integer_quasi_cycle_barrier -- B-21
example := @CollatzLean.wangTorus_int_edge_coboundary_eq_zero -- B-22
example := @CollatzSynthesis.no_one_step_unclamped_wide_tight_gap_lyapunov_above_134m -- B-23
example := @CollatzAnalytic.MultiTermSUnitCluster.local_prime_s_unit_obstruction_barrier_295 -- B-24
example := @CollatzAnalytic.EffectiveMultiTermSUnit.ideal_span_two_sub_X_cycle_collapse -- B-25
example := @CollatzAnalytic.EffectiveMultiTermSUnit.corvaja_zannier_vanishing_subsum_barrier -- B-26
example := @CollatzSynthesis.no_one_step_joint_base2_base3_local_lyapunov_above_134m -- B-27
example := @CollatzSynthesis.no_multi_step_joint_base2_base3_local_lyapunov_above_134m -- B-28
example := @CollatzSynthesis.no_streak_burnout_popcount_lyapunov_above_134m -- B-29
example := @CollatzAnalytic.GaloisResultantDivisibility.all_roots_galois_divisibility_is_classical -- B-30
example := @CollatzSynthesis.overflow_output_surjective -- B-31
example := @CollatzSynthesis.erdos_base3_stokes_moment_barrier -- B-32
example := @CollatzSynthesis.ScalePeelCompletenessBarrier.scalePeel_small_residual_iff_not_dvd -- B-33
example := @CollatzSynthesis.overflow_bounded_valuation_residue_free -- B-34
example := @CollatzSynthesis.poly_cone_positivity_blind_to_integrality -- B-35
example := @CollatzAnalytic.CyclotomicWordCDivisibility.cyclotomic_phi2_wordC_barrier_family -- B-36
example := @CollatzAnalytic.ModularWordCValuationBarrier.f2_family_partial_modulus_barrier -- B-37
example := @CollatzSynthesis.erdos_fixed_depth_trit_barrier -- B-38
example := @CollatzSynthesis.no_finite_horizon_refutation -- B-39
example := @CollatzAnalytic.KappaScalingMetaBarrier.kappa_scaling_meta_barrier_any_measure -- B-40
example := @CollatzSynthesis.no_twoAdic_class_filter_separates -- B-41
example := @CollatzSynthesis.tilt_fibre_sign_blind_barrier -- B-42
example := @CollatzSynthesis.overflow_multi_walk_realizable -- B-43
example := @CollatzAnalytic.HigherOrderHornerSyzygyBarrier.horner_multishift_pade_amplification_barrier -- B-44
example := @CollatzSynthesis.SymbolicConveyorBeltBarrier.conveyor_belt_no_monotone_runs_window_lyapunov -- B-45
example := @CollatzAnalytic.SengeStrausThreeTwo.five_term_senge_straus_dual_lte_unbounded_barrier -- B-46
example := @CollatzSynthesis.NarrowSpreadSwapBarrier.narrow_spread_unbounded_swap_barrier -- B-47
example := @CollatzSynthesis.MacroClusterSplittingBarrier.clusterTape_erasure_blind_to_onesRuns_splitting_barrier -- B-48
example := @CollatzSynthesis.TopJacobsthalUnzipBarrier.top_jacobsthal_carry_unzip_gapSum_barrier -- B-49
example := @CollatzSynthesis.PeriodicTopGapLoopBarrier.periodic_top_and_gapSum_nonabsorbing_barrier -- B-50
example := @CollatzSynthesis.BooleanHenselPrefixBarrier.boolean_hensel_subhorizon_indistinguishability_barrier -- B-51
example := @CollatzSynthesis.RungeMiddleDesertClamp.runge_middle_desert_ghost_telescoping_barrier -- B-52
example := @CollatzSynthesis.KarpCycleSlopeBarrier.karp_cycle_slope_kirchhoff_barrier -- B-53
example := @CollatzSynthesis.StagedValuationMirrorBarrier.staged_valuation_mirror_barrier -- B-54
example := @CollatzSynthesis.SubhorizonBiRadixPincherBarrier.subhorizon_single_vertex_biradix_pincher_barrier -- B-55
example := @CollatzSynthesis.MyhillWindowGhostBarrier.myhill_dissonance_partial_window_ghost_barrier -- B-56
example := @CollatzSynthesis.PauliBooleanCarryBarrier.pauli_degree2_mccormick_and_nullstellensatz_barrier -- B-57
example := @CollatzSynthesis.CausalConeLPBarrier.causal_cone_lp_fractional_mimic_barrier -- B-58
example := @CollatzSynthesis.DharBurningCoreBarrier.dhar_burning_recurrent_core_above_2_28 -- B-59
example := @CollatzSynthesis.KrawtchoukReversalBarrier.krawtchouk_reversal_blind_to_integrality_barrier -- B-60
example := @CollatzSynthesis.SubFullBiRadixGhostBarrier.subfull_biradix_above_den_ghost_barrier -- B-61
example := @CollatzSynthesis.SingleExcursionPlateauBarrier.single_excursion_plateau_log_area_barrier -- B-62
example := @CollatzSynthesis.CylinderPauliRLTLift.free_word_level2_sherali_adams_cylinder_barrier -- B-63
example := @CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier.aperiodic_delta_two_spread_lt_four_ghost_barrier -- B-64
example := @CollatzSynthesis.BiRadixBroxCascadeBarrier.biradix_crt_brox_cascade_realizability_barrier -- B-65
example := @CollatzSynthesis.PositiveEntropyDeltaTwoBarrier.positive_entropy_delta_two_self_shift_barrier -- B-66
example := @CollatzSynthesis.AsyncSmoothDetEvaderBarrier.async_smooth_det_submodulus_evader_barrier -- B-67
example := @CollatzSynthesis.CFTowerRenormBarrier.cf_tower_renorm_and_high_multiplier_evader_barrier -- B-68
example := @CollatzSynthesis.CylinderLasserre2SDPBarrier.free_word_lasserre_level2_sdp_cylinder_barrier_28_3_16 -- B-69
example := @CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.fixed_lookahead_mahler_shift_pigeonhole_barrier -- B-70
example := @CollatzSynthesis.GL3FrozenPivotBarrier.gl3_frozen_pivot_non_smooth_and_syzygy_barrier -- B-71
example := @CollatzSynthesis.DifferenceDispersionBarrier.matched_difference_short_chain_barrier -- B-72
example := @CollatzSynthesis.CircularDeltaTwoSparseSeedBarrier.circular_delta_two_single_seed_sparsity_barrier -- B-73
example := @CollatzSynthesis.CylinderDegree3AdderBarrier.free_word_degree3_local_adder_cylinder_barrier -- B-74
example := @CollatzAnalytic.GenSynchronousCycleBoundary.three_x_plus_seven_nonconstant_synchronous_cycle -- B-75
example := @CollatzAnalytic.GenAPSufficiencyDichotomy.three_x_plus_five_stratum_cycle_separation -- B-76

end CollatzSynthesis.BarrierRegistry
