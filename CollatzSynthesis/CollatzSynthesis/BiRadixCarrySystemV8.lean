/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.BiRadixCarrySystemV7
import CollatzSynthesis.ConeKillSwitchAuditV8
import CollatzAnalytic.UniformSpreadCycleExclusion
import CollatzAnalytic.BoundedOnesRunsCycle
import CollatzAnalytic.SengeStrausTwoTwo
import CollatzLean.OverflowDropShield20

/-!
# Phase 68–69: `BiRadixCarrySystem` v8 — v7 plus the Phase 67–69 laws and the five-case audit

v8 wraps the v7 cone without changing it and adds, from Phases 67–69:

* `UniformCycleLaws`: the two cycle exclusions that hold for **every** period, with no sieve
  floor and no `m` bound. `spread_gt_three` (every nontrivial shortcut cycle has two vertices
  with ratio above `3`) and `ones_runs` (no nontrivial Syracuse cycle keeps `onesRuns ≤ 2` on
  every vertex).
* `audit5`: the four-foil audit plus the odd-shift case `3n + 13`
  (`ConeKillSwitchAuditV8.lean`).
* `TwoThreeLaws` (Phase 69A): the standalone `(2, 3)` results on the tightened `κ = 14` constant
  `15 * 10 ^ 55`: the effective Pillai bound `max x y ≤ 2 log₂ c + 376` and the complete
  classification of `popcount n ≤ 2 ∧ base3Sum n ≤ 2`.
* `shield20`: the `W = 20` overflow-drop shield for cycle minima, and `odd_shift`: the odd-shift
  regression harness of `GenAffineStepOddD`.

Each field's type is exactly the statement of the named theorem (`type_of%`).

**Scope:** organisation only. No field is a new theorem. The two uniform laws exclude small
word classes (spread `≤ 3` forces a balanced word); they do not move the `m ≤ 34` record.
-/

namespace CollatzSynthesis

open CollatzLean

/-- Cycle laws that hold uniformly in the period. -/
structure UniformCycleLaws : Prop where
  spread_gt_three :
    type_of% @CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three
  ones_runs :
    type_of% @CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two

/-- Standalone `(2, 3)` exponential-Diophantine laws on the tightened linear-form constant. -/
structure TwoThreeLaws : Prop where
  pillai :
    type_of% @CollatzAnalytic.EffectivePillai23.pillai_effective_max_le_tight
  senge_straus :
    type_of% @CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_iff

/-- **`BiRadixCarrySystem` v8**: the v7 cone, the uniform cycle laws, the `(2, 3)` laws, the `W = 20`
    shield, the odd-shift harness, and the five-case audit. -/
structure BiRadixCarrySystemV8 (X : ℕ) : Prop where
  base : BiRadixCarrySystem X
  uniform : UniformCycleLaws
  two_three : TwoThreeLaws
  shield20 : type_of% @cycle_min_mod_two_pow_20_overflow_unshielded
  odd_shift : OddShiftRegression
  audit5 : ConeKillSwitchAudit5

/-- The v8 cone at any verified sieve floor. -/
theorem biRadixCarrySystemV8_of_sieveFloor (X : ℕ) (hfloor : SieveFloor X) : BiRadixCarrySystemV8 X where
  base := biRadixCarrySystem_of_sieveFloor X hfloor
  uniform :=
    ⟨@CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three,
      @CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two⟩
  two_three :=
    ⟨@CollatzAnalytic.EffectivePillai23.pillai_effective_max_le_tight,
      @CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_iff⟩
  shield20 := @cycle_min_mod_two_pow_20_overflow_unshielded
  odd_shift := oddShift_regression
  audit5 := cone_audit_five_cases

/-- **The kernel-certified v8 cone at floor `2^28`.** -/
theorem biRadixCarrySystemV8_two_pow_28 : BiRadixCarrySystemV8 (2 ^ 28) :=
  biRadixCarrySystemV8_of_sieveFloor (2 ^ 28) sieveFloor_two_pow_28

/-- Field access by name at a vertex above `2^27`: the v7 overflow law through `base`, and the
    blind odd-shift bundle through `audit5`. -/
example : 2 ^ 27 < 2 ^ 28 + 1 ∧
    genSyrStep 3 false (2 ^ 28 + 1) < 2 ^ 28 + 1 ∧
    genSyrStepD 3 13 false (2 ^ 28 + 1) < 2 ^ 28 + 1 :=
  ⟨by decide, biRadixCarrySystemV8_two_pow_28.base.overflow.mod4_drop _ (by decide) (by decide),
    biRadixCarrySystemV8_two_pow_28.audit5.odd_shift.object_one_blind.mod4_drop _ (by decide)
      (by decide)⟩

/-- The uniform spread law used through the cone: a cycle whose vertices all lie within a
    factor `3` of each other is trivial. -/
example (S x : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hspread : ∀ i j, iterShortcut i x ≤ 3 * iterShortcut j x) : x = 1 ∨ x = 2 := by
  by_contra hne
  obtain ⟨i, j, hij⟩ := biRadixCarrySystemV8_two_pow_28.uniform.spread_gt_three S x hS hx hcyc hne
  exact absurd (hspread i j) (Nat.not_le.mpr hij)

/-- The `(2, 3)` laws used through the cone: `36 = 2^5 + 2^2 = 3^3 + 3^2` is the largest number
    with at most two binary ones and base-3 digit sum at most two. -/
example (n : ℕ) (h2 : popcount n ≤ 2) (h3 : base3Sum n ≤ 2) : n ≤ 36 := by
  have h := (biRadixCarrySystemV8_two_pow_28.two_three.senge_straus n).mp ⟨h2, h3⟩
  revert h; unfold CollatzAnalytic.SengeStrausTwoTwo.sengeStrausDigitList; intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

#print axioms biRadixCarrySystemV8_of_sieveFloor
#print axioms biRadixCarrySystemV8_two_pow_28

end CollatzSynthesis
