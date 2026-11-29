import CollatzSynthesis.CarryWangConeV7
import CollatzSynthesis.ConeKillSwitchAuditV8
import CollatzAnalytic.UniformSpreadCycleExclusion
import CollatzAnalytic.BoundedOnesRunsCycle

/-!
# Phase 68: `CarryWangCone` v8 — v7 plus the uniform-in-`m` cycle laws and the five-case audit

v8 wraps the v7 cone without changing it and adds two things from Phase 67–68:

* `UniformCycleLaws`: the two cycle exclusions that hold for **every** period, with no sieve
  floor and no `m` bound. `spread_gt_three` (every nontrivial shortcut cycle has two vertices
  with ratio above `3`) and `ones_runs` (no nontrivial Syracuse cycle keeps `onesRuns ≤ 2` on
  every vertex).
* `audit5`: the four-foil audit plus the odd-shift case `3n + 13`
  (`ConeKillSwitchAuditV8.lean`).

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

/-- **`CarryWangCone` v8**: the v7 cone, the uniform cycle laws, and the five-case audit. -/
structure CarryWangConeV8 (X : ℕ) : Prop where
  base : CarryWangCone X
  uniform : UniformCycleLaws
  audit5 : ConeKillSwitchAudit5

/-- The v8 cone at any verified sieve floor. -/
theorem carryWangConeV8_of_sieveFloor (X : ℕ) (hfloor : SieveFloor X) : CarryWangConeV8 X where
  base := carryWangCone_of_sieveFloor X hfloor
  uniform :=
    ⟨@CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three,
      @CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two⟩
  audit5 := cone_audit_five_cases

/-- **The kernel-certified v8 cone at floor `2^28`.** -/
theorem carryWangConeV8_two_pow_28 : CarryWangConeV8 (2 ^ 28) :=
  carryWangConeV8_of_sieveFloor (2 ^ 28) sieveFloor_two_pow_28

/-- Field access by name at a vertex above `2^27`: the v7 overflow law through `base`, and the
    blind odd-shift bundle through `audit5`. -/
example : 2 ^ 27 < 2 ^ 28 + 1 ∧
    genSyrStep 3 false (2 ^ 28 + 1) < 2 ^ 28 + 1 ∧
    genSyrStepD 3 13 false (2 ^ 28 + 1) < 2 ^ 28 + 1 :=
  ⟨by decide, carryWangConeV8_two_pow_28.base.overflow.mod4_drop _ (by decide) (by decide),
    carryWangConeV8_two_pow_28.audit5.odd_shift.object_one_blind.mod4_drop _ (by decide)
      (by decide)⟩

/-- The uniform spread law used through the cone: a cycle whose vertices all lie within a
    factor `3` of each other is trivial. -/
example (S x : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hspread : ∀ i j, iterShortcut i x ≤ 3 * iterShortcut j x) : x = 1 ∨ x = 2 := by
  by_contra hne
  obtain ⟨i, j, hij⟩ := carryWangConeV8_two_pow_28.uniform.spread_gt_three S x hS hx hcyc hne
  exact absurd (hspread i j) (Nat.not_le.mpr hij)

#print axioms carryWangConeV8_of_sieveFloor
#print axioms carryWangConeV8_two_pow_28

end CollatzSynthesis
