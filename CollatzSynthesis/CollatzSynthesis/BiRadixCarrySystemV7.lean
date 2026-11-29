import CollatzSynthesis.ConeKillSwitchAudit
import CollatzSynthesis.MixedWordRenormalization
import CollatzSynthesis.RadixCorrelationEnergy
import CollatzSynthesis.SignedBivariateCarryStokes
import CollatzAnalytic.GaloisResultantDivisibility
import CollatzAnalytic.CycleSUnitNonDegeneracy

/-!
# Phase 66 (C5): `BiRadixCarrySystem` v7 — composed law bundles with named fields

v3–v6 ended in one anonymous conjunction per version. v7 composes seven object bundles and one
bridge bundle; every field has a name, so adding a law is one field and one proof.

* Objects #1 and #7 talk about `ℕ`-dynamics and size: `CollatzLean.OverflowLaws 3 false`
  (parameterised by the map, see `CollatzLean/GenAffineStep.lean`) and
  `CollatzLean.ExcursionEnvelopeLaws X` (parameterised by the verified floor).
* Objects #2–#6 are bundled here. Each field's type is **exactly** the statement of the named
  existing theorem (`type_of%`), so v7 re-exports and cannot drift from v3–v6.
* `ConeBridges` holds the three cross-fiber bridges of Phase 64.
* `audit` carries the four-foil verdict `ConeKillSwitchAudit`.

`biRadixCarrySystem_two_pow_28` is the kernel-certified instance at floor `2^28`.

**Scope:** organisation only. No field is a new theorem, and the cone excludes no cycle beyond
what its fields already state. Constants and certificates live in the instance proofs.
-/

namespace CollatzSynthesis

open CollatzLean

/-- Object #2: mixed-word `(2 - X)` renormalisation / Hasse calculus. -/
structure RenormLaws : Prop where
  second_moment : type_of% @mixed_word_bk_second_derivative_moment
  carry_nonneg : type_of% @mixedBkCarryPoly_nonnegCoeff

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

/-- Object #5: `{2, 3}` `S`-unit engine (peel invariance and sign lock). -/
structure SUnitLaws : Prop where
  peel_dvd_iff : type_of% @CollatzAnalytic.EffectiveMultiTermSUnit.scalePeel_dvd_iff
  sign_lock : type_of%
    @CollatzAnalytic.CycleSUnitNonDegeneracy.valid_circuit_cycle_sunit_no_vanishing_subsum

/-- Object #6: bit-cluster collision calculus. -/
structure ClusterTapeLaws : Prop where
  streak_burnout : type_of% @rising_streak_burnout
  tape_sound : type_of% @clusterTape_iterExact_sound

/-- The three cross-fiber bridges. -/
structure ConeBridges : Prop where
  /-- Bridge 1 (#1 + #4): signed Stokes unit conservation on closed cycles. -/
  stokes_conservation : type_of% @signed_stokes_closed_cycle_unit_conservation
  /-- Bridge 2 (#2 + #3 + #5): all-roots Galois equation, height bound, coprimality, Rhin scale. -/
  galois_sunit : type_of% @cycle_galois_sunit_operator
  /-- Bridge 3 (#1 + #6): the overflow transducer commutes with the exact cluster tape. -/
  overflow_tape : type_of% @overflow_transducer_commutes_iterExact

/-- **`BiRadixCarrySystem` v7** at verified floor `X`. -/
structure BiRadixCarrySystem (X : ℕ) : Prop where
  overflow : OverflowLaws 3 false
  renorm : RenormLaws
  galois : GaloisWordLaws
  energy : RadixEnergyLaws
  sunit : SUnitLaws
  cluster : ClusterTapeLaws
  envelope : ExcursionEnvelopeLaws X
  bridges : ConeBridges
  audit : ConeKillSwitchAudit

/-- Any verified sieve floor yields the cone. -/
theorem biRadixCarrySystem_of_sieveFloor (X : ℕ) (hfloor : SieveFloor X) : BiRadixCarrySystem X where
  overflow := overflowLaws_three_plus
  renorm := ⟨@mixed_word_bk_second_derivative_moment, @mixedBkCarryPoly_nonnegCoeff⟩
  galois := ⟨@CollatzAnalytic.GaloisResultantDivisibility.galois_ideal_iff_dvd_wordC,
    @CollatzAnalytic.GaloisCycleHeightBounds.galois_cycle_roots_off_unit_circle⟩
  energy := ⟨@foil_complete_joint_23_cycle_rigidity, @carry_deficiency_cycle_exclusion⟩
  sunit := ⟨@CollatzAnalytic.EffectiveMultiTermSUnit.scalePeel_dvd_iff,
    @CollatzAnalytic.CycleSUnitNonDegeneracy.valid_circuit_cycle_sunit_no_vanishing_subsum⟩
  cluster := ⟨@rising_streak_burnout, @clusterTape_iterExact_sound⟩
  envelope := excursionEnvelopeLaws_of_sieveFloor X hfloor
  bridges := ⟨@signed_stokes_closed_cycle_unit_conservation, @cycle_galois_sunit_operator,
    @overflow_transducer_commutes_iterExact⟩
  audit := cone_separates_all_four_foils

/-- **The kernel-certified cone at floor `2^28`.** -/
theorem biRadixCarrySystem_two_pow_28 : BiRadixCarrySystem (2 ^ 28) :=
  biRadixCarrySystem_of_sieveFloor (2 ^ 28) sieveFloor_two_pow_28

/-- Field access by name: the size object's floor applied through the cone, at a vertex above
    `2^27` (non-vacuity of the composed instance). -/
example : 2 ^ 27 < 2 ^ 28 + 1 ∧
    genSyrStep 3 false (2 ^ 28 + 1) < 2 ^ 28 + 1 :=
  ⟨by decide, biRadixCarrySystem_two_pow_28.overflow.mod4_drop _ (by decide) (by decide)⟩

end CollatzSynthesis
