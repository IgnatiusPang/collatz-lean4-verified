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
import CollatzAnalytic.GaloisResultantDivisibility
import CollatzAnalytic.CycleSUnitNonDegeneracy
import CollatzAnalytic.UniformSpreadCycleExclusion
import CollatzAnalytic.BoundedOnesRunsCycle
import CollatzAnalytic.BoundedOnesRunsThree
import CollatzAnalytic.TightUnifiedKSwapClosure
import CollatzAnalytic.SengeStrausTwoTwo
import CollatzAnalytic.UnconditionalCycles
import CollatzLean.OverflowDropShield20

/-!
# `BiRadixCarrySystem`: the canonical bi-radix `(2, 3)` carry object

This is the single, current version of the object. Earlier versions are in git history: the
Prop bundles v7 (Phase 66) and v8 (Phase 68–69) were folded into this file in Phase 73. The data
state and the cross-fibre theorems it is built on are in `BiRadixState`, `BiRadixBinaryFibre`, `BiRadixRound2Laws`
and `BiRadixBridges` (formerly `CarryWangSystem` v3–v6)
(`BinaryCarryState`, `BiRadixState`, the Phase 64 bridges), which are libraries, not versions.

The object has four layers, in the manner of a class.

**1. Data: `BiRadixState`** (in `BiRadixState.lean`; formerly `CarryWangStateV4`). One state holds both radices of a
number: the binary side (signed NAF digits, NAF carry and Wang carry, so `binPoly` and
`bkCarryPoly` are derived) and the ternary side (balanced-ternary digits and their `(3 - X)`
carry), plus counts (bit height, runs, motifs, ternary `2`s, double carries).

* constructor `BiRadixState.ofNat`, accessor `value`;
* fibres `binaryFibre`, `binaryCarry`, `wangCarry`, `ternaryFibre`, `ternaryCarry`, `hamming`;
* the two untilts `untilt2` (`eval 2` of the binary fibre) and `untilt3` (`eval 3` of the
  ternary fibre), and the tilt `tilt2` (reduction of the binary fibre to `𝔽₂[X]`);
* methods `syr` (Syracuse step), `affine` (`n ↦ 3n + 1`) and `orbit`;
* the class invariant `Coherent` with `ofNat_coherent` (every constructed state is coherent),
  the gluing law `Coherent.untilt_glue` (both untilts give the same integer), the step law
  `affine_step` (`3 B(n) + 1 - B(3n + 1) = (2 - X) · wangCarry`) and the tilt law `tilt_step`
  (the tilt of the Breuil–Kisin step is the `𝔽₂[X]` Collatz step).

**2. Interface: law bundles.** Each field's type is exactly the statement of the named theorem
(`type_of%`), so the object cannot drift from its sources. `CarrierLaws` is new: it states the
data-layer laws above as fields.

**3. Map-parametric part and computed audit.** `BiRadixCarrySystemAt q d ±` holds the fields
stated for the general map `n ↦ oddPart (q n ± d)` (the overflow bundle); `parametricFieldAudit`
proves `affine_step` and `window_transfer` blind for every map, `mod4_drop` and `mersenne_shield`
broken at `3n - 1` and `5n + 1`, and the whole parametric part true at `3n + 13`, which has a
primitive cycle. It is the field `parametric_audit`. The dated Phase 61–64 records are the field
`records` (`PhaseRecords`).

**4. Consequences.** `BiRadixCarrySystem.nontrivial_cycle_profile` collects, in one statement,
what the object forces on a nontrivial cycle (above the floor, `3^A < 2^S`, at least `35`
circuits, spread above `3`, no vanishing subsum in the `{2, 3}` `S`-unit cycle equation); `syracuse_cycle_long_runs` adds the runs law, and
`orbit_periodic` lifts a Syracuse cycle to a periodic orbit of coherent states. New fields should
strengthen these consequence theorems.

**Scope.** The object excludes no cycle beyond what its fields state. The data layer is a
lossless re-encoding (coherence), not a new constraint. The perfectoid reading (tilt, untilt,
`(2 - X)` as the kernel generator) is a model for organising the carrier: by `B-25`, `B-30` and
`B-35`, ring quotients by `(2 - X)`, all-roots Galois conditions and positivity cones see no more
than `D ∣ wordC`.
-/

namespace CollatzSynthesis

open CollatzLean Polynomial

/-! ## 1. Data: `BiRadixState` (see `BiRadixState.lean`) -/


/-! ## 2. Interface: law bundles -/

/-- Data-layer laws of the carrier. -/
structure CarrierLaws : Prop where
  coherent : type_of% @BiRadixState.ofNat_coherent
  glue : ∀ s : BiRadixState, s.Coherent → s.untilt2 = s.untilt3
  affine_step : type_of% @BiRadixState.affine_step
  tilt_step : type_of% @BiRadixState.tilt_step
  /-- On the tilt side the Collatz problem is solved (`𝔽₂[X]`). -/
  tilt_dynamics : type_of% @poly_collatz_conjecture
  /-- The tilt forgets the sign of the `+1`; only `θ` sees it (barrier `B-42`). -/
  tilt_sign_blind : type_of% @tilt_stepPoly_sign_blind
  theta_sign : type_of% @theta_separates_sign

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

/-- The three cross-fibre bridges (Phase 64). -/
structure ConeBridges : Prop where
  /-- Bridge 1 (#1 + #4): signed Stokes unit conservation on closed cycles. -/
  stokes_conservation : type_of% @signed_stokes_closed_cycle_unit_conservation
  /-- Bridge 2 (#2 + #3 + #5): all-roots Galois equation, height bound, coprimality, Rhin scale. -/
  galois_sunit : type_of% @cycle_galois_sunit_operator
  /-- Bridge 3 (#1 + #6): the overflow transducer commutes with the exact cluster tape. -/
  overflow_tape : type_of% @overflow_transducer_commutes_iterExact

/-- Cycle laws that hold uniformly in the period. -/
structure UniformCycleLaws : Prop where
  spread_gt_three :
    type_of% @CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three
  ones_runs :
    type_of% @CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two
  ones_runs_three :
    type_of% @CollatzAnalytic.BoundedOnesRunsThree.no_nontrivial_syracuse_cycle_onesRuns_le_three
  k_swap_tight :
    type_of% @CollatzAnalytic.TightUnifiedKSwapClosure.k_swap_all_S_closed_tight_unconditional

/-- The unconditional cycle record: no nontrivial cycle with at most `34` circuits. -/
structure CycleRecordLaws : Prop where
  m_le_34 : type_of% @CollatzAnalytic.no_nontrivial_cycles_le_thirty_four_circuits

/-- Standalone `(2, 3)` exponential-Diophantine laws on the tightened linear-form constant. -/
structure TwoThreeLaws : Prop where
  pillai :
    type_of% @CollatzAnalytic.EffectivePillai23.pillai_effective_max_le_tight
  senge_straus :
    type_of% @CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_iff

/-- The dated Phase 61–64 records, folded into the object. Each is a structure with one named field
per law (`Phase61Record` … `Phase64Record`, `CrossFiberRecord`); the old conjunction theorems are
private to their files. -/
structure PhaseRecords : Prop where
  phase61 : Phase61Record
  phase62 : Phase62Record
  phase63 : Phase63Record
  phase64 : Phase64Record
  cross_fiber : CrossFiberRecord

/-! ## 3. The map-parametric part and its computed audit -/

/-- **The map-parametric part of the object.** The fields whose source theorems are stated for
the general map `n ↦ oddPart (q n ± d)`: the Object #1 overflow bundle. Every other field is
stated for `3n + 1` only. -/
structure BiRadixCarrySystemAt (q dAbs : ℕ) (minus : Bool) : Prop where
  overflow : OverflowLawsD q dAbs minus

/-- **Computed audit of the parametric part.** Each overflow field is either proved for every map
(blind: it cannot separate Collatz from any foil) or proved to break at a foil, and the whole
parametric part is proved to hold at `3n + 13`, which has a primitive cycle. -/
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
  /-- The Collatz instance. -/
  collatz : BiRadixCarrySystemAt 3 1 false
  /-- The parametric part fails at `3n - 1` and at `5n + 1`. -/
  minus_one : ¬ BiRadixCarrySystemAt 3 1 true
  five_plus : ¬ BiRadixCarrySystemAt 5 1 false
  /-- **Blind at `3n + 13`:** the whole parametric part holds there, and `3n + 13` has the
  primitive cycle through `211`. So no argument using only these fields excludes cycles. -/
  thirteen_blind : BiRadixCarrySystemAt 3 13 false ∧ IsPrimitiveCycleD 3 13 false 5 211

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
  collatz := ⟨overflowLawsD_three_plus_one⟩
  minus_one := fun h => not_overflowLawsD_three_minus_one h.overflow
  five_plus := fun h =>
    not_overflowLaws_five_plus ((overflowLawsD_one_iff 5 false (by decide)).mp h.overflow)
  thirteen_blind := ⟨⟨overflowLawsD_three_plus_of_mod_twelve 13 (by decide)⟩,
    oddShiftFoil_thirteen.cycles.1⟩

/-! ## 4. The object -/

/-- **`BiRadixCarrySystem`** at verified floor `X`: the carrier laws, the seven object bundles,
the bridges, the uniform cycle laws and the record, the `(2, 3)` laws, the `W = 20` shield, the
odd-shift harness and the five-case kill-switch audit. -/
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
  uniform : UniformCycleLaws
  record : CycleRecordLaws
  two_three : TwoThreeLaws
  shield20 : type_of% @cycle_min_mod_two_pow_20_overflow_unshielded
  odd_shift : OddShiftRegression
  audit : ConeKillSwitchAudit5
  parametric_audit : ParametricFieldAudit
  records : PhaseRecords

/-- Any verified sieve floor yields the object. -/
theorem biRadixCarrySystem_of_sieveFloor (X : ℕ) (hfloor : SieveFloor X) :
    BiRadixCarrySystem X where
  carrier := ⟨@BiRadixState.ofNat_coherent, fun _ h => h.untilt_glue, @BiRadixState.affine_step,
    @BiRadixState.tilt_step, @poly_collatz_conjecture, @tilt_stepPoly_sign_blind, @theta_separates_sign⟩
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
  uniform :=
    ⟨@CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three,
      @CollatzAnalytic.BoundedOnesRunsCycle.no_nontrivial_syracuse_cycle_onesRuns_le_two,
      @CollatzAnalytic.BoundedOnesRunsThree.no_nontrivial_syracuse_cycle_onesRuns_le_three,
      @CollatzAnalytic.TightUnifiedKSwapClosure.k_swap_all_S_closed_tight_unconditional⟩
  record := ⟨@CollatzAnalytic.no_nontrivial_cycles_le_thirty_four_circuits⟩
  two_three :=
    ⟨@CollatzAnalytic.EffectivePillai23.pillai_effective_max_le_tight,
      @CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_iff⟩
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
  ⟨(overflowLawsD_one_iff 3 false (by decide)).mpr h.overflow⟩

/-- **Cycle profile.** What the object forces on a nontrivial closed circuit chain through `x`:
`x` lies above the floor, the word has `3^A < 2^S`, there are at least `35` circuits, and two
vertices of the cycle differ by a factor above `3`, and the grouped `{2, 3}` `S`-unit cycle equation
has no vanishing subsum (sign lock). -/
theorem nontrivial_cycle_profile {X : ℕ} (h : BiRadixCarrySystem X) (cs : List (ℕ × ℕ)) (x : ℕ)
    (hne : cs ≠ []) (hx : 1 ≤ x) (hv : ValidCircuits cs x)
    (hcyc : iterShortcut (totalStepsCircuits cs) x = x) (hnt : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    X + 1 ≤ x ∧ 3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧ 35 ≤ cs.length ∧
      (∃ i j, 3 * iterShortcut j x < iterShortcut i x) ∧
      ¬ CollatzAnalytic.EffectiveMultiTermSUnit.HasVanishingSubsum
        (CollatzAnalytic.CycleSUnitNonDegeneracy.circuitCycleSUnitTerms cs x) := by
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
  refine ⟨(h.envelope.floor cs x hne hx hv hcyc hnt).2, hratio, ?_,
    h.uniform.spread_gt_three _ x hS hx hcyc (fun h12 => hnt (by tauto)), hsign⟩
  by_contra hlen
  exact hnt (h.record.m_le_34 cs x hne (by omega) hx hv hcyc)

/-- **Runs law through the object.** Every nontrivial Syracuse cycle has a vertex with at least
three runs of ones. -/
theorem syracuse_cycle_long_runs {X : ℕ} (h : BiRadixCarrySystem X) (n p : ℕ) (hodd : n % 2 = 1)
    (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n) (hn : n ≠ 1) :
    ∃ k, 2 < onesRuns (iterSyracuse k n) := by
  by_contra hall
  push Not at hall
  exact hn (h.uniform.ones_runs n p hodd hp hcyc hall)

/-- **Four-runs law through the object (Phase 74 Track 1).** Every nontrivial Syracuse cycle has
a vertex with at least four runs of ones. -/
theorem syracuse_cycle_four_runs {X : ℕ} (h : BiRadixCarrySystem X) (n p : ℕ) (hodd : n % 2 = 1)
    (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n) (hn : n ≠ 1) :
    ∃ k, 3 < onesRuns (iterSyracuse k n) := by
  by_contra hall
  push Not at hall
  exact hn (h.uniform.ones_runs_three n p hodd hp hcyc hall)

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

end BiRadixCarrySystem

/-! ## 6. Non-vacuity above `2^27` -/

/-- The carrier and its laws at a state above `2^27`: coherence, gluing and the step law. -/
example : (BiRadixState.ofNat (2 ^ 28 + 1)).value = 2 ^ 28 + 1 ∧ 2 ^ 27 < 2 ^ 28 + 1 ∧
    (BiRadixState.ofNat (2 ^ 28 + 1)).untilt2 = (BiRadixState.ofNat (2 ^ 28 + 1)).untilt3 ∧
    (BiRadixState.ofNat (2 ^ 28 + 1)).untilt2 = 2 ^ 28 + 1 :=
  ⟨rfl, by decide,
    biRadixCarrySystem_two_pow_28.carrier.glue _ (biRadixCarrySystem_two_pow_28.carrier.coherent _),
    by rw [(biRadixCarrySystem_two_pow_28.carrier.coherent _).untilt2_eq]; norm_num⟩

/-- Field access by name above `2^27`: the overflow law and the blind odd-shift bundle. -/
example : 2 ^ 27 < 2 ^ 28 + 1 ∧
    genSyrStep 3 false (2 ^ 28 + 1) < 2 ^ 28 + 1 ∧
    genSyrStepD 3 13 false (2 ^ 28 + 1) < 2 ^ 28 + 1 :=
  ⟨by decide, biRadixCarrySystem_two_pow_28.overflow.mod4_drop _ (by decide) (by decide),
    biRadixCarrySystem_two_pow_28.audit.odd_shift.object_one_blind.mod4_drop _ (by decide)
      (by decide)⟩

/-- The computed audit used through the object: the parametric part holds at `3n + 13`, which has
a primitive cycle, while `mersenne_shield` breaks at `3n - 1` above `2^27`. -/
example : BiRadixCarrySystemAt 3 13 false ∧ IsPrimitiveCycleD 3 13 false 5 211 ∧
    2 ^ 27 < 357913941 ∧ genNumD 3 1 true 357913941 = 2 * (2 ^ 29 - 1) :=
  ⟨biRadixCarrySystem_two_pow_28.parametric_audit.thirteen_blind.1,
    biRadixCarrySystem_two_pow_28.parametric_audit.thirteen_blind.2, by decide,
    biRadixCarrySystem_two_pow_28.parametric_audit.mersenne_shield_breaks.1⟩

/-- The uniform spread law used through the object. -/
example (S x : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hspread : ∀ i j, iterShortcut i x ≤ 3 * iterShortcut j x) : x = 1 ∨ x = 2 := by
  by_contra hne
  obtain ⟨i, j, hij⟩ := biRadixCarrySystem_two_pow_28.uniform.spread_gt_three S x hS hx hcyc hne
  exact absurd (hspread i j) (Nat.not_le.mpr hij)

/-- The `(2, 3)` laws used through the object: `36` is the largest number with at most two
binary ones and base-3 digit sum at most two. -/
example (n : ℕ) (h2 : popcount n ≤ 2) (h3 : base3Sum n ≤ 2) : n ≤ 36 := by
  have h := (biRadixCarrySystem_two_pow_28.two_three.senge_straus n).mp ⟨h2, h3⟩
  revert h; unfold CollatzAnalytic.SengeStrausTwoTwo.sengeStrausDigitList; intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The uniform `K = 3` runs law used through the object (Phase 74 Track 1). -/
example (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p) (hcyc : iterSyracuse p n = n)
    (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 3) : n = 1 :=
  biRadixCarrySystem_two_pow_28.uniform.ones_runs_three n p hodd hp hcyc hruns

/-- The tight `k`-swap law (`k ≤ 9`) used through the object (Phase 74 Track 2). -/
example (S r : ℕ) (x : ℕ → ℕ) (hx_nontriv : ∃ n, 2 < x n) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per_x : ∀ n, x (n + S) = x n) (w : ℕ → Bool) (h_per_w : ∀ n, w (n + S) = w n)
    (h_step : ∀ n, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w n) (x n) (x (n + 1)))
    (h_mode : CollatzAnalytic.TightUnifiedKSwapClosure.KSwapTightUnconditionalMode S r w) :
    False :=
  biRadixCarrySystem_two_pow_28.uniform.k_swap_tight S r x hx_nontriv hx_pos h_per_x w h_per_w h_step
    h_mode

end CollatzSynthesis

#print axioms CollatzSynthesis.BiRadixState.ofNat_coherent
#print axioms CollatzSynthesis.BiRadixState.affine_step
#print axioms CollatzSynthesis.BiRadixState.tilt_step
#print axioms CollatzSynthesis.BiRadixState.orbit_periodic
#print axioms CollatzSynthesis.parametricFieldAudit
#print axioms CollatzSynthesis.biRadixCarrySystem_of_sieveFloor
#print axioms CollatzSynthesis.biRadixCarrySystem_two_pow_28
#print axioms CollatzSynthesis.BiRadixCarrySystem.nontrivial_cycle_profile
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_long_runs
#print axioms CollatzSynthesis.BiRadixCarrySystem.syracuse_cycle_four_runs
#print axioms CollatzSynthesis.BiRadixCarrySystem.periodic_k_swap_tight
#print axioms CollatzSynthesis.BiRadixCarrySystem.cycle_orbit_glued
