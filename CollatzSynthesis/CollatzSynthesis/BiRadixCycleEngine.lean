/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.BiRadixState
import CollatzSynthesis.ConeKillSwitchAuditV8
import CollatzSynthesis.ErdosBase3MomentBarrier
import CollatzSynthesis.MahlerTwoAdicItinerary
import CollatzAnalytic.CyclicShiftHornerResultant
import CollatzAnalytic.CubicShiftHornerResultant
import CollatzAnalytic.BoundedOnesRunsThree
import CollatzAnalytic.BoundedOnesRunsFour
import CollatzAnalytic.BoundedOnesRunsFive
import CollatzAnalytic.OneSwapAndTightCycleLaws
import CollatzAnalytic.SengeStrausTwoTwo
import CollatzAnalytic.SengeStrausPopcountThree

/-!
# `BiRadixCycleEngine`: Closed-Orbit Carrier, Symbolic Pattern Layer & Extended Parametric Audit

Implements the supporting engine for the four upgrades to `BiRadixCarrySystem`:

1. **Closed-Orbit Multi-Shift Carrier (`BiRadixCycleOrbit`, `MultiShiftOrbitLaws`):**
   Bundles an `S`-periodic orbit of coherent, `{2, 3, ∞}`-clamped `BiRadixState`s together with
   its cyclic-shift Horner prefix syzygy (`wordC_cyclic_shift_horner_syzygy`), quadratic
   `2 × 2` circulant divisibility (`D^2 ∣ det`, `det > 0`), and cubic `3 × 3` circulant dichotomy
   (`D^3 ∣ det`, `det > 0`).
2. **Symbolic Block-Transducer Layer (`SymbolicPatternLaws`):**
   Exposes the `SymSeg` (`fix b | var b`) symbolic pattern transducer invariants and finite
   `onesRuns ≤ 3` exit theorem from `CollatzAnalytic.BoundedOnesRunsThree`.
3. **Map-Parametric Cycle Bundles (`SymbolicRunLawsD`, `CycleIntegralityClampD`):**
   Extends `BiRadixCarrySystemAt q dAbs minus` beyond `OverflowLawsD`, proving that:
   - `3n + 1` satisfies all three (`BiRadixCarrySystemAt 3 1 false`),
   - `3n - 1` (`5, 17`), `5n + 1` (`13, 17`), and `3n + 13` (`211`) all fail `BiRadixCarrySystemAt`
     (turning `ParametricFieldAudit` into a live 5-case typechecker gate that rejects `3n + 13`).
-/

namespace CollatzSynthesis

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.CubicShiftHornerResultant
open CollatzAnalytic.BoundedOnesRunsThree
open CollatzAnalytic.BoundedOnesRunsFour
open CollatzAnalytic.BoundedOnesRunsFive

/-! ## 1. Closed-Orbit Multi-Shift Carrier (`BiRadixCycleOrbit`) -/

/-- A closed `S`-periodic Collatz orbit lifted to coherent, `{2, 3, ∞}`-clamped `BiRadixState`s
together with its binary step word `w : ℕ → Bool`. -/
structure BiRadixCycleOrbit (S : ℕ) where
  states : ℕ → BiRadixState
  w : ℕ → Bool
  hS : 1 ≤ S
  coherent : ∀ k, (states k).Coherent
  pos : ∀ k, 1 ≤ (states k).value
  periodic_state : ∀ k, states (k + S) = states k
  periodic_word : ∀ k, w (k + S) = w k
  step : ∀ k, IsCollatzStep (w k) (states k).value (states (k + 1)).value

namespace BiRadixCycleOrbit

private theorem isCollatzStep_shortcutStep (n : ℕ) :
    IsCollatzStep (decide (n % 2 = 1)) n (shortcutStep n) := by
  unfold IsCollatzStep shortcutStep
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hdec : decide (n % 2 = 1) = false := by simp [h0]
    rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, h0]
    refine ⟨Nat.even_iff.mpr h0, ?_⟩
    omega
  · have hdec : decide (n % 2 = 1) = true := by simp [h1]
    rw [hdec]
    simp only [↓reduceIte]
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    refine ⟨Nat.odd_iff.mpr h1, ?_⟩
    omega

/-- Lift any `S`-periodic positive shortcut cycle (`1 ≤ S`, `1 ≤ x`, `iterShortcut S x = x`)
to a coherent `BiRadixCycleOrbit S`. -/
noncomputable def ofShortcutCycle {S x : ℕ} (hS : 1 ≤ S) (hx : 1 ≤ x)
    (hcyc : iterShortcut S x = x) : BiRadixCycleOrbit S where
  states k := BiRadixState.ofNat (iterShortcut k x)
  w k := decide (iterShortcut k x % 2 = 1)
  hS := hS
  coherent k := BiRadixState.ofNat_coherent (iterShortcut k x)
  pos k := iterShortcut_pos k x hx
  periodic_state k := by
    rw [Nat.add_comm k S, iterShortcut_add S k x, hcyc]
  periodic_word k := by
    rw [Nat.add_comm k S, iterShortcut_add S k x, hcyc]
  step k := by
    rw [iterShortcut_add k 1 x]
    exact isCollatzStep_shortcutStep (iterShortcut k x)

/-- Unconditional positivity of odd steps (`1 ≤ A`) and exponential contraction (`3^A < 2^S`)
on any `BiRadixCycleOrbit S`. -/
theorem ones_pos_and_ratio {S : ℕ} (orb : BiRadixCycleOrbit S) :
    1 ≤ onesTotal S orb.w ∧ 3 ^ onesTotal S orb.w < 2 ^ S := by
  have hblk := collatz_block_eq_wordC S orb.w (fun k => (orb.states k).value)
    (fun k _ => orb.step k)
  have hxS : (orb.states S).value = (orb.states 0).value := by
    simpa using congrArg BiRadixState.value (orb.periodic_state 0)
  rw [hxS] at hblk
  have hex : ∃ k < S, orb.w k = true := by
    by_contra hnone
    have hfalse : ∀ k < S, orb.w k = false := by
      intro k hk
      cases hwk : orb.w k with
      | false => rfl
      | true => exact False.elim (hnone ⟨k, hk, hwk⟩)
    have hA0 : onesTotal S orb.w = 0 := by
      unfold onesTotal
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk
      simp [hfalse k (Finset.mem_range.mp hk)]
    have hC0 : wordC S orb.w = 0 := by
      unfold wordC
      apply Finset.sum_eq_zero
      intro k hk
      simp [hfalse k (Finset.mem_range.mp hk)]
    rw [hA0, hC0, pow_zero, one_mul, add_zero] at hblk
    have h2ge : 2 ≤ 2 ^ S :=
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) orb.hS
    have hx0 := orb.pos 0
    have hmul := Nat.mul_le_mul_right (orb.states 0).value h2ge
    omega
  obtain ⟨k0, hk0, hwk0⟩ := hex
  have hA_pos : 1 ≤ onesTotal S orb.w := by
    unfold onesTotal
    exact Finset.card_pos.mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hwk0⟩⟩
  have hC_pos : 1 ≤ wordC S orb.w := by
    unfold wordC
    refine le_trans ?_
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk0))
    simp only [hwk0, ↓reduceIte]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hmul : 3 ^ onesTotal S orb.w * (orb.states 0).value < 2 ^ S * (orb.states 0).value := by
    omega
  exact ⟨hA_pos, (Nat.mul_lt_mul_right (orb.pos 0)).mp hmul⟩

/-- Universal cyclic-shift Horner prefix syzygy on `orb`. -/
theorem horner_syzygy {S : ℕ} (orb : BiRadixCycleOrbit S) (r : ℕ) :
    (2 : ℤ) ^ r * (wordC S (rotateWord r orb.w) : ℤ) -
        (3 : ℤ) ^ onesTotal r orb.w * (wordC S orb.w : ℤ) =
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S orb.w) * (wordC r orb.w : ℤ) :=
  wordC_cyclic_shift_horner_syzygy orb.w orb.periodic_word r

/-- Every vertex along `orb` is glued across radices and satisfies `{2, 3, ∞}` height clamping. -/
theorem glued_and_clamped {S : ℕ} (orb : BiRadixCycleOrbit S) (k : ℕ) :
    (orb.states k).untilt2 = (orb.states k).untilt3 ∧
      2 ^ ((orb.states k).bitHeight - 1) ≤ (orb.states k).value ∧
      (orb.states k).value < 2 ^ (orb.states k).bitHeight ∧
      3 ^ ((orb.states k).tritHeight - 1) ≤ (orb.states k).value ∧
      (orb.states k).value < 3 ^ (orb.states k).tritHeight ∧
      2 ^ (orb.states k).bitHeight ≤
        Int.natAbs ((2 : ℤ) ^ (orb.states k).bitHeight - (3 : ℤ) ^ (orb.states k).tritHeight) *
          (15 * 10 ^ 55 * (orb.states k).bitHeight ^ 14 + 1) := by
  have hc := orb.coherent k
  have hp := orb.pos k
  have ⟨h2lo, h2hi⟩ := hc.archimedean2 hp
  have ⟨h3lo, h3hi⟩ := hc.archimedean3 hp
  have ⟨_, _, _, _, hgap⟩ := hc.archimedean_23_clamp hp
  exact ⟨hc.untilt_glue, h2lo, h2hi, h3lo, h3hi, hgap⟩

/-- `2 × 2` circulant determinant obstruction on `orb`: `0 < det` and `D^2 ∣ det`. -/
theorem circShift2_sq_dvd_and_pos {S : ℕ} (orb : BiRadixCycleOrbit S) {a b : ℕ}
    (ha : orb.w a = false) (hb : orb.w b = true) :
    0 < (circShift2 S orb.w a b).det ∧
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S orb.w) ^ 2 ∣ (circShift2 S orb.w a b).det :=
  integer_cycle_circShift2_sq_dvd_and_pos orb.hS orb.w orb.periodic_word
    (fun k => (orb.states k).value) orb.pos
    (fun k => congrArg BiRadixState.value (orb.periodic_state k))
    orb.step orb.ones_pos_and_ratio.2 ha hb

/-- `3 × 3` cubic circulant dichotomy on `orb`: either `[1, 2]` with vanishing cubic
determinants, or explicit `(a, b, c)` with `0 < det` and `D^3 ∣ det`. -/
theorem circShift3_dichotomy {S : ℕ} (orb : BiRadixCycleOrbit S) :
    (((orb.states 0).value = 1 ∨ (orb.states 0).value = 2) ∧
        ∀ a b c : ℕ, (circShift3 S orb.w a b c).det = 0) ∨
      (∃ a b c : ℕ, 0 < (circShift3 S orb.w a b c).det ∧
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S orb.w) ^ 3 ∣ (circShift3 S orb.w a b c).det) :=
  integer_cycle_circShift3_dichotomy orb.hS orb.w orb.periodic_word
    (fun k => (orb.states k).value) orb.pos
    (fun k => congrArg BiRadixState.value (orb.periodic_state k))
    orb.step orb.ones_pos_and_ratio.2

end BiRadixCycleOrbit

/-! ## 2. Multi-Shift Orbit Laws & Symbolic Pattern Laws -/

/-- Multi-shift Horner syzygy (`B-10`) and positive `D^2`/`D^3` circulant resultant laws, plus
separations on `ghostWord57` (`5/7`) and `minusCycle5Word` (`3n - 1` at `5`). -/
structure MultiShiftOrbitLaws : Prop where
  syzygy : type_of% @wordC_cyclic_shift_horner_syzygy
  shift3_rank_deficient : type_of% @hornerShiftMatrix_det_eq_zero
  circShift2_sq_dvd : type_of% @integer_cycle_circShift2_sq_dvd_and_pos
  circShift3_dichotomy : type_of% @integer_cycle_circShift3_dichotomy
  breaks_ghost57 : type_of% @circShift2_breaks_ghostWord57
  breaks_minus5 : type_of% @circShift2_breaks_minusCycle5

theorem multiShiftOrbitLaws : MultiShiftOrbitLaws where
  syzygy := @wordC_cyclic_shift_horner_syzygy
  shift3_rank_deficient := @hornerShiftMatrix_det_eq_zero
  circShift2_sq_dvd := @integer_cycle_circShift2_sq_dvd_and_pos
  circShift3_dichotomy := @integer_cycle_circShift3_dichotomy
  breaks_ghost57 := @circShift2_breaks_ghostWord57
  breaks_minus5 := @circShift2_breaks_minusCycle5

/-- Symbolic `SymSeg` (`fix b | var b`) block-transducer compression laws (`onesRuns ≤ 3`, `≤ 4`, and `≤ 5`). -/
structure SymbolicPatternLaws : Prop where
  runs_exact : type_of% @onesRuns_of_matches
  exit_sound : type_of% @verifyExit_sound
  k3_exit_or_one : type_of% @onesRuns_le_three_exit_or_one
  k4_exit_or_one : type_of% @onesRuns_le_four_exit_or_one
  k5_exit_or_one : type_of% @onesRuns_le_five_exit_or_one

theorem symbolicPatternLaws : SymbolicPatternLaws where
  runs_exact := @onesRuns_of_matches
  exit_sound := @verifyExit_sound
  k3_exit_or_one := @onesRuns_le_three_exit_or_one
  k4_exit_or_one := @onesRuns_le_four_exit_or_one
  k5_exit_or_one := @onesRuns_le_five_exit_or_one

/-! ## 3. Map-Parametric Cycle Bundles (`SymbolicRunLawsD`, `CycleIntegralityClampD`) -/

/-- Map-parametric symbolic `K ≤ 5` ones-runs cycle exclusion for `n ↦ oddPart (q n ± d)`. -/
def SymbolicRunLawsD (q dAbs : ℕ) (minus : Bool) : Prop :=
  ∀ n p : ℕ, n % 2 = 1 → 1 ≤ p → iterGenSyrD q dAbs minus p n = n →
    (∀ k, onesRuns (iterGenSyrD q dAbs minus k n) ≤ 5) → n = 1

/-- Map-parametric unscaled (`d = 1`) cycle drift divisibility and `(2, q)` archimedean
contraction (`q^k < 2^S`). -/
def CycleIntegralityClampD (q dAbs : ℕ) (minus : Bool) : Prop :=
  ∀ k n : ℕ, 1 < n → n % 2 = 1 → 1 ≤ k → iterGenSyrD q dAbs minus k n = n →
    q ^ k < 2 ^ genValSumD q dAbs minus k n ∧
      (2 ^ genValSumD q dAbs minus k n - q ^ k) ∣ genDriftD q dAbs minus k n

private theorem iterGenSyrD_three_one_plus (k n : ℕ) :
    iterGenSyrD 3 1 false k n = iterSyracuse k n := by
  rw [iterGenSyrD_one, iterGenSyr_three_plus]

/-- Positive `3n + 1` instance of `SymbolicRunLawsD`. -/
theorem symbolicRunLawsD_three_one_plus : SymbolicRunLawsD 3 1 false := by
  intro n p hodd hp hcyc hruns
  have hcyc' : iterSyracuse p n = n := by simpa [iterGenSyrD_three_one_plus] using hcyc
  have hruns' : ∀ k, onesRuns (iterSyracuse k n) ≤ 5 := by
    intro k; simpa [iterGenSyrD_three_one_plus] using hruns k
  exact no_nontrivial_syracuse_cycle_onesRuns_le_five n p hodd hp hcyc' hruns'

/-- Every `q n + 1` map (`1 ≤ q`) satisfies `CycleIntegralityClampD q 1 false` — in particular
`5n + 1` satisfies it, proving integrality without `3 < 4` slope/overflow is blind to `5n + 1`. -/
theorem cycleIntegralityClampD_plus_one {q : ℕ} (hq : 1 ≤ q) : CycleIntegralityClampD q 1 false := by
  intro k n hn1 _hodd hk hcyc
  have heq := genSyrD_cycle_equation_plus q 1 k n hcyc
  rw [one_mul] at heq
  have hdrift_pos : 1 ≤ genDriftD q 1 false k n := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      unfold genDriftD
      have hqpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
      omega
  have horb := genSyrD_orbit_identity_plus q 1 k n
  rw [hcyc, one_mul] at horb
  have hpow_lt : q ^ k < 2 ^ genValSumD q 1 false k n := by
    have hmul : q ^ k * n < 2 ^ genValSumD q 1 false k n * n := by omega
    exact (Nat.mul_lt_mul_right (by omega : 0 < n)).mp hmul
  exact ⟨hpow_lt, ⟨n, by rw [← heq, mul_comm]⟩⟩

/-- Foil 1 (`3n - 1`): `SymbolicRunLawsD` breaks at `n = 17` (`p = 7`). -/
theorem not_symbolicRunLawsD_three_one_minus : ¬ SymbolicRunLawsD 3 1 true := by
  intro h
  have h17 := minus_cycle_seventeen_onesRuns_le_five
  have heq := h 17 7 (by decide) (by decide) h17.1 h17.2
  omega

/-- Foil 3 (`5n + 1`): `SymbolicRunLawsD` breaks at `n = 13` (`p = 3`). -/
theorem not_symbolicRunLawsD_five_one_plus : ¬ SymbolicRunLawsD 5 1 false := by
  intro h
  have h13 := five_plus_cycle_thirteen_onesRuns_le_five
  have heq := h 13 3 (by decide) (by decide) h13.1 h13.2
  omega

/-- Foil 5 (`3n + 13`): `SymbolicRunLawsD` breaks at `n = 211` (`p = 5`). -/
theorem not_symbolicRunLawsD_three_thirteen_plus : ¬ SymbolicRunLawsD 3 13 false := by
  intro h
  have h211 := plus_thirteen_cycle_211_onesRuns_le_five
  have heq := h 211 5 (by decide) (by decide) h211.1 h211.2
  omega

/-- Foil 1 (`3n - 1`): `CycleIntegralityClampD` breaks at `n = 5` (`k = 2`, `3^2 > 2^3`). -/
theorem not_cycleIntegralityClampD_three_one_minus : ¬ CycleIntegralityClampD 3 1 true := by
  intro h
  have hcert := chain_cert 3 1 true [(1, 7), (2, 5)] 5 2 5 3 (chainC 3 [(1, 7), (2, 5)])
    (by decide) rfl rfl rfl rfl
  have hlt := (h 2 5 (by decide) (by decide) (by decide) hcert.1).1
  rw [hcert.2.1] at hlt
  omega

/-- Foil 5 (`3n + 13`): `CycleIntegralityClampD` breaks at `n = 211` (`k = 5`, `13 ∤ 211`). -/
theorem not_cycleIntegralityClampD_three_thirteen_plus : ¬ CycleIntegralityClampD 3 13 false := by
  intro h
  have h211 := oddShiftFoil_thirteen.cycles.1
  have hdvd := (h 5 211 (by decide) (by decide) (by decide) h211.2.2.2).2
  have hbrk := oddShiftFoil_thirteen.integrality_breaks
  rw [hbrk.1] at hdvd
  exact hbrk.2.2 hdvd

end CollatzSynthesis
