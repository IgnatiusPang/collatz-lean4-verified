/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KarpCycleDischarging
import CollatzSynthesis.KarpCycleSlopeBarrier

/-!
# Barrier `B-59`: Inward Dhar Burning Recurrent Sandpile Core Above `2^28`

Formalizes the Side B obstruction from Track 4 (`dhar_burning_cegis_lab.py`):
even after burning ALL East-discharge (`n % 8 = 5`, i.e., `v₂ ≥ 3`) states in the
`(n % 32, n % 3, msbCarryBit)` sandpile graph, a `20`-state recurrent core survives.

Explicitly, **`n₀ = 350320507 > 2^28 > 2^27`** traverses an `8`-step unburned loop on
`CollatzLean.iterSyracuse` (`∑ v = 13`, `3^8 < 2^13`, valuations `(1, 2, 1, 2, 2, 1, 2, 2)`,
zero `n % 8 = 5` visits) whose `(n % 32, n % 3, msbCarryBit)` state returns identically to
`(27, 1, false)`:
- **`dhar_burning_recurrent_core_above_2_28` (`B-59`):** concrete `8`-step recurrent core
  certificate on `350320507 > 2^28`.
- **`no_dhar_burning_mod32_mod3_msb_potential_above_2_28`:** for EVERY potential
  `Φ : Fin 32 × Fin 3 × Bool → ℝ`, the `8`-step unburned loop telescopes `Φ` to `0`, so no
  `Φ` can strictly decrease on every unburned step above `2^28`.
-/

namespace CollatzSynthesis.DharBurningCoreBarrier

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.KarpCycleDischarging

/-- `48`-unit-state Dhar sandpile state `(n % 32, n % 3, msbCarryBit n)`. -/
def dharState (n : ℕ) : Fin 32 × Fin 3 × Bool :=
  (⟨n % 32, Nat.mod_lt _ (by decide)⟩, ⟨n % 3, Nat.mod_lt _ (by decide)⟩,
    decide (2 ^ (CollatzLean.bitLen n + 1) ≤ 3 * n + 1))

private lemma syracuse_step_and_val {x y v : ℕ} (hy : y % 2 = 1)
    (heq : 3 * x + 1 = 2 ^ v * y) :
    CollatzLean.syracuseStep x = y ∧ CollatzLean.syracuseVal x = v := by
  refine ⟨?_, ?_⟩
  · unfold CollatzLean.syracuseStep
    rw [heq]
    exact CollatzAnalytic.KarpCycleDischarging.oddPart_two_pow_mul_odd v y hy
  · unfold CollatzLean.syracuseVal
    rw [heq]
    exact val2_two_pow_mul_odd v y hy

private def b58Trace : Fin 9 → ℕ
  | 0 => 350320507
  | 1 => 525480761
  | 2 => 394110571
  | 3 => 591165857
  | 4 => 443374393
  | 5 => 332530795
  | 6 => 498796193
  | 7 => 374097145
  | 8 => 280572859

private lemma b58_iter_eq (i : Fin 9) :
    CollatzLean.iterSyracuse i.1 350320507 = b58Trace i := by
  have h01 : CollatzLean.syracuseStep 350320507 = 525480761 ∧
      CollatzLean.syracuseVal 350320507 = 1 :=
    syracuse_step_and_val (by decide) (by norm_num)
  have h12 : CollatzLean.syracuseStep 525480761 = 394110571 ∧
      CollatzLean.syracuseVal 525480761 = 2 :=
    syracuse_step_and_val (by decide) (by norm_num)
  have h23 : CollatzLean.syracuseStep 394110571 = 591165857 ∧
      CollatzLean.syracuseVal 394110571 = 1 :=
    syracuse_step_and_val (by decide) (by norm_num)
  have h34 : CollatzLean.syracuseStep 591165857 = 443374393 ∧
      CollatzLean.syracuseVal 591165857 = 2 :=
    syracuse_step_and_val (by decide) (by norm_num)
  have h45 : CollatzLean.syracuseStep 443374393 = 332530795 ∧
      CollatzLean.syracuseVal 443374393 = 2 :=
    syracuse_step_and_val (by decide) (by norm_num)
  have h56 : CollatzLean.syracuseStep 332530795 = 498796193 ∧
      CollatzLean.syracuseVal 332530795 = 1 :=
    syracuse_step_and_val (by decide) (by norm_num)
  have h67 : CollatzLean.syracuseStep 498796193 = 374097145 ∧
      CollatzLean.syracuseVal 498796193 = 2 :=
    syracuse_step_and_val (by decide) (by norm_num)
  have h78 : CollatzLean.syracuseStep 374097145 = 280572859 ∧
      CollatzLean.syracuseVal 374097145 = 2 :=
    syracuse_step_and_val (by decide) (by norm_num)
  fin_cases i
  · rfl
  · exact h01.1
  · change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 1 350320507) = 394110571
    rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from h01.1]; exact h12.1
  · change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 2 350320507) = 591165857
    have : CollatzLean.iterSyracuse 2 350320507 = 394110571 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 1 350320507) = 394110571
      rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from h01.1]; exact h12.1
    rw [this]; exact h23.1
  · change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 3 350320507) = 443374393
    have h2 : CollatzLean.iterSyracuse 2 350320507 = 394110571 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 1 350320507) = 394110571
      rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from h01.1]; exact h12.1
    have h3 : CollatzLean.iterSyracuse 3 350320507 = 591165857 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 2 350320507) = 591165857
      rw [h2]; exact h23.1
    rw [h3]; exact h34.1
  · change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 4 350320507) = 332530795
    have h2 : CollatzLean.iterSyracuse 2 350320507 = 394110571 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 1 350320507) = 394110571
      rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from h01.1]; exact h12.1
    have h3 : CollatzLean.iterSyracuse 3 350320507 = 591165857 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 2 350320507) = 591165857
      rw [h2]; exact h23.1
    have h4 : CollatzLean.iterSyracuse 4 350320507 = 443374393 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 3 350320507) = 443374393
      rw [h3]; exact h34.1
    rw [h4]; exact h45.1
  · change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 5 350320507) = 498796193
    have h2 : CollatzLean.iterSyracuse 2 350320507 = 394110571 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 1 350320507) = 394110571
      rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from h01.1]; exact h12.1
    have h3 : CollatzLean.iterSyracuse 3 350320507 = 591165857 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 2 350320507) = 591165857
      rw [h2]; exact h23.1
    have h4 : CollatzLean.iterSyracuse 4 350320507 = 443374393 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 3 350320507) = 443374393
      rw [h3]; exact h34.1
    have h5 : CollatzLean.iterSyracuse 5 350320507 = 332530795 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 4 350320507) = 332530795
      rw [h4]; exact h45.1
    rw [h5]; exact h56.1
  · change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 6 350320507) = 374097145
    have h2 : CollatzLean.iterSyracuse 2 350320507 = 394110571 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 1 350320507) = 394110571
      rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from h01.1]; exact h12.1
    have h3 : CollatzLean.iterSyracuse 3 350320507 = 591165857 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 2 350320507) = 591165857
      rw [h2]; exact h23.1
    have h4 : CollatzLean.iterSyracuse 4 350320507 = 443374393 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 3 350320507) = 443374393
      rw [h3]; exact h34.1
    have h5 : CollatzLean.iterSyracuse 5 350320507 = 332530795 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 4 350320507) = 332530795
      rw [h4]; exact h45.1
    have h6 : CollatzLean.iterSyracuse 6 350320507 = 498796193 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 5 350320507) = 498796193
      rw [h5]; exact h56.1
    rw [h6]; exact h67.1
  · change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 7 350320507) = 280572859
    have h2 : CollatzLean.iterSyracuse 2 350320507 = 394110571 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 1 350320507) = 394110571
      rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from h01.1]; exact h12.1
    have h3 : CollatzLean.iterSyracuse 3 350320507 = 591165857 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 2 350320507) = 591165857
      rw [h2]; exact h23.1
    have h4 : CollatzLean.iterSyracuse 4 350320507 = 443374393 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 3 350320507) = 443374393
      rw [h3]; exact h34.1
    have h5 : CollatzLean.iterSyracuse 5 350320507 = 332530795 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 4 350320507) = 332530795
      rw [h4]; exact h45.1
    have h6 : CollatzLean.iterSyracuse 6 350320507 = 498796193 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 5 350320507) = 498796193
      rw [h5]; exact h56.1
    have h7 : CollatzLean.iterSyracuse 7 350320507 = 374097145 := by
      change CollatzLean.syracuseStep (CollatzLean.iterSyracuse 6 350320507) = 374097145
      rw [h6]; exact h67.1
    rw [h7]; exact h78.1

/-- **Barrier `B-59` (`dhar_burning_recurrent_core_above_2_28`):**
`n₀ = 350320507 > 2^28 > 2^27` traverses an `8`-step unburned loop on `iterSyracuse` avoiding all
`n % 8 = 5` (`v₂ ≥ 3`) East-discharge residues, keeping every iterate `> 2^28`, accumulating
`∑ v = 13` (`3^8 < 2^13`), and returning to the identical `(mod 32, mod 3, msbCarryBit)` state
`(27, 1, false)`. -/
theorem dhar_burning_recurrent_core_above_2_28 :
    let n₀ : ℕ := 350320507
    2 ^ 28 < n₀ ∧ n₀ % 2 = 1 ∧
    (∀ i : Fin 9, 2 ^ 28 < CollatzLean.iterSyracuse i.1 n₀) ∧
    (∀ i : Fin 8, CollatzLean.iterSyracuse i.1 n₀ % 8 ≠ 5) ∧
    (∑ i ∈ Finset.range 8, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i n₀) = 13 ∧
      3 ^ 8 < 2 ^ 13) ∧
    dharState n₀ = (⟨27, by decide⟩, ⟨1, by decide⟩, false) ∧
    dharState (CollatzLean.iterSyracuse 8 n₀) = dharState n₀ := by
  dsimp only
  have hgt : ∀ i : Fin 9, 2 ^ 28 < CollatzLean.iterSyracuse i.1 350320507 := by
    intro i; rw [b58_iter_eq i]; fin_cases i <;> decide
  have hno5 : ∀ i : Fin 8, CollatzLean.iterSyracuse i.1 350320507 % 8 ≠ 5 := by
    intro i; rw [b58_iter_eq ⟨i.1, by omega⟩]; fin_cases i <;> decide
  have hv0 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 0 350320507) = 1 := by
    rw [show CollatzLean.iterSyracuse 0 350320507 = 350320507 from b58_iter_eq 0]
    exact (syracuse_step_and_val (y := 525480761) (by decide) (by norm_num)).2
  have hv1 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 1 350320507) = 2 := by
    rw [show CollatzLean.iterSyracuse 1 350320507 = 525480761 from b58_iter_eq 1]
    exact (syracuse_step_and_val (y := 394110571) (by decide) (by norm_num)).2
  have hv2 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 2 350320507) = 1 := by
    rw [show CollatzLean.iterSyracuse 2 350320507 = 394110571 from b58_iter_eq 2]
    exact (syracuse_step_and_val (y := 591165857) (by decide) (by norm_num)).2
  have hv3 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 3 350320507) = 2 := by
    rw [show CollatzLean.iterSyracuse 3 350320507 = 591165857 from b58_iter_eq 3]
    exact (syracuse_step_and_val (y := 443374393) (by decide) (by norm_num)).2
  have hv4 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 4 350320507) = 2 := by
    rw [show CollatzLean.iterSyracuse 4 350320507 = 443374393 from b58_iter_eq 4]
    exact (syracuse_step_and_val (y := 332530795) (by decide) (by norm_num)).2
  have hv5 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 5 350320507) = 1 := by
    rw [show CollatzLean.iterSyracuse 5 350320507 = 332530795 from b58_iter_eq 5]
    exact (syracuse_step_and_val (y := 498796193) (by decide) (by norm_num)).2
  have hv6 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 6 350320507) = 2 := by
    rw [show CollatzLean.iterSyracuse 6 350320507 = 498796193 from b58_iter_eq 6]
    exact (syracuse_step_and_val (y := 374097145) (by decide) (by norm_num)).2
  have hv7 : CollatzLean.syracuseVal (CollatzLean.iterSyracuse 7 350320507) = 2 := by
    rw [show CollatzLean.iterSyracuse 7 350320507 = 374097145 from b58_iter_eq 7]
    exact (syracuse_step_and_val (y := 280572859) (by decide) (by norm_num)).2
  have hsum : ∑ i ∈ Finset.range 8, CollatzLean.syracuseVal (CollatzLean.iterSyracuse i 350320507) = 13 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  have hbl0 : CollatzLean.bitLen 350320507 = 29 :=
    bitLen_eq_of_pow_le_lt (by decide) (by decide) (by decide)
  have hbl8 : CollatzLean.bitLen 280572859 = 29 :=
    bitLen_eq_of_pow_le_lt (by decide) (by decide) (by decide)
  have hst0 : dharState 350320507 = (⟨27, by decide⟩, ⟨1, by decide⟩, false) := by
    unfold dharState
    rw [hbl0]
    simp only [Prod.mk.injEq]
    refine ⟨by decide, by decide, by decide⟩
  have hst8 : dharState (CollatzLean.iterSyracuse 8 350320507) = dharState 350320507 := by
    rw [show CollatzLean.iterSyracuse 8 350320507 = 280572859 from b58_iter_eq 8]
    unfold dharState
    rw [hbl8, hbl0]
    simp only [Prod.mk.injEq]
    refine ⟨by decide, by decide, by decide⟩
  exact ⟨by decide, by decide, hgt, hno5, ⟨hsum, by decide⟩, hst0, hst8⟩

/-- Universal no-go corollary: no potential `Φ : Fin 32 × Fin 3 × Bool → ℝ` can strictly
decrease across every unburned (`n % 8 ≠ 5`) step above `2^28`. -/
theorem no_dhar_burning_mod32_mod3_msb_potential_above_2_28
    (Φ : Fin 32 × Fin 3 × Bool → ℝ) :
    ¬ (∀ n : ℕ, 2 ^ 28 < n → n % 2 = 1 → n % 8 ≠ 5 →
      Φ (dharState (CollatzLean.syracuseStep n)) < Φ (dharState n)) := by
  intro hdec
  obtain ⟨_, _, hgt, hno5, _, _, hloop⟩ := dhar_burning_recurrent_core_above_2_28
  have hstrict : ∀ i : Fin 8,
      Φ (dharState (CollatzLean.iterSyracuse (i.1 + 1) 350320507)) <
        Φ (dharState (CollatzLean.iterSyracuse i.1 350320507)) := by
    intro i
    rw [CollatzLean.iterSyracuse_add]
    exact hdec _ (hgt ⟨i.1, by omega⟩)
      (CollatzLean.iterSyracuse_odd i.1 350320507 (by decide)) (hno5 i)
  have h0 := hstrict 0; have h1 := hstrict 1; have h2 := hstrict 2; have h3 := hstrict 3
  have h4 := hstrict 4; have h5 := hstrict 5; have h6 := hstrict 6; have h7 := hstrict 7
  change Φ (dharState (CollatzLean.iterSyracuse 1 350320507)) < Φ (dharState 350320507) at h0
  change Φ (dharState (CollatzLean.iterSyracuse 2 350320507)) < Φ (dharState (CollatzLean.iterSyracuse 1 350320507)) at h1
  change Φ (dharState (CollatzLean.iterSyracuse 3 350320507)) < Φ (dharState (CollatzLean.iterSyracuse 2 350320507)) at h2
  change Φ (dharState (CollatzLean.iterSyracuse 4 350320507)) < Φ (dharState (CollatzLean.iterSyracuse 3 350320507)) at h3
  change Φ (dharState (CollatzLean.iterSyracuse 5 350320507)) < Φ (dharState (CollatzLean.iterSyracuse 4 350320507)) at h4
  change Φ (dharState (CollatzLean.iterSyracuse 6 350320507)) < Φ (dharState (CollatzLean.iterSyracuse 5 350320507)) at h5
  change Φ (dharState (CollatzLean.iterSyracuse 7 350320507)) < Φ (dharState (CollatzLean.iterSyracuse 6 350320507)) at h6
  change Φ (dharState (CollatzLean.iterSyracuse 8 350320507)) < Φ (dharState (CollatzLean.iterSyracuse 7 350320507)) at h7
  rw [hloop] at h7
  linarith

/-- Non-vacuity (`> 2^27`) + 5-foil sanity check (`3n-1` at `5`, `5n+1` at `13`, `3n+13` at `211`). -/
example :
    2 ^ 27 < 350320507 ∧
    350320507 % 8 ≠ 5 ∧
    (5 % 8 = 5 ∧ 13 % 8 = 5 ∧ 211 % 8 = 3) := by
  decide

end CollatzSynthesis.DharBurningCoreBarrier

#print axioms CollatzSynthesis.DharBurningCoreBarrier.dhar_burning_recurrent_core_above_2_28
#print axioms CollatzSynthesis.DharBurningCoreBarrier.no_dhar_burning_mod32_mod3_msb_potential_above_2_28
