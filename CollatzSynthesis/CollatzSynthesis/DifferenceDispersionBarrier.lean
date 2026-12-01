/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RepeatedSubwordCycleExclusion
import CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier
import CollatzSynthesis.AsyncSmoothDetEvaderBarrier

/-!
# Barrier `B-72`: Short-Chain Difference Dispersion Obstruction (`DifferenceDispersionBarrier`)

Formalizes Stage 3 Side B (`B-72`):
1. **Inhomogeneous `+1` Difference Break at Mismatched Parities (`collatz_mismatch_inhomogeneous_diff`):**
   While matched parities cancel the inhomogeneous shift (`2*(x₁' - x₂') = 3*(x₁ - x₂)` or `x₁ - x₂`),
   at any mismatched bit (`b₁ = true`, `b₂ = false`) the difference incurs a rigid `+1` affine kick:
   `2 * ((x₁' : ℤ) - x₂') = 3 * x₁ - x₂ + 1`, breaking homogeneous `⟨2⁻¹, 3/2⟩` BLMV group closure
   modulo `D = 2^S - 3^A`.
2. **Short Synchronizing Prefix Chain on Positive-Entropy `Δ = 2` Ghosts (`wDelta2_29_max_cyclic_lcp_fourteen`,
   `matched_difference_short_chain_barrier`):**
   On the explicit `> 2^27` positive-entropy `Δ = 2`, spread `< 4` ghost `wDelta2_29`
   (`S = 29, A = 18, D = 149,450,423 > 2^27, D ∤ wordC`), pure-kernel `by decide` verifies that
   **every** pair of distinct cyclic offsets `0 ≤ r₁ < r₂ < 29` disagrees within `14` steps (`2^14 = 16,384 ≪ D`),
   so single-orbit difference chains terminate at logarithmic depth without triggering BLMV expansion mod `D`
   or contradicting `strict_spread_four_cycle_repeat_length_bound` (`2^14 < 15 * 10^55 * 29^15`).
-/

namespace CollatzSynthesis.DifferenceDispersionBarrier

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.RepeatedSubwordCycleExclusion
open CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

/-! ## 1. Inhomogeneous Mismatch Law -/

/-- **Mismatch Difference Law:** when `x₁` executes an odd Collatz step (`true`) and `x₂`
executes an even Collatz step (`false`), their difference picks up `+1` (`2*(x₁' - x₂') = 3*x₁ - x₂ + 1`),
breaking homogeneous `× 2⁻¹` and `× (3/2)` closure. -/
theorem collatz_mismatch_inhomogeneous_diff (x₁ x₁' x₂ x₂' : ℕ)
    (h1 : IsCollatzStep true x₁ x₁') (h2 : IsCollatzStep false x₂ x₂') :
    2 * ((x₁' : ℤ) - (x₂' : ℤ)) = 3 * (x₁ : ℤ) - (x₂ : ℤ) + 1 := by
  unfold IsCollatzStep at h1 h2
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  omega

/-! ## 2. Pure-Kernel Maximum Cyclic Prefix Mismatch Check -/

/-- Decidable check that every pair of distinct cyclic offsets `0 ≤ r₁ < r₂ < w.length`
disagrees within at most `bound` steps (`∃ k ≤ bound, wordAt w ((r₁ + k) % w.length) ≠ wordAt w ((r₂ + k) % w.length)`). -/
def checkAllDistinctPairsMismatchWithin (w : List Bool) (bound : ℕ) : Bool :=
  (List.range w.length).all fun r₁ =>
    (List.range w.length).all fun r₂ =>
      r₁ == r₂ ||
        (List.range (bound + 1)).any fun k =>
          wordAt w ((r₁ + k) % w.length) != wordAt w ((r₂ + k) % w.length)

theorem checkAllDistinctPairsMismatchWithin_sound (w : List Bool) (bound : ℕ)
    (hc : checkAllDistinctPairsMismatchWithin w bound = true) :
    ∀ r₁ r₂, r₁ < w.length → r₂ < w.length → r₁ ≠ r₂ →
      ∃ k ≤ bound, wordAt w ((r₁ + k) % w.length) ≠ wordAt w ((r₂ + k) % w.length) := by
  intro r₁ r₂ hr₁ hr₂ hne
  unfold checkAllDistinctPairsMismatchWithin at hc
  rw [List.all_eq_true] at hc
  have h1 := hc r₁ (List.mem_range.mpr hr₁)
  rw [List.all_eq_true] at h1
  have h2 := h1 r₂ (List.mem_range.mpr hr₂)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h2
  rcases h2 with h_eq | ⟨k, hk_lt, hdiff⟩
  · exact absurd h_eq hne
  · exact ⟨k, Nat.le_of_lt_succ hk_lt, hdiff⟩

theorem wDelta2_29_all_pairs_mismatch_le_fourteen :
    checkAllDistinctPairsMismatchWithin wDelta2_29 14 = true := by
  decide

/-! ## 3. Barrier `B-72`: Short-Chain Difference Dispersion Obstruction -/

/-- **Barrier `B-72` (`matched_difference_short_chain_barrier`):**
1. At any parity mismatch `(true, false)`, `2*(x₁' - x₂') = 3*x₁ - x₂ + 1` breaks homogeneous `⟨2, 3⟩`
   invariance modulo `D = 2^S - 3^A`.
2. On the `> 2^27` positive-entropy `Δ = 2`, spread `< 4` ghost `wDelta2_29`
   (`S = 29, A = 18, D = 149,450,423 > 2^27, D ∤ wordC`), **every** distinct cyclic offset pair
   `(r₁, r₂)` disagrees within `14` steps (`2^14 = 16,384 ≪ D`), so matched-prefix chains neither expand
   modulo `D` nor trigger `strict_spread_four_cycle_repeat_length_bound`. -/
theorem matched_difference_short_chain_barrier :
    (∀ x₁ x₁' x₂ x₂' : ℕ, IsCollatzStep true x₁ x₁' → IsCollatzStep false x₂ x₂' →
      2 * ((x₁' : ℤ) - (x₂' : ℤ)) = 3 * (x₁ : ℤ) - (x₂ : ℤ) + 1) ∧
    (2 ^ 27 < cycleDen wDelta2_29 ∧
      ¬ (cycleDen wDelta2_29 ∣ shortcutWordDrift wDelta2_29) ∧
      2 ^ 14 < cycleDen wDelta2_29 ∧
      2 ^ 14 < 15 * 10 ^ 55 * wDelta2_29.length ^ 15 ∧
      ∀ r₁ r₂, r₁ < wDelta2_29.length → r₂ < wDelta2_29.length → r₁ ≠ r₂ →
        ∃ k ≤ 14, wordAt wDelta2_29 ((r₁ + k) % wDelta2_29.length) ≠
          wordAt wDelta2_29 ((r₂ + k) % wDelta2_29.length)) := by
  refine ⟨collatz_mismatch_inhomogeneous_diff, wDelta2_29_checks.2.2.1, wDelta2_29_checks.2.2.2.1, ?_, ?_, ?_⟩
  · decide
  · set_option exponentiation.threshold 2048 in decide
  · exact checkAllDistinctPairsMismatchWithin_sound wDelta2_29 14 wDelta2_29_all_pairs_mismatch_le_fourteen

end CollatzSynthesis.DifferenceDispersionBarrier

#print axioms CollatzSynthesis.DifferenceDispersionBarrier.collatz_mismatch_inhomogeneous_diff
#print axioms CollatzSynthesis.DifferenceDispersionBarrier.checkAllDistinctPairsMismatchWithin_sound
#print axioms CollatzSynthesis.DifferenceDispersionBarrier.matched_difference_short_chain_barrier
