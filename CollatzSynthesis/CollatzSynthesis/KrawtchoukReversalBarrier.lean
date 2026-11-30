/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrawtchoukWordSpectrum

/-!
# Barrier `B-60`: Delsarte–Krawtchouk & Word-Reversal Integrality-Blindness Barrier

Generalizes `B-19` (`no_unit_circle_modulus_lyapunov_above_threshold` on integer bit vectors)
to periodic Collatz parity words `w : ℕ → Bool`:

**`krawtchouk_reversal_blind_to_integrality_barrier` (`B-60`):**
1. For EVERY `S ≥ 1` and `w`, `revWord S w` preserves `onesTotal`, `wordAutocorr`,
   `cyclicHammingDist`, and the full Krawtchouk dual spectrum `krawtchoukDualSpec S · k`.
2. Any predicate `P : (ℕ → ℤ) → Prop` factoring through `krawtchoukDualSpec` cannot distinguish
   the genuine `3n+1` negative integer cycle `-17` (`wNeg17`, `S = 11, A = 7, D = -139 ∣ 2363`)
   from its non-integer ghost reversal `revWord 11 wNeg17` (`-139 ∤ 20632`).
3. Above `2^27`, the non-palindromic word `wGhost28_17` (`S = 28, A = 17, D = 2^28 - 3^17 =
   139295293 > 2^27`) shares the identical Krawtchouk spectrum with `revWord 28 wGhost28_17`,
   yet carries distinct numerators `wordC = 899763883 ≠ 2158824746`.
-/

namespace CollatzSynthesis.KrawtchoukReversalBarrier

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.KrawtchoukWordSpectrum

/-- Exact `11`-step parity word of the negative `3n+1` cycle `-17` (equivalently `3n-1` at `17`). -/
def wNeg17 (k : ℕ) : Bool :=
  decide (k % 11 ∈ ({0, 1, 2, 3, 5, 6, 7} : List ℕ))

/-- Non-palindromic `S = 28, A = 17` parity word with `D = 2^28 - 3^17 = 139295293 > 2^27`. -/
def wGhost28_17 (k : ℕ) : Bool :=
  decide (k % 28 ∈ ({0, 1, 2, 4, 7, 8, 10, 12, 13, 15, 16, 18, 19, 21, 23, 24, 26} : List ℕ))

/-- **Barrier `B-60` (`krawtchouk_reversal_blind_to_integrality_barrier`):**
1. Universal word-reversal isospectrality (`wordAutocorr`, `cyclicHammingDist`, `krawtchoukDualSpec`);
2. Every Krawtchouk-spectral predicate `P` fails to separate the real `-17` cycle word `wNeg17`
   (`-139 ∣ 2363`) from its non-integral reversal `revWord 11 wNeg17` (`-139 ∤ 20632`);
3. Above `2^27` (`D = 2^28 - 3^17 = 139295293 > 2^27`), `wGhost28_17` and `revWord 28 wGhost28_17`
   share identical Krawtchouk spectra yet have distinct `wordC` values (`899763883 ≠ 2158824746`). -/
theorem krawtchouk_reversal_blind_to_integrality_barrier :
    (∀ (S : ℕ) (_hS : 1 ≤ S) (w : ℕ → Bool) (k τ : ℕ),
      onesTotal S (revWord S w) = onesTotal S w ∧
      wordAutocorr S (revWord S w) τ = wordAutocorr S w τ ∧
      cyclicHammingDist S (revWord S w) τ = cyclicHammingDist S w τ ∧
      krawtchoukDualSpec S (revWord S w) k = krawtchoukDualSpec S w k) ∧
    (∀ P : (ℕ → ℤ) → Prop,
      (P (krawtchoukDualSpec 11 wNeg17) ↔ P (krawtchoukDualSpec 11 (revWord 11 wNeg17))) ∧
      ((2 : ℤ) ^ 11 - 3 ^ 7) ∣ (wordC 11 wNeg17 : ℤ) ∧
      ¬ ((2 : ℤ) ^ 11 - 3 ^ 7) ∣ (wordC 11 (revWord 11 wNeg17) : ℤ)) ∧
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 3 ^ 17 ∧
      (∀ k, krawtchoukDualSpec 28 (revWord 28 wGhost28_17) k = krawtchoukDualSpec 28 wGhost28_17 k) ∧
      wordC 28 wGhost28_17 = 899763883 ∧
      wordC 28 (revWord 28 wGhost28_17) = 2158824746 ∧
      wordC 28 wGhost28_17 ≠ wordC 28 (revWord 28 wGhost28_17)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS w k τ
    exact ⟨onesTotal_revWord S hS w, wordAutocorr_revWord S hS w τ,
      cyclicHammingDist_revWord S hS w τ, krawtchoukDualSpec_revWord S hS w k⟩
  · intro P
    have hspec : krawtchoukDualSpec 11 (revWord 11 wNeg17) = krawtchoukDualSpec 11 wNeg17 := by
      funext k
      exact krawtchoukDualSpec_revWord 11 (by decide) wNeg17 k
    have hdiv : ((2 : ℤ) ^ 11 - 3 ^ 7) ∣ (wordC 11 wNeg17 : ℤ) := by
      have hw : wordC 11 wNeg17 = 2363 := by decide
      rw [hw]
      norm_num
    have hndiv : ¬ ((2 : ℤ) ^ 11 - 3 ^ 7) ∣ (wordC 11 (revWord 11 wNeg17) : ℤ) := by
      have hw : wordC 11 (revWord 11 wNeg17) = 20632 := by decide
      rw [hw]
      norm_num
    exact ⟨by rw [hspec], hdiv, hndiv⟩
  · refine ⟨by norm_num, fun k => krawtchoukDualSpec_revWord 28 (by decide) wGhost28_17 k, ?_⟩
    decide

/-- Non-vacuity (`> 2^27`): exercises `krawtchouk_reversal_blind_to_integrality_barrier` on
`wGhost28_17` (`D = 2^28 - 3^17 > 2^27`), `wNeg17`, and `B-40` `(65, 41)` degree-1 Krawtchouk
value `(65 - 2*41)^2 = 289`. -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 3 ^ 17) ∧
    wordC 11 wNeg17 = 17 * 139 ∧
    wordC 11 (revWord 11 wNeg17) = 20632 ∧
    ((65 : ℤ) - 2 * 41) ^ 2 = 289 := by
  refine ⟨by norm_num, by decide, by decide, by norm_num⟩

end CollatzSynthesis.KrawtchoukReversalBarrier

#print axioms CollatzSynthesis.KrawtchoukReversalBarrier.krawtchouk_reversal_blind_to_integrality_barrier
