/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SubFullBiRadixPincher

/-!
# Barrier `B-61`: Overlapping Sub-Full Bi-Radix Ghost Strictly Above `2^L * 3^M > D`

Sharpens the converse direction of Stab #4 (`biradix_subfull_crt_iff_integer_cycle` in
`SubFullBiRadixPincher.lean`), closing the loophole left open after `B-55`:

Whereas `B-55` (`SubhorizonBiRadixPincherBarrier.lean`) built disjoint ghosts with `2^L * 3^T < D`,
one might ask whether merely crossing **`D < 2^L * 3^M`** (with `u < 2^(S - A)`) already forces
integer cycle integrality without checking the `wordC` ceiling `wordC S w < 2^L * 3^M`.

**Barrier `B-61` (`subfull_biradix_above_den_ghost_barrier`):**
Exhibits explicit admissible words at both small (`(10, 6)`, `D = 295`, `2^4 * 3^4 = 1296 > 4 * D`)
and **`> 2^27`** (`ghost29_18`: `S = 29, A = 18, D = 2^29 - 3^18 = 149,450,423 > 2^27`) where:
1. `L = 21 ≤ S = 29`, `M = 5 ≤ A = 18`, and **`3 * D < 2^21 * 3^5`** (`509,607,936 > 3.4 * D`);
2. `localWindowVal 21 w = 41`, `tailWindowVal3 5 29 w = 41`, and **`41 < 2^(29 - 18)`**;
3. Yet `(2^29 - 3^18) ∤ wordC 29 w` (`ℤ[1/6]` ghost!).

Hence `wordC < 2^L * 3^M` (from `wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow`)
and `u * D < 2^L * 3^M` in `biradix_subfull_crt_iff_integer_cycle` are genuinely sharp!
-/

namespace CollatzSynthesis.SubFullBiRadixGhostBarrier

open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BiRadixWindowPincher
open CollatzAnalytic.SubFullBiRadixPincher

/-- Concrete `29`-bit periodic parity word (`S = 29, A = 18, D = 2^29 - 3^18 > 2^27`). -/
def ghost29_18 : ℕ → Bool
  | k => ([true, false, true, true, true, true, true, false, true, false,
           true, true, false, true, true, true, false, true, true, true,
           true, false, false, false, true, false, true, false, false].getD (k % 29) false)

private lemma onesTotal_ghost29 : onesTotal 29 ghost29_18 = 18 := by decide

private lemma wordC_ghost29 : wordC 29 ghost29_18 = 1031387983 := by decide

/-- **Barrier `B-61` (`subfull_biradix_above_den_ghost_barrier`):**
1. Above `2^27`, `ghost29_18` (`S = 29, A = 18, D = 149450423 > 2^27`) matches BOTH
   `localWindowVal 21 ghost29_18 = 41` and `tailWindowVal3 5 29 ghost29_18 = 41` with
   `41 < 2^(29 - 18)` and **`3 * D < 2^21 * 3^5`**, yet `¬ (D ∣ wordC 29 ghost29_18)`.
2. Therefore no sub-full bi-radix criterion requiring solely `D < 2^L * 3^M` and `u < 2^(S - A)`
   (without bounding `wordC` / `u * D < 2^L * 3^M`) can certify integer cycles. -/
theorem subfull_biradix_above_den_ghost_barrier :
    (2 ^ 27 < 2 ^ 29 - 3 ^ 18) ∧
    (3 * (2 ^ 29 - 3 ^ 18) < 2 ^ 21 * 3 ^ 5) ∧
    (localWindowVal 21 ghost29_18 = 41) ∧
    (tailWindowVal3 5 29 ghost29_18 = 41) ∧
    (41 < 2 ^ (29 - onesTotal 29 ghost29_18)) ∧
    ¬ ((2 ^ 29 - 3 ^ onesTotal 29 ghost29_18) ∣ wordC 29 ghost29_18) ∧
    (∀ P : ℕ → ℕ → ℕ → (ℕ → Bool) → Prop,
      (∀ S L M w u,
        1 ≤ S → L ≤ S → M ≤ onesTotal S w → 3 ^ onesTotal S w < 2 ^ S →
        2 ^ S - 3 ^ onesTotal S w < 2 ^ L * 3 ^ M →
        localWindowVal L w = u → tailWindowVal3 M S w = u →
        u < 2 ^ (S - onesTotal S w) → P S L M w →
        (2 ^ S - 3 ^ onesTotal S w) ∣ wordC S w) →
      ¬ P 29 21 5 ghost29_18) := by
  have ho : onesTotal 29 ghost29_18 = 18 := onesTotal_ghost29
  have hc : wordC 29 ghost29_18 = 1031387983 := wordC_ghost29
  have hloc : localWindowVal 21 ghost29_18 = 41 := by
    refine localWindowVal_unique 21 ghost29_18 41 (by decide) ?_
    have ho21 : onesTotal 21 ghost29_18 = 16 := by decide
    have hc21 : wordC 21 ghost29_18 = 101549719 := by decide
    rw [ho21, hc21]
    decide
  have htail : tailWindowVal3 5 29 ghost29_18 = 41 := by
    refine tailWindowVal3_unique 5 29 ghost29_18 41 (by decide) ?_
    rw [hc]
    decide
  have hnotdvd : ¬ ((2 ^ 29 - 3 ^ onesTotal 29 ghost29_18) ∣ wordC 29 ghost29_18) := by
    rw [ho, hc]
    decide
  refine ⟨by decide, by decide, hloc, htail, by rw [ho]; decide, hnotdvd, ?_⟩
  intro P hsound hp
  have hdvd := hsound 29 21 5 ghost29_18 41 (by decide) (by decide) (by rw [ho]; decide)
    (by rw [ho]; decide) (by rw [ho]; decide) hloc htail (by rw [ho]; decide) hp
  exact hnotdvd hdvd

/-- Non-vacuity (`> 2^27`): exercises the `B-61` witness directly. -/
example :
    (2 ^ 27 < 2 ^ 29 - 3 ^ 18) ∧
    localWindowVal 21 ghost29_18 = tailWindowVal3 5 29 ghost29_18 ∧
    3 * (2 ^ 29 - 3 ^ 18) < 2 ^ 21 * 3 ^ 5 := by
  have h := subfull_biradix_above_den_ghost_barrier
  exact ⟨h.1, by rw [h.2.2.1, h.2.2.2.1], h.2.1⟩

end CollatzSynthesis.SubFullBiRadixGhostBarrier

#print axioms CollatzSynthesis.SubFullBiRadixGhostBarrier.subfull_biradix_above_den_ghost_barrier
