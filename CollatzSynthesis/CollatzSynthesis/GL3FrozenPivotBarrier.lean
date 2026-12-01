/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AffineSternBrocotCocycle
import CollatzAnalytic.HigherOrderHornerSyzygyBarrier
import CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

/-!
# Barrier `B-71`: Universal Adjacent-Circuit Determinant & Frozen-Pivot `GL₃(ℤ)` Obstruction

Formalizes Stage 2 of the Pointwise Positive-Entropy exploration:
1. **Universal Adjacent-Circuit `{u, v}`-Smoothness (`circuitBlock_genStammerDet`,
   `circuitBlock_listStammerDet`):**
   Setting `circuitBlock a := List.replicate a true ++ [false]`, over every commutative ring `R`:
   `genStammerDet u v (circuitBlock a) (circuitBlock (a + 1)) = (u - 1) * u ^ a * v ^ a`,
   specializing on Collatz `(2, 3)` to `listStammerDet (circuitBlock a) (circuitBlock (a + 1)) = 2 ^ a * 3 ^ a`.
2. **Three-Letter `{10, 110, 1110}^*` Frozen-Pivot Identity (`pivot110_three_letter_smooth_syzygy`):**
   On `{10, 110, 1110}^*` pivoted on `110`, `det(110, 10) = -6` and `det(110, 1110) = 36` give
   `gcd = 6`, so `6 ∣ -(wordC) - 5 * D` holds automatically across **all** words in `{10, 110, 1110}^*`
   including positive-entropy `Δ = 2`, spread `< 4` ghosts above `2^27` (`wDelta2_29`).
3. **Barrier `B-71` (`gl3_frozen_pivot_non_smooth_and_syzygy_barrier`):**
   Combining non-smooth prime injection under `GL₃(ℤ)` block substitutions (skip-1 circuit
   `det(10, 1110) = 30 = 6 * 5`, plus verified block substitutions injecting `5, 23, 29, 61, 67`),
   universal `{110}`-pivot collapse on `wDelta2_29` (`D = 2^29 - 3^18 = 149450423 > 2^27`, `D ∤ wordC`),
   and `B-44`'s `C₀`-eliminating `3 × 3` Horner multi-rotation collapse modulo `D` on `wDelta2_29`.
-/

namespace CollatzSynthesis.GL3FrozenPivotBarrier

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.HigherOrderHornerSyzygyBarrier
open CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

/-! ## 1. Universal Adjacent-Circuit Smooth Determinant Identity -/

/-- Single Syracuse circuit word `1^a 0` (`a` `true`s followed by `false`). -/
def circuitBlock (a : ℕ) : List Bool := List.replicate a true ++ [false]

theorem circuitBlock_length (a : ℕ) : (circuitBlock a).length = a + 1 := by
  simp [circuitBlock]

private theorem shortcutOnes_replicate_true (a : ℕ) :
    shortcutOnes (List.replicate a true) = a := by
  induction a with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, shortcutOnes, ih]
    omega

theorem circuitBlock_shortcutOnes (a : ℕ) : shortcutOnes (circuitBlock a) = a := by
  unfold circuitBlock
  rw [shortcutOnes_append, shortcutOnes_replicate_true]
  simp [shortcutOnes]

private theorem genHornerDrift_replicate_true {R : Type*} [CommRing R] (u v : R) (a : ℕ) :
    genHornerDrift u v (List.replicate a true) =
      genHornerDrift u v (circuitBlock a) := by
  unfold circuitBlock
  rw [genHornerDrift_append]
  have h0 : shortcutOnes [false] = 0 := rfl
  have hd0 : genHornerDrift u v [false] = 0 := by simp [genHornerDrift]
  rw [h0, hd0, pow_zero, one_mul, mul_zero, add_zero]

private theorem genHornerDrift_circuitBlock_step {R : Type*} [CommRing R] (u v : R) (a : ℕ) :
    genHornerDrift u v (circuitBlock (a + 1)) =
      v ^ a + u * genHornerDrift u v (circuitBlock a) := by
  rw [← genHornerDrift_replicate_true u v (a + 1), ← genHornerDrift_replicate_true u v a,
    List.replicate_succ]
  simp [genHornerDrift, shortcutOnes_replicate_true]

theorem diff_mul_genHornerDrift_circuitBlock {R : Type*} [CommRing R] (u v : R) (a : ℕ) :
    (u - v) * genHornerDrift u v (circuitBlock a) = u ^ a - v ^ a := by
  induction a with
  | zero =>
    have hc0 : genHornerDrift u v (circuitBlock 0) = 0 := by
      simp [circuitBlock, genHornerDrift]
    simp [hc0]
  | succ k ih =>
    rw [genHornerDrift_circuitBlock_step]
    calc (u - v) * (v ^ k + u * genHornerDrift u v (circuitBlock k))
        = (u - v) * v ^ k + u * ((u - v) * genHornerDrift u v (circuitBlock k)) := by ring
      _ = (u - v) * v ^ k + u * (u ^ k - v ^ k) := by rw [ih]
      _ = u ^ (k + 1) - v ^ (k + 1) := by rw [pow_succ', pow_succ']; ring

/-- **Universal Adjacent-Circuit Smooth Determinant (`CommRing R`):**
`genStammerDet u v (1^a 0) (1^{a+1} 0) = (u - 1) * u ^ a * v ^ a`. -/
theorem circuitBlock_genStammerDet {R : Type*} [CommRing R] (u v : R) (a : ℕ) :
    genStammerDet u v (circuitBlock a) (circuitBlock (a + 1)) =
      (u - 1) * u ^ a * v ^ a := by
  unfold genStammerDet
  rw [circuitBlock_length, circuitBlock_length, circuitBlock_shortcutOnes,
    circuitBlock_shortcutOnes, genHornerDrift_circuitBlock_step]
  have hdiff := diff_mul_genHornerDrift_circuitBlock u v a
  calc (u ^ (a + 1) - v ^ a) * (v ^ a + u * genHornerDrift u v (circuitBlock a)) -
        (u ^ (a + 1 + 1) - v ^ (a + 1)) * genHornerDrift u v (circuitBlock a)
      = (u ^ (a + 1) - v ^ a) * v ^ a -
          v ^ a * ((u - v) * genHornerDrift u v (circuitBlock a)) := by
          rw [show u ^ (a + 1 + 1) = u * u ^ (a + 1) by rw [pow_succ'],
            show v ^ (a + 1) = v * v ^ a by rw [pow_succ']]
          ring
    _ = (u ^ (a + 1) - v ^ a) * v ^ a - v ^ a * (u ^ a - v ^ a) := by rw [hdiff]
    _ = (u - 1) * u ^ a * v ^ a := by rw [pow_succ']; ring

/-- **Collatz `(2, 3)` Specialization:** `listStammerDet (1^a 0) (1^{a+1} 0) = 2 ^ a * 3 ^ a`. -/
theorem circuitBlock_listStammerDet (a : ℕ) :
    listStammerDet (circuitBlock a) (circuitBlock (a + 1)) = (2 : ℤ) ^ a * (3 : ℤ) ^ a := by
  rw [← genStammerDet_two_three, circuitBlock_genStammerDet]
  ring

/-! ## 2. Frozen Pivot `110` on `{10, 110, 1110}^*` & Non-Smooth `GL₃(ℤ)` Substitutions -/

/-- Three-letter alphabet blocks `B₁₀, B₁₁₀, B₁₁₁₀`. -/
def blk10 : List Bool := circuitBlock 1
def blk110 : List Bool := circuitBlock 2
def blk1110 : List Bool := circuitBlock 3

theorem three_letter_stammer_dets :
    listStammerDet blk110 blk10 = -6 ∧
    listStammerDet blk110 blk1110 = 36 ∧
    listStammerDet blk10 blk1110 = 30 := by
  decide

/-- Concatenation in `{blk10, blk110, blk1110}^*` via ternary selector tags `Fin 3`. -/
def threeLetterWord : List (Fin 3) → List Bool
  | [] => []
  | 0 :: ts => blk10 ++ threeLetterWord ts
  | 1 :: ts => blk110 ++ threeLetterWord ts
  | 2 :: ts => blk1110 ++ threeLetterWord ts

/-- **Frozen-Pivot Modulo-6 Syzygy:**
for EVERY word `w = threeLetterWord ts` (`{10, 110, 1110}^*`), pivoting on `blk110` satisfies
`-shortcutWordDrift w - 5 * (2 ^ w.length - 3 ^ shortcutOnes w) ≡ 0 (mod 6)`. -/
theorem pivot110_three_letter_smooth_syzygy (ts : List (Fin 3)) :
    (6 : ℤ) ∣ -((shortcutWordDrift (threeLetterWord ts) : ℤ) +
      5 * ((2 : ℤ) ^ (threeLetterWord ts).length - (3 : ℤ) ^ shortcutOnes (threeLetterWord ts))) := by
  induction ts with
  | nil => simp [threeLetterWord, shortcutWordDrift, shortcutOnes]
  | cons a rest ih =>
    rcases ih with ⟨q, hq⟩
    rcases a with ⟨idx, hidx⟩
    interval_cases idx
    · change (6 : ℤ) ∣ -((shortcutWordDrift (threeLetterWord (0 :: rest)) : ℤ) +
          5 * ((2 : ℤ) ^ (threeLetterWord (0 :: rest)).length -
            (3 : ℤ) ^ shortcutOnes (threeLetterWord (0 :: rest))))
      have hlen : (threeLetterWord (0 :: rest)).length = 2 + (threeLetterWord rest).length := by
        simp [threeLetterWord, blk10, circuitBlock]; omega
      have hones : shortcutOnes (threeLetterWord (0 :: rest)) = 1 + shortcutOnes (threeLetterWord rest) := by
        simp [threeLetterWord, shortcutOnes_append, blk10, circuitBlock_shortcutOnes]
      have hdr : shortcutWordDrift (threeLetterWord (0 :: rest)) =
          3 ^ shortcutOnes (threeLetterWord rest) + 4 * shortcutWordDrift (threeLetterWord rest) := by
        change shortcutWordDrift (blk10 ++ threeLetterWord rest) = _
        rw [shortcutWordDrift_append]
        have hb1 : blk10.length = 2 := by decide
        have hb2 : shortcutWordDrift blk10 = 1 := by decide
        rw [hb1, hb2]
        ring
      refine ⟨-(3 : ℤ) ^ shortcutOnes (threeLetterWord rest) + 4 * q, ?_⟩
      rw [hlen, hones, hdr]
      push_cast
      rw [pow_add, pow_add]
      linarith
    · change (6 : ℤ) ∣ -((shortcutWordDrift (threeLetterWord (1 :: rest)) : ℤ) +
          5 * ((2 : ℤ) ^ (threeLetterWord (1 :: rest)).length -
            (3 : ℤ) ^ shortcutOnes (threeLetterWord (1 :: rest))))
      have hlen : (threeLetterWord (1 :: rest)).length = 3 + (threeLetterWord rest).length := by
        simp [threeLetterWord, blk110, circuitBlock]; omega
      have hones : shortcutOnes (threeLetterWord (1 :: rest)) = 2 + shortcutOnes (threeLetterWord rest) := by
        simp [threeLetterWord, shortcutOnes_append, blk110, circuitBlock_shortcutOnes]
      have hdr : shortcutWordDrift (threeLetterWord (1 :: rest)) =
          5 * 3 ^ shortcutOnes (threeLetterWord rest) + 8 * shortcutWordDrift (threeLetterWord rest) := by
        change shortcutWordDrift (blk110 ++ threeLetterWord rest) = _
        rw [shortcutWordDrift_append]
        have hb1 : blk110.length = 3 := by decide
        have hb2 : shortcutWordDrift blk110 = 5 := by decide
        rw [hb1, hb2]
        ring
      refine ⟨8 * q, ?_⟩
      rw [hlen, hones, hdr]
      push_cast
      rw [pow_add, pow_add]
      linarith
    · change (6 : ℤ) ∣ -((shortcutWordDrift (threeLetterWord (2 :: rest)) : ℤ) +
          5 * ((2 : ℤ) ^ (threeLetterWord (2 :: rest)).length -
            (3 : ℤ) ^ shortcutOnes (threeLetterWord (2 :: rest))))
      have hlen : (threeLetterWord (2 :: rest)).length = 4 + (threeLetterWord rest).length := by
        simp [threeLetterWord, blk1110, circuitBlock]; omega
      have hones : shortcutOnes (threeLetterWord (2 :: rest)) = 3 + shortcutOnes (threeLetterWord rest) := by
        simp [threeLetterWord, shortcutOnes_append, blk1110, circuitBlock_shortcutOnes]
      have hdr : shortcutWordDrift (threeLetterWord (2 :: rest)) =
          19 * 3 ^ shortcutOnes (threeLetterWord rest) + 16 * shortcutWordDrift (threeLetterWord rest) := by
        change shortcutWordDrift (blk1110 ++ threeLetterWord rest) = _
        rw [shortcutWordDrift_append]
        have hb1 : blk1110.length = 4 := by decide
        have hb2 : shortcutWordDrift blk1110 = 19 := by decide
        rw [hb1, hb2]
        ring
      refine ⟨(6 : ℤ) * (3 : ℤ) ^ shortcutOnes (threeLetterWord rest) + 16 * q, ?_⟩
      rw [hlen, hones, hdr]
      push_cast
      rw [pow_add, pow_add]
      linarith

/-- Explicit `GL₃(ℤ)` block substitutions inject non-`{2, 3}`-smooth primes (`5, 23, 29, 61, 67`). -/
theorem gl3_substitutions_inject_nonsmooth_primes :
    (5 : ℤ) ∣ listStammerDet blk10 blk1110 ∧
    (23 : ℤ) ∣ listStammerDet blk1110 (blk10 ++ blk110) ∧
    (29 : ℤ) ∣ listStammerDet blk1110 (blk110 ++ blk10) ∧
    (61 : ℤ) ∣ listStammerDet blk10 (blk1110 ++ blk110) ∧
    (67 : ℤ) ∣ listStammerDet blk10 (blk110 ++ blk1110) := by
  decide

/-! ## 3. Barrier `B-71`: Frozen-Pivot + Multi-Rotation Syzygy Collapse -/

/-- **Barrier `B-71` (`gl3_frozen_pivot_non_smooth_and_syzygy_barrier`):**
1. Adjacent circuits always give smooth `{2, 3}` stammer determinants `2^a * 3^a`.
2. On `{10, 110, 1110}^*`, the `110`-pivot modulo-6 syzygy holds universally across every word
   while `GL₃(ℤ)` substitutions inject non-smooth primes `{5, 23, 29, 61, 67}`.
3. On the explicit `> 2^27` positive-entropy `Δ = 2`, spread `< 4` ghost `wDelta2_29`
   (`D = 2^29 - 3^18 = 149,450,423 > 2^27`), `D ∤ wordC`, yet:
   (a) `wDelta2_29` parses into `threeLetterWord` and trivially satisfies the frozen-pivot mod-6
       syzygy, AND
   (b) every `3`-shift (`m = 3`) `C₀`-eliminating homogeneous degree-`k` Horner form collapses
       modulo `D^k` identically (extending `B-44`). -/
theorem gl3_frozen_pivot_non_smooth_and_syzygy_barrier :
    (∀ a : ℕ, listStammerDet (circuitBlock a) (circuitBlock (a + 1)) = (2 : ℤ) ^ a * (3 : ℤ) ^ a) ∧
    (5 : ℤ) ∣ listStammerDet blk10 blk1110 ∧
    (∀ ts : List (Fin 3), (6 : ℤ) ∣ -((shortcutWordDrift (threeLetterWord ts) : ℤ) +
      5 * ((2 : ℤ) ^ (threeLetterWord ts).length - (3 : ℤ) ^ shortcutOnes (threeLetterWord ts)))) ∧
    (∃ ts : List (Fin 3), threeLetterWord ts = wDelta2_29 ∧
      2 ^ 27 < cycleDen wDelta2_29 ∧
      ¬ (cycleDen wDelta2_29 ∣ shortcutWordDrift wDelta2_29)) ∧
    (∀ (k : ℕ) (r : Fin 3 → ℕ) (P : MvPolynomial (Fin 4) ℤ),
      P.IsHomogeneous k →
      (∀ d : ℕ, 1 ≤ d →
        (hornerCollapsePoly 29 (fun i => wordAt wDelta2_29 (i % 29)) r P).coeff d = 0) →
      (D_of 29 (fun i => wordAt wDelta2_29 (i % 29))) ^ k ∣
        scaledShiftEval 29 (fun i => wordAt wDelta2_29 (i % 29)) r P) := by
  refine ⟨circuitBlock_listStammerDet, gl3_substitutions_inject_nonsmooth_primes.1,
    pivot110_three_letter_smooth_syzygy, ?_, ?_⟩
  · exact ⟨[0, 2, 0, 0, 2, 0, 1, 1, 0, 1, 0], by decide,
      wDelta2_29_checks.2.2.1, wDelta2_29_checks.2.2.2.1⟩
  · intro k r P hhom helim
    have hper : ∀ i, wordAt wDelta2_29 ((i + 29) % 29) = wordAt wDelta2_29 (i % 29) := by
      intro i; simp
    exact horner_c0_elim_dvd_every_word_and_ghost 29
      (fun i => wordAt wDelta2_29 (i % 29)) hper r P hhom helim

end CollatzSynthesis.GL3FrozenPivotBarrier

#print axioms CollatzSynthesis.GL3FrozenPivotBarrier.circuitBlock_genStammerDet
#print axioms CollatzSynthesis.GL3FrozenPivotBarrier.circuitBlock_listStammerDet
#print axioms CollatzSynthesis.GL3FrozenPivotBarrier.pivot110_three_letter_smooth_syzygy
#print axioms CollatzSynthesis.GL3FrozenPivotBarrier.gl3_substitutions_inject_nonsmooth_primes
#print axioms CollatzSynthesis.GL3FrozenPivotBarrier.gl3_frozen_pivot_non_smooth_and_syzygy_barrier
