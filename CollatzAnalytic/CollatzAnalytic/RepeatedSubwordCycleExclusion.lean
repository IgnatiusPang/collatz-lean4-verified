/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiophantineCycleBounds
import CollatzAnalytic.MyhillDeltaTwoStructure

/-!
# Stage 3 Positive Theorem: Repeated-Subword Difference Divisibility & Bounded-Spread Repeat Cap
(`CollatzAnalytic.RepeatedSubwordCycleExclusion`)

Couples exact integer matched-subword Collatz difference divisibility with `baker_rhin_cycle_min_poly_bound`:
1. **Exact Matched-Subword Difference Law (`collatz_matched_subword_diff_eq`):**
   If two `IsCollatzStep` sequences `x, y : ℕ → ℕ` follow the same parity block `u : List Bool`,
   then `2 ^ u.length * ((x u.length : ℤ) - y u.length) = 3 ^ shortcutOnes u * ((x 0 : ℤ) - y 0)`.
2. **Coprime Divisibility & Exponential Separation (`collatz_matched_subword_pow_le_diff`):**
   Whenever `x 0 ≠ y 0`, `2 ^ u.length ≤ Int.natAbs ((x 0 : ℤ) - y 0)` and
   `3 ^ shortcutOnes u ≤ Int.natAbs ((x u.length : ℤ) - y u.length)`.
3. **Bounded-Spread Repeat Length Bound (`bounded_spread_cycle_repeat_length_bound`,
   `strict_spread_four_cycle_repeat_length_bound`):**
   On any `S`-periodic positive `IsCollatzStep` cycle along `w` (`1 ≤ shortcutOnes w`, `3^A < 2^S`)
   with spread `∀ k, x k ≤ K * x_min` (`1 ≤ K`), if distinct iterates `x r₁ ≠ x r₂` share a
   common parity prefix of length `L ≤ w.length`, then
   `2 ^ L ≤ (K - 1) * 5 * 10 ^ 55 * w.length ^ 15`
   (specializing at `K = 4` to `2 ^ L ≤ 15 * 10 ^ 55 * w.length ^ 15`).
4. **Non-Vacuity Witness Above `2^27` (`long_repeat_witness_nonvacuous_above_two_pow_27`):**
   Explicit `(403, 242)` asynchronous word `(11010)^80 ++ [true, true, false]` (`D > 2^27`) with
   a shared `395`-bit subword between shifts `0` and `5` violating `2^395 ≤ 15 * 10^55 * 403^15`.
-/

namespace CollatzAnalytic.RepeatedSubwordCycleExclusion

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.MyhillDeltaTwoStructure

/-! ## 1. Matched-Subword Collatz Difference Law & Divisibility -/

private theorem two_pow_coprime_three_pow (a b : ℕ) :
    Nat.Coprime (2 ^ a) (3 ^ b) :=
  ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b

/-- **Matched-Subword Difference Identity:**
if `x, y : ℕ → ℕ` follow the same parity block `u : List Bool` under `IsCollatzStep`,
the inhomogeneous `+1` drifts cancel identically in their difference:
`2 ^ u.length * (x u.length - y u.length) = 3 ^ shortcutOnes u * (x 0 - y 0)` over `ℤ`. -/
theorem collatz_matched_subword_diff_eq (u : List Bool) (x y : ℕ → ℕ)
    (hx : ∀ k < u.length, IsCollatzStep (wordAt u k) (x k) (x (k + 1)))
    (hy : ∀ k < u.length, IsCollatzStep (wordAt u k) (y k) (y (k + 1))) :
    (2 : ℤ) ^ u.length * ((x u.length : ℤ) - (y u.length : ℤ)) =
      (3 : ℤ) ^ shortcutOnes u * ((x 0 : ℤ) - (y 0 : ℤ)) := by
  have hbx := collatz_block_eq_wordC u.length (wordAt u) x hx
  have hby := collatz_block_eq_wordC u.length (wordAt u) y hy
  rw [onesTotal_eq_shortcutOnes u, wordC_eq_shortcutWordDrift u] at hbx hby
  have hbxZ : (2 : ℤ) ^ u.length * (x u.length : ℤ) =
      (3 : ℤ) ^ shortcutOnes u * (x 0 : ℤ) + (shortcutWordDrift u : ℤ) := by
    exact_mod_cast hbx
  have hbyZ : (2 : ℤ) ^ u.length * (y u.length : ℤ) =
      (3 : ℤ) ^ shortcutOnes u * (y 0 : ℤ) + (shortcutWordDrift u : ℤ) := by
    exact_mod_cast hby
  linarith

/-- Whenever `x 0 ≠ y 0` along a common parity block `u : List Bool`,
`2 ^ u.length ≤ Int.natAbs (x 0 - y 0)` and `3 ^ shortcutOnes u ≤ Int.natAbs (x u.length - y u.length)`. -/
theorem collatz_matched_subword_pow_le_diff (u : List Bool) (x y : ℕ → ℕ)
    (hx : ∀ k < u.length, IsCollatzStep (wordAt u k) (x k) (x (k + 1)))
    (hy : ∀ k < u.length, IsCollatzStep (wordAt u k) (y k) (y (k + 1)))
    (hne0 : x 0 ≠ y 0) :
    2 ^ u.length ≤ Int.natAbs ((x 0 : ℤ) - (y 0 : ℤ)) ∧
    3 ^ shortcutOnes u ≤ Int.natAbs ((x u.length : ℤ) - (y u.length : ℤ)) := by
  have heq := collatz_matched_subword_diff_eq u x y hx hy
  have hne0Z : (x 0 : ℤ) - (y 0 : ℤ) ≠ 0 := by omega
  have h3_ne : (3 : ℤ) ^ shortcutOnes u ≠ 0 := by positivity
  have h2_ne : (2 : ℤ) ^ u.length ≠ 0 := by positivity
  have hneLZ : (x u.length : ℤ) - (y u.length : ℤ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    rcases mul_eq_zero.mp heq.symm with h3 | h0
    · exact h3_ne h3
    · exact hne0Z h0
  have hcop : Nat.Coprime (2 ^ u.length) (3 ^ shortcutOnes u) :=
    two_pow_coprime_three_pow u.length (shortcutOnes u)
  -- `2^L ∣ |x 0 - y 0|` via `Int.natAbs`:
  have hnat_eq : 2 ^ u.length * Int.natAbs ((x u.length : ℤ) - (y u.length : ℤ)) =
      3 ^ shortcutOnes u * Int.natAbs ((x 0 : ℤ) - (y 0 : ℤ)) := by
    have habs := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_mul] at habs
    have h2n : Int.natAbs ((2 : ℤ) ^ u.length) = 2 ^ u.length := by
      have : (2 : ℤ) ^ u.length = ((2 ^ u.length : ℕ) : ℤ) := by norm_cast
      rw [this, Int.natAbs_natCast]
    have h3n : Int.natAbs ((3 : ℤ) ^ shortcutOnes u) = 3 ^ shortcutOnes u := by
      have : (3 : ℤ) ^ shortcutOnes u = ((3 ^ shortcutOnes u : ℕ) : ℤ) := by norm_cast
      rw [this, Int.natAbs_natCast]
    rwa [h2n, h3n] at habs
  have hdvd2 : 2 ^ u.length ∣ Int.natAbs ((x 0 : ℤ) - (y 0 : ℤ)) := by
    refine hcop.dvd_of_dvd_mul_left ⟨Int.natAbs ((x u.length : ℤ) - (y u.length : ℤ)), ?_⟩
    linarith
  have hdvd3 : 3 ^ shortcutOnes u ∣ Int.natAbs ((x u.length : ℤ) - (y u.length : ℤ)) := by
    refine hcop.symm.dvd_of_dvd_mul_left ⟨Int.natAbs ((x 0 : ℤ) - (y 0 : ℤ)), ?_⟩
    linarith
  have hpos0 : 0 < Int.natAbs ((x 0 : ℤ) - (y 0 : ℤ)) := Int.natAbs_pos.mpr hne0Z
  have hposL : 0 < Int.natAbs ((x u.length : ℤ) - (y u.length : ℤ)) := Int.natAbs_pos.mpr hneLZ
  exact ⟨Nat.le_of_dvd hpos0 hdvd2, Nat.le_of_dvd hposL hdvd3⟩

/-! ## 2. Bounded-Spread Periodic Cycle Repeat-Length Bound -/

/-- Helper: `wordAt (rotateWordLeft r w) k = wordAt w ((r + k) % w.length)` for `k < w.length`. -/
private theorem wordAt_rotateWordLeft_mod {w : List Bool} {r k : ℕ}
    (hk : k < w.length) :
    wordAt (rotateWordLeft r w) k = wordAt w ((r + k) % w.length) := by
  rw [wordAt_rotateWordLeft r hk, Nat.add_comm]

private theorem rotateWordLeft_length (r : ℕ) (w : List Bool) :
    (rotateWordLeft r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    have h1 : ∀ z : List Bool, (rotateWordLeft1 z).length = z.length := fun z => by
      cases z <;> simp [rotateWordLeft1]
    simp only [rotateWordLeft, ih, h1]

private theorem wordAt_take_lt (z : List Bool) (L k : ℕ) (hk : k < L) (hL : L ≤ z.length) :
    wordAt (z.take L) k = wordAt z k := by
  induction z generalizing L k with
  | nil => simp at hL; omega
  | cons a as ih =>
    cases L with
    | zero => omega
    | succ L' =>
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [List.take_succ_cons, wordAt]
        exact ih L' k' (by omega) (by simp at hL; omega)

/-- **Bounded-Spread Periodic Cycle Repeat Cap:**
on any periodic positive `IsCollatzStep` trajectory along `w` (`1 ≤ shortcutOnes w`, `3^A < 2^S`)
with global spread `∀ k, x k ≤ K * x_min` (`1 ≤ K`), if two distinct iterates `x r₁ ≠ x r₂`
agree on a common cyclic parity prefix of length `L ≤ w.length`, then
`2 ^ L ≤ (K - 1) * 5 * 10 ^ 55 * w.length ^ 15`. -/
theorem bounded_spread_cycle_repeat_length_bound (w : List Bool)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (K : ℕ) (_hK : 1 ≤ K)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hspread : ∃ r_min < w.length, (∀ k, x r_min ≤ x k) ∧ ∀ k, x k ≤ K * x r_min)
    (r₁ r₂ L : ℕ) (hL : L ≤ w.length)
    (hmatch : ∀ k < L, wordAt w ((r₁ + k) % w.length) = wordAt w ((r₂ + k) % w.length))
    (hne : x r₁ ≠ x r₂) :
    2 ^ L ≤ (K - 1) * 5 * 10 ^ 55 * w.length ^ 15 := by
  set u := (rotateWordLeft r₁ w).take L
  have hrot_len : (rotateWordLeft r₁ w).length = w.length := rotateWordLeft_length r₁ w
  have hu_len : u.length = L := by
    dsimp [u]
    rw [List.length_take, hrot_len, Nat.min_eq_left hL]
  have hu_bit : ∀ k < L, wordAt u k = wordAt w ((r₁ + k) % w.length) := by
    intro k hk
    dsimp [u]
    rw [wordAt_take_lt (rotateWordLeft r₁ w) L k hk (by rw [hrot_len]; exact hL)]
    exact wordAt_rotateWordLeft_mod (lt_of_lt_of_le hk hL)
  have hx_u : ∀ k < u.length, IsCollatzStep (wordAt u k) (x (r₁ + k)) (x (r₁ + k + 1)) := by
    intro k hk
    have hkL : k < L := hu_len ▸ hk
    rw [hu_bit k hkL]
    simpa [Nat.add_assoc] using hstep (r₁ + k)
  have hy_u : ∀ k < u.length, IsCollatzStep (wordAt u k) (x (r₂ + k)) (x (r₂ + k + 1)) := by
    intro k hk
    have hkL : k < L := hu_len ▸ hk
    rw [hu_bit k hkL, hmatch k hkL]
    simpa [Nat.add_assoc] using hstep (r₂ + k)
  have h2_le := (collatz_matched_subword_pow_le_diff u (fun k => x (r₁ + k)) (fun k => x (r₂ + k))
    hx_u hy_u hne).1
  rw [hu_len] at h2_le
  -- Bound `|x r₁ - x r₂|` via spread and `baker_rhin_cycle_min_poly_bound`:
  obtain ⟨r₀, _, hr₀_min, hr₀_poly⟩ := baker_rhin_cycle_min_poly_bound w hones hratio x hx_per hstep
  obtain ⟨r_min, _, hrmin_min, hrmin_max⟩ := hspread
  have hrmin_eq : x r_min = x r₀ := le_antisymm (hrmin_min r₀) (hr₀_min r_min)
  have hmin1 : x r₀ ≤ x r₁ := hr₀_min r₁
  have hmin2 : x r₀ ≤ x r₂ := hr₀_min r₂
  have hmax1 : x r₁ ≤ K * x r₀ := hrmin_eq ▸ hrmin_max r₁
  have hmax2 : x r₂ ≤ K * x r₀ := hrmin_eq ▸ hrmin_max r₂
  have hdiff_le : Int.natAbs ((x r₁ : ℤ) - (x r₂ : ℤ)) ≤ (K - 1) * x r₀ := by
    have hk1 : (K - 1) * x r₀ = K * x r₀ - x r₀ := by
      rw [Nat.sub_mul, one_mul]
    rw [hk1]
    omega
  calc 2 ^ L ≤ Int.natAbs ((x r₁ : ℤ) - (x r₂ : ℤ)) := h2_le
    _ ≤ (K - 1) * x r₀ := hdiff_le
    _ ≤ (K - 1) * (5 * 10 ^ 55 * w.length ^ 15) := Nat.mul_le_mul_left _ hr₀_poly
    _ = (K - 1) * 5 * 10 ^ 55 * w.length ^ 15 := by ring

/-- **Strict-Spread `< 4` Specialization (`K = 4`):**
any periodic cycle with spread `≤ 4` sharing a length-`L` cyclic subword between distinct
iterates `x r₁ ≠ x r₂` obeys `2 ^ L ≤ 15 * 10 ^ 55 * w.length ^ 15`. -/
theorem strict_spread_four_cycle_repeat_length_bound (w : List Bool)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hspread : ∃ r_min < w.length, (∀ k, x r_min ≤ x k) ∧ ∀ k, x k ≤ 4 * x r_min)
    (r₁ r₂ L : ℕ) (hL : L ≤ w.length)
    (hmatch : ∀ k < L, wordAt w ((r₁ + k) % w.length) = wordAt w ((r₂ + k) % w.length))
    (hne : x r₁ ≠ x r₂) :
    2 ^ L ≤ 15 * 10 ^ 55 * w.length ^ 15 := by
  have h := bounded_spread_cycle_repeat_length_bound w hones hratio 4 (by decide) x hx_per hstep
    hspread r₁ r₂ L hL hmatch hne
  simpa [show (4 - 1) * 5 = 15 by decide] using h

/-! ## 3. Explicit Non-Vacuity Witness Above `2^27` -/

/-- Non-vacuity witness above `2^27`: the `(403, 242)` word `wRep403 = (11010)^80 ++ 110`
satisfies `2 ^ 27 < 2 ^ 403 - 3 ^ 242`, `3 ^ 242 < 2 ^ 403`, has a `395`-bit matched subword
between shifts `0` and `5`, and violates `2 ^ 395 ≤ 15 * 10 ^ 55 * 403 ^ 15`, so no periodic
positive integer trajectory along `wRep403` with spread `≤ 4` and distinct `x 0 ≠ x 5` can exist. -/
theorem long_repeat_witness_nonvacuous_above_two_pow_27 :
    let u5 : List Bool := [true, true, false, true, false]
    let wRep403 : List Bool := (List.replicate 80 u5).flatten ++ [true, true, false]
    wRep403.length = 403 ∧
    shortcutOnes wRep403 = 242 ∧
    2 ^ 27 < 2 ^ 403 - 3 ^ 242 ∧
    3 ^ 242 < 2 ^ 403 ∧
    ¬ (2 ^ 395 ≤ 15 * 10 ^ 55 * 403 ^ 15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · set_option maxRecDepth 8192 in decide
  · set_option maxRecDepth 8192 in decide
  · set_option exponentiation.threshold 2048 in decide
  · set_option exponentiation.threshold 2048 in decide
  · set_option exponentiation.threshold 2048 in decide

end CollatzAnalytic.RepeatedSubwordCycleExclusion

#print axioms CollatzAnalytic.RepeatedSubwordCycleExclusion.collatz_matched_subword_diff_eq
#print axioms CollatzAnalytic.RepeatedSubwordCycleExclusion.collatz_matched_subword_pow_le_diff
#print axioms CollatzAnalytic.RepeatedSubwordCycleExclusion.bounded_spread_cycle_repeat_length_bound
#print axioms CollatzAnalytic.RepeatedSubwordCycleExclusion.strict_spread_four_cycle_repeat_length_bound
#print axioms CollatzAnalytic.RepeatedSubwordCycleExclusion.long_repeat_witness_nonvacuous_above_two_pow_27
