import CollatzLean.ClusterCollisionCalculus

namespace CollatzLean

/-!
# Phase 64 Milestone 6 (Barrier `B-29` seed bank): the Pre-Mersenne Whip family

For every `m ≥ 1` the odd seed `preMersenneSeed m = (2^(2m+3) - 5) / 3` steps
`s_m ↦ M_m = 2^(2m+1) - 1 ↦ T_m = 3 * 2^(2m) - 1` with `M_m < s_m < T_m`, while
`popcount : m + 1 → 2m + 1 → 2m + 1` and `lsbOnesRun : 1 → 2m + 1 → 2m`.
At `m = 14`: `715,827,881 → 536,870,911 = 2^29 - 1 → 805,306,367`. All facts are exact, uniform in
`m`, and Mathlib-free; the real-valued barrier lives in
`CollatzSynthesis/CollatzSynthesis/PreMersenneWhipBarrier.lean`.
-/

theorem popcount_two_pow_mul_pred_64 (k q : Nat) (hq : 1 ≤ q) :
    popcount (2 ^ k * q - 1) = popcount (q - 1) + k := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.one_mul]; rfl
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k * q := Nat.mul_pos (one_le_pow_pos 2 k (by decide)) hq
    have hsplit : 2 ^ (k + 1) * q - 1 = 2 * (2 ^ k * q - 1) + 1 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      omega
    rw [hsplit, popcount_two_mul_add_one, ih]
    omega

/-- Base-4 repunit `(4^m - 1) / 3 = 0b0101…01` (`m` ones). -/
def repunit4 : Nat → Nat
  | 0 => 0
  | m + 1 => 4 * repunit4 m + 1

theorem three_mul_repunit4 (m : Nat) : 3 * repunit4 m + 1 = 4 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repunit4, Nat.pow_succ]; omega

theorem popcount_repunit4 (m : Nat) : popcount (repunit4 m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 4 * repunit4 m + 1 = 2 * (2 * repunit4 m) + 1 := by omega
    rw [repunit4, h, popcount_two_mul_add_one, popcount_mul_two, ih]
    omega

theorem repunit4_odd (m : Nat) (hm : 1 ≤ m) : repunit4 m % 2 = 1 := by
  cases m with
  | zero => omega
  | succ m => rw [repunit4]; omega

/-- Pre-Mersenne seed `s_m = (2^(2m+3) - 5) / 3`. -/
def preMersenneSeed (m : Nat) : Nat := (2 ^ (2 * m + 3) - 5) / 3

/-- Mersenne middle state `M_m = 2^(2m+1) - 1`. -/
def whipMersenne (m : Nat) : Nat := 2 ^ (2 * m + 1) - 1

/-- Whip top `T_m = 3 * 2^(2m) - 1 = syracuseStep M_m`. -/
def whipTop (m : Nat) : Nat := 3 * 2 ^ (2 * m) - 1

theorem two_pow_two_mul (m : Nat) : 2 ^ (2 * m) = 4 ^ m := by
  rw [Nat.pow_mul]

theorem preMersenneSeed_eq (m : Nat) : preMersenneSeed m = 8 * repunit4 m + 1 := by
  unfold preMersenneSeed
  have h := three_mul_repunit4 m
  have hp : 2 ^ (2 * m + 3) = 8 * 4 ^ m := by
    rw [Nat.pow_add, two_pow_two_mul, Nat.mul_comm]
  rw [hp, ← h]
  omega

theorem whipMersenne_eq (m : Nat) : whipMersenne m = 6 * repunit4 m + 1 := by
  unfold whipMersenne
  have h := three_mul_repunit4 m
  have hp : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [Nat.pow_add, two_pow_two_mul, Nat.mul_comm]
  rw [hp, ← h]
  omega

theorem whipTop_eq (m : Nat) : whipTop m = 9 * repunit4 m + 2 := by
  unfold whipTop
  have h := three_mul_repunit4 m
  rw [two_pow_two_mul, ← h]
  omega

/-- Bundled exact facts of the Pre-Mersenne Whip `s ↦ M ↦ T` at index `m`. -/
structure PreMersenneWhip (m s M T : Nat) : Prop where
  seed_odd : s % 2 = 1
  mersenne_odd : M % 2 = 1
  step_seed : syracuseStep s = M
  step_mersenne : syracuseStep M = T
  mersenne_lt_seed : M < s
  seed_lt_top : s < T
  popcount_seed : popcount s = m + 1
  popcount_mersenne : popcount M = 2 * m + 1
  popcount_top : popcount T = 2 * m + 1
  run_seed : lsbOnesRun s = 1
  run_mersenne : lsbOnesRun M = 2 * m + 1
  run_top : lsbOnesRun T = 2 * m

/-- **Pre-Mersenne Whip (`preMersenne_whip`):** for **every** `m ≥ 1` the triple
    `(preMersenneSeed m, whipMersenne m, whipTop m)` realises the whip. -/
theorem preMersenne_whip (m : Nat) (hm : 1 ≤ m) :
    PreMersenneWhip m (preMersenneSeed m) (whipMersenne m) (whipTop m) := by
  have hs := preMersenneSeed_eq m
  have hM := whipMersenne_eq m
  have hT := whipTop_eq m
  have hr_odd := repunit4_odd m hm
  have hr_pos : 1 ≤ repunit4 m := by omega
  refine
    { seed_odd := by omega
      mersenne_odd := by omega
      step_seed := ?_
      step_mersenne := ?_
      mersenne_lt_seed := by omega
      seed_lt_top := by omega
      popcount_seed := ?_
      popcount_mersenne := ?_
      popcount_top := ?_
      run_seed := ?_
      run_mersenne := ?_
      run_top := ?_ }
  · unfold syracuseStep
    have h : 3 * preMersenneSeed m + 1 = 2 ^ 2 * whipMersenne m := by omega
    rw [h, oddPart_two_pow_mul_odd_62 2 _ (by omega)]
  · unfold syracuseStep
    have h : 3 * whipMersenne m + 1 = 2 ^ 1 * whipTop m := by omega
    rw [h, oddPart_two_pow_mul_odd_62 1 _ (by omega)]
  · have h : preMersenneSeed m = 2 * (2 * (2 * repunit4 m)) + 1 := by omega
    rw [h, popcount_two_mul_add_one, popcount_mul_two, popcount_mul_two, popcount_repunit4]
    omega
  · unfold whipMersenne
    have h := popcount_two_pow_mul_pred_64 (2 * m + 1) 1 (Nat.le_refl 1)
    rw [Nat.mul_one] at h
    rw [h]
    simp [popcount_zero]
  · unfold whipTop
    have h := popcount_two_pow_mul_pred_64 (2 * m) 3 (by decide)
    rw [Nat.mul_comm 3 (2 ^ (2 * m)), h]
    have h2 : popcount (3 - 1) = 1 := by decide
    omega
  · have h : preMersenneSeed m = 2 ^ 1 * (4 * repunit4 m + 1) - 1 := by omega
    rw [h]
    exact lsbOnesRun_two_pow_mul_sub_one 1 _ (by omega)
  · unfold whipMersenne
    have h := lsbOnesRun_two_pow_mul_sub_one (2 * m + 1) 1 (by decide)
    rwa [Nat.mul_one] at h
  · unfold whipTop
    rw [Nat.mul_comm 3 (2 ^ (2 * m))]
    exact lsbOnesRun_two_pow_mul_sub_one (2 * m) 3 (by decide)

/-- Every whip state with `m ≥ 14` lies above the sieve floor `2^27` (at `m = 13` the middle
    state is `2^27 - 1`, just below the floor). -/
theorem preMersenne_whip_above_134m (m : Nat) (hm : 14 ≤ m) :
    134217728 < whipMersenne m ∧ 134217728 < preMersenneSeed m ∧ 134217728 < whipTop m := by
  have hs := preMersenneSeed_eq m
  have hM := whipMersenne_eq m
  have hT := whipTop_eq m
  have h3 := three_mul_repunit4 m
  have hpow : 4 ^ 14 ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h13 : 4 ^ 14 = 268435456 := by decide
  rw [h13] at hpow
  omega

/-- **Concrete `m = 14` whip above `2^27`:** `715,827,881 → 2^29 - 1 → 805,306,367`. -/
theorem preMersenne_whip_14 :
    preMersenneSeed 14 = 715827881 ∧ whipMersenne 14 = 536870911 ∧ whipTop 14 = 805306367 ∧
    PreMersenneWhip 14 715827881 536870911 805306367 := by
  have hs : preMersenneSeed 14 = 715827881 := by decide
  have hM : whipMersenne 14 = 536870911 := by decide
  have hT : whipTop 14 = 805306367 := by decide
  have h := preMersenne_whip 14 (by decide)
  rw [hs, hM, hT] at h
  exact ⟨hs, hM, hT, h⟩

end CollatzLean
