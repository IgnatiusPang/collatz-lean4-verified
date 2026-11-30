/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.RungeMiddleDesertClamp

/-!
# Track 2 Side A + Barrier `B-57`: Pauli Exclusion (`b_i^2 - b_i = 0`) vs. Degree-2 McCormick / Walsh Ghosts

1. **Side A (`pauli_quadratic_unit_interval_refutation`):**
   Adding the quadratic Pauli relation `b_i^2 = b_i` gives `pauliLinVal L b ≤ pauliQuadVal L b y`
   for all non-negative `(b, y)`, unconditionally refuting all `0 < C < D` ghosts (`ghostWord57`
   `5/7`, `ghostWord28` `5/(2^28 - 9)`) where linear positivity barriers `B-35` and `B-52` failed.
2. **Side B (`pauli_degree2_mccormick_and_nullstellensatz_barrier`, `B-57`):**
   - Pure degree-2 McCormick relaxation of `(X - m)(X - m - 1) ≥ 0` (without `(Ek)` RLT) fails
     for every `k ≥ 3` (`L = k`, `m = 2^(k-1) - 1`, `b_i = 1/2`, `y_{ij} = 0`), evaluating to
     `-((2^k - 2) * (2^k - 4)) / 12 < 0` (explicitly at `k = 29`, `m = 2^28 - 1 > 2^27`).
   - Exact `L = 2` Walsh–Möbius alternating sum proves no linear (`deg ≤ 1`) Nullstellensatz
     inverse exists in `ℚ[b_0, b_1]/(b_i^2 - b_i)` for `ghostWord57` (`D = 7, C = 5`) or
     `ghostWord28` (`D = 2^28 - 9 > 2^27, C = 5`).
-/

namespace CollatzSynthesis.PauliBooleanCarryBarrier

open scoped BigOperators

/-- Linear binary value `∑_{i < L} 2^i * b_i`. -/
noncomputable def pauliLinVal (L : ℕ) (b : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, (2 : ℝ) ^ i.1 * b i

/-- Quadratic Pauli-reduced binary square `∑ 4^i b_i + 2 ∑_{i < j} 2^{i+j} y_{ij}` (`b_i^2 = b_i`). -/
noncomputable def pauliQuadVal (L : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, (4 : ℝ) ^ i.1 * b i +
    2 * ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L => i.1 < j.1),
      (2 : ℝ) ^ (i.1 + j.1) * y i j

/-- Standard McCormick relaxation constraints for `y_{ij} ≈ b_i b_j` on `[0, 1]^L`. -/
def IsMcCormick (L : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ) : Prop :=
  (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧
  (∀ i j, 0 ≤ y i j ∧ y i j ≤ b i ∧ y i j ≤ b j ∧ b i + b j - 1 ≤ y i j)

theorem pauliLinVal_le_pauliQuadVal (L : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hy : ∀ i j, 0 ≤ y i j) :
    pauliLinVal L b ≤ pauliQuadVal L b y := by
  unfold pauliLinVal pauliQuadVal
  have h1 : ∑ i : Fin L, (2 : ℝ) ^ i.1 * b i ≤ ∑ i : Fin L, (4 : ℝ) ^ i.1 * b i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpow : (2 : ℝ) ^ i.1 ≤ (4 : ℝ) ^ i.1 := by
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) i.1
    exact mul_le_mul_of_nonneg_right hpow (hb i)
  have h2 : 0 ≤ 2 * ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L => i.1 < j.1),
      (2 : ℝ) ^ (i.1 + j.1) * y i j := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact mul_nonneg (by positivity) (hy i j)
  linarith

/-- **Side A (`pauli_quadratic_unit_interval_refutation`):**
quadratic Pauli identity `b_i^2 = b_i` unconditionally refutes every `(0 < C < D)` ghost
(`ghostWord57`, `ghostWord28`) under non-negative `(b, y)` satisfying `D X = C` and `D X^2 = C X`. -/
theorem pauli_quadratic_unit_interval_refutation (L : ℕ) (b : Fin L → ℝ) (y : Fin L → Fin L → ℝ)
    (D C : ℝ) (hC_pos : 0 < C) (hCD : C < D)
    (hb : ∀ i, 0 ≤ b i) (hy : ∀ i j, 0 ≤ y i j)
    (hE0 : D * pauliLinVal L b = C)
    (hEq2 : D * pauliQuadVal L b y = C * pauliLinVal L b) : False := by
  have hle := pauliLinVal_le_pauliQuadVal L b y hb hy
  have hD_pos : 0 < D := lt_trans hC_pos hCD
  have hmul_le : D * pauliLinVal L b ≤ D * pauliQuadVal L b y :=
    mul_le_mul_of_nonneg_left hle hD_pos.le
  have h1 : C ≤ C * pauliLinVal L b := by linarith
  have h2 : 1 ≤ pauliLinVal L b := by nlinarith
  have h3 : D ≤ D * pauliLinVal L b := by nlinarith
  linarith

private lemma sum_geom_two_fin (k : ℕ) :
    ∑ i : Fin k, (2 : ℝ) ^ i.1 = (2 : ℝ) ^ k - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_geom_four_fin (k : ℕ) :
    3 * ∑ i : Fin k, (4 : ℝ) ^ i.1 = (4 : ℝ) ^ k - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **Barrier `B-57` (`pauli_degree2_mccormick_and_nullstellensatz_barrier`):**
1. **Universal Degree-2 McCormick Failure (`∀ k ≥ 3`):** `(X - m)(X - m - 1) ≥ 0` fails at
   `m = 2^(k-1) - 1`, `b_i = 1/2`, `y_{ij} = 0` (`IsMcCormick` holds, yet the quadratic value
   is `-((2^k - 2)*(2^k - 4))/12 < 0`); concrete `> 2^27` instance at `k = 29, m = 2^28 - 1`.
2. **Full-Width Nullstellensatz Obstruction (`L = 2`):** no degree-`≤ 1` polynomial in
   `ℚ[b_0, b_1]/(b_i^2 - b_i)` inverts `D * (b_0 + 2 b_1) - C` on `ghostWord57` (`D = 7, C = 5`)
   or `ghostWord28` (`D = 2^28 - 9 > 2^27, C = 5`). -/
theorem pauli_degree2_mccormick_and_nullstellensatz_barrier :
    (∀ k : ℕ, 3 ≤ k →
      let m : ℕ := 2 ^ (k - 1) - 1
      let b : Fin k → ℝ := fun _ => (1 : ℝ) / 2
      let y : Fin k → Fin k → ℝ := fun _ _ => 0
      IsMcCormick k b y ∧
      pauliQuadVal k b y - (2 * (m : ℝ) + 1) * pauliLinVal k b + (m : ℝ) * ((m : ℝ) + 1) =
        -((2 : ℝ) ^ k - 2) * ((2 : ℝ) ^ k - 4) / 12 ∧
      pauliQuadVal k b y - (2 * (m : ℝ) + 1) * pauliLinVal k b + (m : ℝ) * ((m : ℝ) + 1) < 0) ∧
    ((2 : ℕ) ^ 27 < 2 ^ 28 - 1 ∧
      ¬ ∃ (c₀ c₁ c₂ : ℚ),
        (c₀ * (-5) = 1) ∧
        ((c₀ + c₁) * (7 * 1 - 5) = 1) ∧
        ((c₀ + c₂) * (7 * 2 - 5) = 1) ∧
        ((c₀ + c₁ + c₂) * (7 * 3 - 5) = 1)) ∧
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9 ∧
      ¬ ∃ (c₀ c₁ c₂ : ℚ),
        (c₀ * (-5) = 1) ∧
        ((c₀ + c₁) * ((2 ^ 28 - 9) * 1 - 5) = 1) ∧
        ((c₀ + c₂) * ((2 ^ 28 - 9) * 2 - 5) = 1) ∧
        ((c₀ + c₁ + c₂) * ((2 ^ 28 - 9) * 3 - 5) = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    dsimp only
    set m : ℕ := 2 ^ (k - 1) - 1
    set b : Fin k → ℝ := fun _ => (1 : ℝ) / 2
    set y : Fin k → Fin k → ℝ := fun _ _ => 0
    have hmc : IsMcCormick k b y := by
      refine ⟨fun _ => by norm_num, fun _ _ => by norm_num⟩
    have hlin : pauliLinVal k b = ((2 : ℝ) ^ k - 1) / 2 := by
      unfold pauliLinVal
      simp only [b]
      rw [← Finset.sum_mul, sum_geom_two_fin]
      ring
    have hquad : pauliQuadVal k b y = ((4 : ℝ) ^ k - 1) / 6 := by
      unfold pauliQuadVal
      simp only [b, y, mul_zero, Finset.sum_const_zero]
      rw [← Finset.sum_mul]
      have h4 := sum_geom_four_fin k
      linarith
    have hk1 : 1 ≤ k := by omega
    have h2pow_pos : (1 : ℕ) ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hm_real : (m : ℝ) = (2 : ℝ) ^ (k - 1) - 1 := by
      dsimp only [m]
      rw [Nat.cast_sub h2pow_pos]
      norm_num
    have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h4k_eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
    have hid : pauliQuadVal k b y - (2 * (m : ℝ) + 1) * pauliLinVal k b + (m : ℝ) * ((m : ℝ) + 1) =
        -((2 : ℝ) ^ k - 2) * ((2 : ℝ) ^ k - 4) / 12 := by
      rw [hquad, hlin, hm_real, h4k_eq, h2k_eq]
      ring
    have h8_nat : (8 : ℕ) ≤ 2 ^ k := by
      have hpow : (2 : ℕ) ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h8_nat
    have hneg : -((2 : ℝ) ^ k - 2) * ((2 : ℝ) ^ k - 4) / 12 < 0 := by nlinarith
    exact ⟨hmc, hid, by rw [hid]; exact hneg⟩
  · refine ⟨by decide, ?_⟩
    rintro ⟨c₀, c₁, c₂, h0, h1, h2, h3⟩
    linarith
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨c₀, c₁, c₂, h0, h1, h2, h3⟩
    linarith

/-- Non-vacuity (`> 2^27`): exercises both Side A (`pauli_quadratic_unit_interval_refutation` on
`ghostWord28` with `D = 2^28 - 9 > 2^27`) and Side B (`k = 29, m = 2^28 - 1 > 2^27`). -/
example :
    (2 ^ 27 < 2 ^ 28 - 1) ∧
    (let m : ℕ := 2 ^ 28 - 1
     pauliQuadVal 29 (fun _ => (1 : ℝ) / 2) (fun _ _ => 0) -
       (2 * (m : ℝ) + 1) * pauliLinVal 29 (fun _ => (1 : ℝ) / 2) + (m : ℝ) * ((m : ℝ) + 1) < 0) := by
  refine ⟨by decide, ?_⟩
  exact (pauli_degree2_mccormick_and_nullstellensatz_barrier.1 29 (by decide)).2.2

end CollatzSynthesis.PauliBooleanCarryBarrier

#print axioms CollatzSynthesis.PauliBooleanCarryBarrier.pauliLinVal_le_pauliQuadVal
#print axioms CollatzSynthesis.PauliBooleanCarryBarrier.pauli_quadratic_unit_interval_refutation
#print axioms CollatzSynthesis.PauliBooleanCarryBarrier.pauli_degree2_mccormick_and_nullstellensatz_barrier
