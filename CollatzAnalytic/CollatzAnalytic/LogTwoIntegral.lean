import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Nat.Choose.Sum
import CollatzAnalytic.LcmBound

/-!
# Phase 39C: The integrals `∫₁² (u-1)ⁿ (2-u)ⁿ / uⁿ⁺¹ du` and rational approximations of `log 2`

`logInt n = ∫ u in 1..2, (u - 1)^n (2 - u)^n / u^(n+1)`.

* Analysis: `0 < logInt n`, `logInt (n+1) ≤ (11/64) logInt n`, `logInt n ≤ (11/64)^n`
  (the optimal kernel constant is `3 - 2√2 ≈ 0.1716 < 11/64`).
* Arithmetic: `lcmUpTo n * logInt n = (lcmUpTo n * logCentral n) * log 2 - p` for an integer
  `p` (`logInt_arithmetic`), where `logCentral n = Σ C(n,i)² 2^(n-i)` is the middle coefficient
  of `(X-1)^n (2-X)^n`. Low coefficients are divisible by the powers of `2` that the negative
  powers of `u` would otherwise cost.
-/

namespace CollatzAnalytic

open Polynomial

/-! ## Coefficients -/

/-- `(X - 2)^n (X - 1)^n` over `ℤ`. -/
noncomputable def logPoly (n : ℕ) : ℤ[X] := (X + C (-2)) ^ n * (X + C (-1)) ^ n

/-- Middle coefficient (up to the sign `(-1)^n`) of `logPoly n`. -/
def logCentral (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), n.choose i ^ 2 * 2 ^ (n - i)

theorem logPoly_coeff (n j : ℕ) :
    (logPoly n).coeff j = ∑ x ∈ Finset.antidiagonal j,
      ((-2 : ℤ) ^ (n - x.1) * (n.choose x.1 : ℤ)) * ((-1) ^ (n - x.2) * (n.choose x.2 : ℤ)) := by
  unfold logPoly
  rw [coeff_mul]
  simp only [coeff_X_add_C_pow]

theorem two_pow_dvd_logPoly_coeff (n j : ℕ) (hj : j ≤ n) :
    (2 : ℤ) ^ (n - j) ∣ (logPoly n).coeff j := by
  rw [logPoly_coeff]
  apply Finset.dvd_sum
  intro x hx
  have hx1 : x.1 ≤ j := by
    have := Finset.mem_antidiagonal.mp hx
    omega
  have h2 : (2 : ℤ) ^ (n - j) ∣ (-2 : ℤ) ^ (n - x.1) := by
    have h0 : (2 : ℤ) ^ (n - j) ∣ (-2 : ℤ) ^ (n - j) :=
      pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_refl 2)) _
    exact dvd_trans h0 (pow_dvd_pow _ (by omega))
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 _) _

theorem logPoly_coeff_central (n : ℕ) :
    (logPoly n).coeff n = (-1) ^ n * (logCentral n : ℤ) := by
  rw [logPoly_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => ((-2 : ℤ) ^ (n - i) * (n.choose i : ℤ)) * ((-1) ^ (n - l) * (n.choose l : ℤ)))]
  unfold logCentral
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e1 : n - (n - i) = i := by omega
  rw [e1, Nat.choose_symm hi']
  have e2 : (-2 : ℤ) ^ (n - i) = (-1) ^ (n - i) * 2 ^ (n - i) := by
    rw [← mul_pow]; norm_num
  have e3 : (-1 : ℤ) ^ n = (-1) ^ (n - i) * (-1) ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [e2, e3]
  ring

theorem logCentral_pos (n : ℕ) : 1 ≤ logCentral n := by
  unfold logCentral
  calc 1 = n.choose n ^ 2 * 2 ^ (n - n) := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i => n.choose i ^ 2 * 2 ^ (n - i))
        (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))

theorem logCentral_mono (n : ℕ) : logCentral n ≤ logCentral (n + 1) := by
  unfold logCentral
  rw [Finset.sum_range_succ _ (n + 1)]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.choose_le_succ n i) 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem logCentral_le (n : ℕ) : logCentral n ≤ 8 ^ n := by
  unfold logCentral
  calc ∑ i ∈ Finset.range (n + 1), n.choose i ^ 2 * 2 ^ (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), n.choose i * (2 ^ n * 2 ^ n) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 : n.choose i ≤ 2 ^ n := Nat.choose_le_two_pow n i
        have h2 : 2 ^ (n - i) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n i)
        calc n.choose i ^ 2 * 2 ^ (n - i) = n.choose i * (n.choose i * 2 ^ (n - i)) := by ring
          _ ≤ n.choose i * (2 ^ n * 2 ^ n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = (∑ i ∈ Finset.range (n + 1), n.choose i) * (2 ^ n * 2 ^ n) := by rw [Finset.sum_mul]
    _ = 2 ^ n * (2 ^ n * 2 ^ n) := by rw [Nat.sum_range_choose]
    _ = 8 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num

theorem sum_sq_le_sq_sum (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a
    have h2 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i _ => hf i)
    nlinarith [mul_nonneg h1 h2]

/-- Sharp growth: `logCentral n ≤ (29/12)^(2n)`; the true rate is `(1 + √2)^(2n)`. -/
theorem logCentral_le_real (n : ℕ) : (logCentral n : ℝ) ≤ (841 / 144 : ℝ) ^ n := by
  unfold logCentral
  push_cast
  have hadd : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (17 / 12 : ℝ) ^ (n - i)
      = (29 / 12 : ℝ) ^ n := by
    have h := add_pow (1 : ℝ) (17 / 12) n
    rw [show (1 : ℝ) + 17 / 12 = 29 / 12 by norm_num] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow]; ring
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) ^ 2 * 2 ^ (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (17 / 12 : ℝ) ^ (n - i)) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_pow, ← pow_mul, mul_comm (n - i) 2, pow_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (17 / 12 : ℝ) ^ (n - i)) ^ 2 :=
        sum_sq_le_sq_sum _ _ (fun i => by positivity)
    _ = (841 / 144 : ℝ) ^ n := by
        rw [hadd, ← pow_mul, mul_comm, pow_mul]; norm_num

/-! ## The integral: analytic bounds -/

/-- `∫₁² (u-1)ⁿ (2-u)ⁿ / uⁿ⁺¹ du`. -/
noncomputable def logInt (n : ℕ) : ℝ :=
  ∫ u in (1 : ℝ)..2, (u - 1) ^ n * (2 - u) ^ n / u ^ (n + 1)

theorem logIntegrand_continuousOn (n : ℕ) :
    ContinuousOn (fun u : ℝ => (u - 1) ^ n * (2 - u) ^ n / u ^ (n + 1)) (Set.uIcc 1 2) := by
  have hnum : Continuous fun u : ℝ => (u - 1) ^ n * (2 - u) ^ n := by fun_prop
  have hden : Continuous fun u : ℝ => u ^ (n + 1) := by fun_prop
  refine hnum.continuousOn.div hden.continuousOn ?_
  intro u hu
  rw [Set.uIcc_of_le (by norm_num)] at hu
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  exact pow_ne_zero _ hu0.ne'

theorem logIntegrand_integrable (n : ℕ) :
    IntervalIntegrable (fun u : ℝ => (u - 1) ^ n * (2 - u) ^ n / u ^ (n + 1))
      MeasureTheory.volume 1 2 :=
  (logIntegrand_continuousOn n).intervalIntegrable

theorem logIntegrand_nonneg (n : ℕ) (u : ℝ) (h1 : 1 ≤ u) (h2 : u ≤ 2) :
    0 ≤ (u - 1) ^ n * (2 - u) ^ n / u ^ (n + 1) := by
  apply div_nonneg
  · exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  · exact pow_nonneg (by linarith) _

theorem logInt_pos (n : ℕ) : 0 < logInt n := by
  unfold logInt
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (logIntegrand_integrable n) _ (by norm_num)
  intro u hu
  apply div_pos
  · exact mul_pos (pow_pos (by linarith [hu.1]) _) (pow_pos (by linarith [hu.2]) _)
  · exact pow_pos (by linarith [hu.1]) _

theorem logKernel_le (u : ℝ) (h1 : 1 ≤ u) : (u - 1) * (2 - u) / u ≤ 11 / 64 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (128 * u - 181)]

theorem logInt_succ_le (n : ℕ) : logInt (n + 1) ≤ 11 / 64 * logInt n := by
  have e : 11 / 64 * logInt n = ∫ u in (1 : ℝ)..2, (11 / 64) * ((u - 1) ^ n * (2 - u) ^ n / u ^ (n + 1)) := by
    rw [intervalIntegral.integral_const_mul]; unfold logInt; rfl
  rw [e]
  unfold logInt
  apply intervalIntegral.integral_mono_on (by norm_num) (logIntegrand_integrable (n + 1))
    ((logIntegrand_integrable n).const_mul _)
  intro u hu
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  have hsplit : (u - 1) ^ (n + 1) * (2 - u) ^ (n + 1) / u ^ (n + 1 + 1)
      = ((u - 1) * (2 - u) / u) * ((u - 1) ^ n * (2 - u) ^ n / u ^ (n + 1)) := by
    field_simp
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (logKernel_le u hu.1) (logIntegrand_nonneg n u hu.1 hu.2)

theorem logInt_succ_lt (n : ℕ) : logInt (n + 1) < logInt n := by
  have h := logInt_succ_le n
  have hp := logInt_pos n
  linarith

theorem logInt_le (n : ℕ) : logInt n ≤ (11 / 64 : ℝ) ^ n := by
  induction n with
  | zero =>
    have h1 : (∫ _u in (1 : ℝ)..2, (1 : ℝ)) = 1 := by
      rw [intervalIntegral.integral_const]; norm_num
    rw [pow_zero, ← h1]
    unfold logInt
    apply intervalIntegral.integral_mono_on (by norm_num) (logIntegrand_integrable 0)
      intervalIntegrable_const
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    simp only [pow_zero, one_mul, zero_add, pow_one]
    rw [div_le_iff₀ hu0]
    linarith [hu.1]
  | succ n ih =>
    have h := logInt_succ_le n
    rw [pow_succ]
    linarith

/-! ## The integral: arithmetic -/

theorem logPoly_natDegree_lt (n : ℕ) : (logPoly n).natDegree < 2 * n + 1 := by
  have h : (logPoly n).natDegree ≤ 2 * n := by
    unfold logPoly
    compute_degree
    omega
  omega

theorem logPoly_aeval (n : ℕ) (u : ℝ) : aeval u (logPoly n) = (u - 2) ^ n * (u - 1) ^ n := by
  unfold logPoly
  rw [map_mul, map_pow, map_pow, map_add, map_add, aeval_X, aeval_C, aeval_C]
  simp [sub_eq_add_neg]

theorem zero_notMem_uIcc_one_two : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) 2 := by
  rw [Set.uIcc_of_le (by norm_num)]
  intro h
  linarith [h.1]

/-- The integrand as a Laurent polynomial in `u`. -/
theorem logIntegrand_expand (n : ℕ) (u : ℝ) (hu : 0 < u) :
    (u - 1) ^ n * (2 - u) ^ n / u ^ (n + 1)
      = ∑ j ∈ Finset.range (2 * n + 1),
          (((-1) ^ n * (logPoly n).coeff j : ℤ) : ℝ) * u ^ ((j : ℤ) - ((n : ℤ) + 1)) := by
  have h1 : (2 - u) ^ n = (-1) ^ n * (u - 2) ^ n := by
    rw [← mul_pow]; congr 1; ring
  have h2 := logPoly_aeval n u
  rw [aeval_eq_sum_range' (logPoly_natDegree_lt n)] at h2
  simp only [zsmul_eq_mul] at h2
  have h3 : (u - 1) ^ n * (2 - u) ^ n
      = (-1) ^ n * ∑ j ∈ Finset.range (2 * n + 1), ((logPoly n).coeff j : ℝ) * u ^ j := by
    rw [h1, h2]; ring
  rw [h3, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hz : u ^ ((j : ℤ) - ((n : ℤ) + 1)) = u ^ j / u ^ (n + 1) := by
    rw [zpow_sub₀ hu.ne', zpow_natCast,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hz]
  push_cast
  ring

theorem term_integral (s e : ℤ) (he : e ≠ -1) :
    ∫ u in (1 : ℝ)..2, (s : ℝ) * u ^ e = (s : ℝ) * (((2 : ℝ) ^ (e + 1) - 1) / ((e : ℝ) + 1)) := by
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨he, zero_notMem_uIcc_one_two⟩)]
  simp

theorem term_int_pos (D k : ℕ) (s e : ℤ) (hk1 : 1 ≤ k) (hkD : k ∣ D) (he : e + 1 = k) :
    ∃ t : ℤ, (D : ℝ) * ((s : ℝ) * (((2 : ℝ) ^ (e + 1) - 1) / ((e : ℝ) + 1))) = t := by
  have hr : (e : ℝ) + 1 = k := by exact_mod_cast he
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨d, rfl⟩ := hkD
  refine ⟨d * s * (2 ^ k - 1), ?_⟩
  rw [he, hr, zpow_natCast]
  push_cast
  field_simp

theorem term_int_neg (D k : ℕ) (s' e : ℤ) (hk1 : 1 ≤ k) (hkD : k ∣ D) (he : e + 1 = -(k : ℤ)) :
    ∃ t : ℤ, (D : ℝ) * (((2 ^ k * s' : ℤ) : ℝ) * (((2 : ℝ) ^ (e + 1) - 1) / ((e : ℝ) + 1))) = t := by
  have hr : (e : ℝ) + 1 = -(k : ℝ) := by exact_mod_cast he
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨d, rfl⟩ := hkD
  refine ⟨d * s' * (2 ^ k - 1), ?_⟩
  rw [he, hr, zpow_neg, zpow_natCast]
  push_cast
  field_simp
  ring

/-- **Arithmetic of the integral.** `lcm(1..n) * logInt n` is an integer combination of `log 2`
    and `1`, with `log 2`-coefficient `lcmUpTo n * logCentral n`. -/
theorem logInt_arithmetic (n : ℕ) :
    ∃ p : ℤ, (lcmUpTo n : ℝ) * logInt n
      = ((lcmUpTo n * logCentral n : ℕ) : ℝ) * Real.log 2 - p := by
  have hexp : logInt n = ∑ j ∈ Finset.range (2 * n + 1),
      ∫ u in (1 : ℝ)..2,
        (((-1) ^ n * (logPoly n).coeff j : ℤ) : ℝ) * u ^ ((j : ℤ) - ((n : ℤ) + 1)) := by
    unfold logInt
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact logIntegrand_expand n u (by linarith [hu.1])
    · intro j _
      exact (intervalIntegral.intervalIntegrable_zpow
        (Or.inr zero_notMem_uIcc_one_two)).const_mul _
  have hmem : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hcentral : (∫ u in (1 : ℝ)..2,
      (((-1) ^ n * (logPoly n).coeff n : ℤ) : ℝ) * u ^ ((n : ℤ) - ((n : ℤ) + 1)))
      = (logCentral n : ℝ) * Real.log 2 := by
    have e1 : ((n : ℤ) - ((n : ℤ) + 1)) = -1 := by ring
    have e2 : ((-1 : ℤ) ^ n * (logPoly n).coeff n) = (logCentral n : ℤ) := by
      rw [logPoly_coeff_central, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]
    rw [e1, e2, intervalIntegral.integral_const_mul]
    simp only [zpow_neg_one]
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]
    simp
  have hrest : ∃ t : ℤ, (lcmUpTo n : ℝ) * ∑ j ∈ (Finset.range (2 * n + 1)).erase n,
      ∫ u in (1 : ℝ)..2,
        (((-1) ^ n * (logPoly n).coeff j : ℤ) : ℝ) * u ^ ((j : ℤ) - ((n : ℤ) + 1)) = t := by
    rw [Finset.mul_sum]
    apply Finset.sum_induction _ (fun x : ℝ => ∃ t : ℤ, x = t)
    · rintro a b ⟨ta, rfl⟩ ⟨tb, rfl⟩
      exact ⟨ta + tb, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      obtain ⟨hjn, hj2⟩ := hj
      rw [term_integral _ _ (by omega)]
      rcases Nat.lt_or_ge n j with hgt | hle
      · obtain ⟨k, hk⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
        exact term_int_pos (lcmUpTo n) k _ _ (by omega) (dvd_lcmUpTo (by omega) (by omega))
          (by omega)
      · obtain ⟨k, hk⟩ : ∃ k, n = j + k := ⟨n - j, by omega⟩
        obtain ⟨c', hc'⟩ := two_pow_dvd_logPoly_coeff n j hle
        have hk' : n - j = k := by omega
        rw [hk'] at hc'
        have es : ((-1 : ℤ) ^ n * (logPoly n).coeff j) = 2 ^ k * ((-1) ^ n * c') := by
          rw [hc']; ring
        rw [es]
        exact term_int_neg (lcmUpTo n) k _ _ (by omega) (dvd_lcmUpTo (by omega) (by omega))
          (by omega)
  obtain ⟨t, ht⟩ := hrest
  refine ⟨-t, ?_⟩
  rw [hexp, ← Finset.add_sum_erase _ _ hmem, mul_add, ht, hcentral]
  push_cast
  ring

end CollatzAnalytic
