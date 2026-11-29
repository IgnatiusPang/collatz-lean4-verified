import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Phase 64 Milestone 3 (Attack B1 part 2): Unit-Circle Galois Classification & Height Bounds

The closed-cycle Galois equation `(z + 1)^A = z^S` (`A` odd steps, `S` total steps) is studied at
**all** complex roots, not only the real Perron root `ρ ∈ (1, 2)`.

1. **`Φ₃` classification (`phi3_dvd_iff`):**
   `(X^2 + X + 1) ∣ (X + 1)^A - X^S ↔ Even A ∧ (2 * A) % 3 = S % 3`.
2. **Unit-circle roots are cube roots of unity (`unit_circle_root_is_cube_root`):** if `‖ζ‖ = 1`,
   `1 ≤ A` and `(ζ + 1)^A = ζ^S` then `‖ζ + 1‖ = 1` and `ζ^2 + ζ + 1 = 0`.
3. **Off-circle theorem (`galois_cycle_roots_off_unit_circle`):** outside the resonance
   `Even A ∧ (2 * A) % 3 = S % 3`, **every** root of `(z + 1)^A = z^S` satisfies `‖ζ‖ ≠ 1`, so
   unit-circle-modulus arguments (barrier `B-19`) never see these roots.
4. **Archimedean height bound (`nonneg_coeff_eval₂_norm_le`):** a polynomial with non-negative
   integer coefficients satisfies `‖P(ζ)‖ ≤ P(1) * max 1 ‖ζ‖ ^ natDegree P` at every `ζ : ℂ`.
-/

namespace CollatzAnalytic.GaloisCycleHeightBounds

open Polynomial

/-- The third cyclotomic polynomial `Φ₃ = X^2 + X + 1` over `ℤ`. -/
noncomputable def phi3 : Polynomial ℤ := X ^ 2 + X + 1

theorem phi3_monic : phi3.Monic := by
  unfold phi3
  monicity!

theorem phi3_natDegree : phi3.natDegree = 2 := by
  unfold phi3
  compute_degree!

private lemma seven_dvd_iff (A S : ℕ) :
    (3 : ZMod 7) ^ A = 2 ^ S ↔ Even A ∧ (2 * A) % 3 = S % 3 := by
  have h3 : (3 : ZMod 7) ^ A = 3 ^ (A % 6) := by
    conv_lhs => rw [← Nat.div_add_mod A 6, pow_add, pow_mul]
    have : (3 : ZMod 7) ^ 6 = 1 := by decide
    rw [this, one_pow, one_mul]
  have h2 : (2 : ZMod 7) ^ S = 2 ^ (S % 3) := by
    conv_lhs => rw [← Nat.div_add_mod S 3, pow_add, pow_mul]
    have : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [this, one_pow, one_mul]
  rw [h3, h2, Nat.even_iff]
  have hA : A % 6 < 6 := Nat.mod_lt _ (by decide)
  have hS : S % 3 < 3 := Nat.mod_lt _ (by decide)
  have hA2 : A % 2 = (A % 6) % 2 := by omega
  have hA3 : (2 * A) % 3 = (2 * (A % 6)) % 3 := by omega
  rw [hA2, hA3]
  generalize A % 6 = a at hA ⊢
  generalize S % 3 = s at hS ⊢
  interval_cases a <;> interval_cases s <;> decide

/-- **`Φ₃` resonance classification (`phi3_dvd_iff`).** -/
theorem phi3_dvd_iff (A S : ℕ) :
    phi3 ∣ ((X + 1 : Polynomial ℤ) ^ A - X ^ S) ↔ Even A ∧ (2 * A) % 3 = S % 3 := by
  constructor
  · rintro ⟨Q, hQ⟩
    rw [← seven_dvd_iff]
    have hev := congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod 7)) 2) hQ
    simp only [phi3, eval₂_sub, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, eval₂_mul] at hev
    have h7 : ((2 : ZMod 7) ^ 2 + 2 + 1) = 0 := by decide
    have h21 : ((2 : ZMod 7) + 1) = 3 := by decide
    rw [h7, zero_mul, h21] at hev
    exact sub_eq_zero.mp hev
  · rintro ⟨hA, hmod⟩
    obtain ⟨a, rfl⟩ := hA
    have h1 : phi3 ∣ ((X + 1 : Polynomial ℤ) ^ (a + a) - X ^ a) := by
      have hbase : phi3 ∣ ((X + 1 : Polynomial ℤ) ^ 2 - X) := ⟨1, by unfold phi3; ring⟩
      have hpow : ((X + 1 : Polynomial ℤ) ^ 2 - X) ∣ (((X + 1 : Polynomial ℤ) ^ 2) ^ a - X ^ a) :=
        sub_dvd_pow_sub_pow _ _ a
      have hre : (X + 1 : Polynomial ℤ) ^ (a + a) = ((X + 1) ^ 2) ^ a := by
        rw [← pow_mul, two_mul]
      rw [hre]
      exact dvd_trans hbase hpow
    have hcube : phi3 ∣ ((X : Polynomial ℤ) ^ 3 - 1) := ⟨X - 1, by unfold phi3; ring⟩
    have hk : ∀ k : ℕ, phi3 ∣ ((X : Polynomial ℤ) ^ (3 * k) - 1) := by
      intro k
      have h := sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ 3) 1 k
      rw [one_pow, ← pow_mul] at h
      exact dvd_trans hcube h
    have h2 : phi3 ∣ ((X : Polynomial ℤ) ^ a - X ^ S) := by
      have hmod' : a % 3 = S % 3 := by omega
      rcases Nat.le_total a S with hle | hle
      · obtain ⟨k, hk'⟩ : ∃ k, S = a + 3 * k := ⟨(S - a) / 3, by omega⟩
        have : (X : Polynomial ℤ) ^ a - X ^ S = -(X ^ a * (X ^ (3 * k) - 1)) := by
          rw [hk', pow_add]; ring
        rw [this]
        exact (dvd_neg).mpr (Dvd.dvd.mul_left (hk k) _)
      · obtain ⟨k, hk'⟩ : ∃ k, a = S + 3 * k := ⟨(a - S) / 3, by omega⟩
        have : (X : Polynomial ℤ) ^ a - X ^ S = X ^ S * (X ^ (3 * k) - 1) := by
          rw [hk', pow_add]; ring
        rw [this]
        exact Dvd.dvd.mul_left (hk k) _
    have hsum : (X + 1 : Polynomial ℤ) ^ (a + a) - X ^ S =
        ((X + 1) ^ (a + a) - X ^ a) + (X ^ a - X ^ S) := by ring
    rw [hsum]
    exact dvd_add h1 h2

/-- **Unit-circle Galois roots are primitive cube roots of unity.** -/
theorem unit_circle_root_is_cube_root (A S : ℕ) (hA : 1 ≤ A) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hroot : (ζ + 1) ^ A = ζ ^ S) : ‖ζ + 1‖ = 1 ∧ ζ ^ 2 + ζ + 1 = 0 := by
  have hnorm : ‖ζ + 1‖ ^ A = 1 := by
    rw [← norm_pow, hroot, norm_pow, hζ, one_pow]
  have h1 : ‖ζ + 1‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hnorm
  refine ⟨h1, ?_⟩
  have hsq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
  have hsq1 : Complex.normSq (ζ + 1) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  rw [Complex.normSq_apply] at hsq hsq1
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hsq1
  have hre : ζ.re = -1 / 2 := by nlinarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, pow_two, Complex.mul_re]
    nlinarith
  · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, pow_two, Complex.mul_im]
    rw [hre]; ring

/-- A complex root of `Φ₃` annihilating an integer polynomial forces `Φ₃ ∣ P` in `ℤ[X]`. -/
theorem phi3_dvd_of_complex_root (P : Polynomial ℤ) (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hP : P.eval₂ (Int.castRingHom ℂ) ζ = 0) : phi3 ∣ P := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd phi3_monic]
  set R := P %ₘ phi3 with hR
  have hne1 : phi3 ≠ 1 := by
    intro h
    have := phi3_natDegree
    rw [h, natDegree_one] at this
    omega
  have hnat : R.natDegree < 2 := by
    have := Polynomial.natDegree_modByMonic_lt P phi3_monic hne1
    rwa [phi3_natDegree] at this
  have hdeg1 : R.degree ≤ 1 :=
    Polynomial.degree_le_of_natDegree_le (n := 1) (Nat.lt_succ_iff.mp hnat)
  have hRform := Polynomial.eq_X_add_C_of_degree_le_one hdeg1
  have hsplit := Polynomial.modByMonic_add_div P phi3
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) ζ) hsplit
  rw [hP, eval₂_add, eval₂_mul] at hev
  have hphi : phi3.eval₂ (Int.castRingHom ℂ) ζ = 0 := by
    unfold phi3
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    exact hζ
  rw [hphi, zero_mul, add_zero, ← hR, hRform] at hev
  have hlin : ((R.coeff 1 : ℤ) : ℂ) * ζ + ((R.coeff 0 : ℤ) : ℂ) = 0 := by
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C] at hev
    simpa using hev
  have him_ne : ζ.im ≠ 0 := by
    intro him
    have hre := congrArg Complex.re hζ
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, pow_two, Complex.mul_re, him,
      mul_zero, sub_zero] at hre
    nlinarith [sq_nonneg (ζ.re + 1 / 2)]
  have himv := congrArg Complex.im hlin
  have hrev := congrArg Complex.re hlin
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at himv
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at hrev
  have hb : ((R.coeff 1 : ℤ) : ℝ) = 0 := by
    rcases mul_eq_zero.mp himv with h | h
    · exact h
    · exact absurd h him_ne
  rw [hb, zero_mul, zero_add] at hrev
  have hb' : R.coeff 1 = 0 := by exact_mod_cast hb
  have ha' : R.coeff 0 = 0 := by exact_mod_cast hrev
  rw [hRform, hb', ha']
  simp

/-- **Off-circle theorem (`galois_cycle_roots_off_unit_circle`):** outside the `Φ₃` resonance
    `Even A ∧ (2 * A) % 3 = S % 3`, every complex root of the cycle equation `(z + 1)^A = z^S`
    (`1 ≤ A`) lies strictly off the unit circle. -/
theorem galois_cycle_roots_off_unit_circle (A S : ℕ) (hA : 1 ≤ A)
    (hres : ¬ (Even A ∧ (2 * A) % 3 = S % 3)) (ζ : ℂ) (hroot : (ζ + 1) ^ A = ζ ^ S) :
    ‖ζ‖ ≠ 1 := by
  intro hζ
  obtain ⟨_, hcube⟩ := unit_circle_root_is_cube_root A S hA ζ hζ hroot
  have hP : ((X + 1 : Polynomial ℤ) ^ A - X ^ S).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
    simp only [eval₂_sub, eval₂_pow, eval₂_add, eval₂_X, eval₂_one]
    exact sub_eq_zero.mpr hroot
  exact hres ((phi3_dvd_iff A S).mp (phi3_dvd_of_complex_root _ ζ hcube hP))

/-- **Archimedean `{0, 1}`-type height bound (`nonneg_coeff_eval₂_norm_le`):** for an integer
    polynomial with non-negative coefficients, `‖P(ζ)‖ ≤ P(1) * max 1 ‖ζ‖ ^ natDegree P`. -/
theorem nonneg_coeff_eval₂_norm_le (P : Polynomial ℤ) (hP : ∀ i, 0 ≤ P.coeff i) (ζ : ℂ) :
    ‖P.eval₂ (Int.castRingHom ℂ) ζ‖ ≤ ((P.eval 1 : ℤ) : ℝ) * max 1 ‖ζ‖ ^ P.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : (0 : ℝ) ≤ ((P.coeff i : ℤ) : ℝ) := by exact_mod_cast hP i
  rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast, abs_of_nonneg hc, one_pow, mul_one]
  have hM : (1 : ℝ) ≤ max 1 ‖ζ‖ := le_max_left _ _
  have hpow : ‖ζ‖ ^ i ≤ max 1 ‖ζ‖ ^ P.natDegree :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans (pow_le_pow_right₀ hM hi')
  exact mul_le_mul_of_nonneg_left hpow hc

/-! ### Closure of non-negative-coefficient integer polynomials -/

/-- `P` has non-negative integer coefficients. -/
def NonnegCoeff (P : Polynomial ℤ) : Prop := ∀ i, 0 ≤ P.coeff i

theorem NonnegCoeff.add {P Q : Polynomial ℤ} (hP : NonnegCoeff P) (hQ : NonnegCoeff Q) :
    NonnegCoeff (P + Q) := fun i => by
  rw [coeff_add]; exact add_nonneg (hP i) (hQ i)

theorem NonnegCoeff.mul {P Q : Polynomial ℤ} (hP : NonnegCoeff P) (hQ : NonnegCoeff Q) :
    NonnegCoeff (P * Q) := fun i => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

theorem NonnegCoeff.zero : NonnegCoeff 0 := fun i => by simp

theorem NonnegCoeff.one : NonnegCoeff 1 := fun i => by
  rw [coeff_one]; split <;> decide

theorem NonnegCoeff.X : NonnegCoeff (X : Polynomial ℤ) := fun i => by
  rw [coeff_X]; split <;> decide

theorem NonnegCoeff.pow {P : Polynomial ℤ} (hP : NonnegCoeff P) (n : ℕ) : NonnegCoeff (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact NonnegCoeff.one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

theorem NonnegCoeff.sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, NonnegCoeff (f i)) : NonnegCoeff (∑ i ∈ s, f i) :=
  Finset.sum_induction f NonnegCoeff (fun _ _ ha hb => ha.add hb) NonnegCoeff.zero h

/-- **Non-vacuity:** the classical cycle shape `(A, S) = (17, 27)` (`3^17 < 2^27 = 134,217,728`) is
    off-resonance (`A` odd), while `(A, S) = (2, 1)` is resonant: `Φ₃ ∣ (X + 1)^2 - X`. -/
example : 3 ^ 17 < 2 ^ 27 ∧ 134217728 = 2 ^ 27 ∧
    (∀ ζ : ℂ, (ζ + 1) ^ 17 = ζ ^ 27 → ‖ζ‖ ≠ 1) ∧
    phi3 ∣ ((X + 1 : Polynomial ℤ) ^ 2 - X ^ 1) := by
  refine ⟨by decide, by decide, fun ζ h => ?_, ?_⟩
  · exact galois_cycle_roots_off_unit_circle 17 27 (by decide) (by decide) ζ h
  · exact (phi3_dvd_iff 2 1).mpr (by decide)

end CollatzAnalytic.GaloisCycleHeightBounds
