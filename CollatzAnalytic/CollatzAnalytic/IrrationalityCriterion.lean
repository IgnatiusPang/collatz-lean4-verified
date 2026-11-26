import CollatzAnalytic.PadeCriterion

/-!
# Phase 39B: Irrationality-measure criterion for a single real number

One-number version of `PadeCriterion.lean`. If integer sequences `q, p` satisfy
`|q n| ≤ C Q ^ n`, `|q n * θ - p n| ≤ c / σ ^ n` and `p n * q (n + 1) ≠ p (n + 1) * q n`, and
`Q ≤ σ ^ κ`, then for all integers `M ≥ 1`, `N`:

`1 ≤ |M θ - N| * (2 C (2 c σ²) ^ κ * M ^ κ)`.
-/

namespace CollatzAnalytic

/-- Rational approximations `p n / q n ≈ θ` with exponential growth and decay rates. -/
structure Approximants1 (θ C c Q σ : ℝ) where
  q : ℕ → ℤ
  p : ℕ → ℤ
  growth : ∀ n, |(q n : ℝ)| ≤ C * Q ^ n
  decay : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ c / σ ^ n
  nondeg : ∀ n, p n * q (n + 1) ≠ p (n + 1) * q n

variable {θ C c Q σ : ℝ}

theorem Approximants1.exists_nonvanishing (a : Approximants1 θ C c Q σ) (M N : ℤ) (hM : M ≠ 0)
    (n : ℕ) : M * a.p n - N * a.q n ≠ 0 ∨ M * a.p (n + 1) - N * a.q (n + 1) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hdet : M * (a.p n * a.q (n + 1) - a.p (n + 1) * a.q n) = 0 := by
    linear_combination a.q (n + 1) * h1 - a.q n * h2
  rcases mul_eq_zero.mp hdet with h0 | h0
  · exact hM h0
  · exact a.nondeg n (sub_eq_zero.mp h0)

theorem Approximants1.form_ge_at (a : Approximants1 θ C c Q σ) (hσ : 0 < σ) (M N : ℤ)
    (hM : 1 ≤ M) (m : ℕ) (hne : M * a.p m - N * a.q m ≠ 0) (hsmall : 2 * c * M ≤ σ ^ m) :
    1 ≤ |(M : ℝ) * θ - N| * (2 * |(a.q m : ℝ)|) := by
  have hpow : 0 < σ ^ m := pow_pos hσ m
  have hd := a.decay m
  have hM0 : (0 : ℝ) ≤ M := by exact_mod_cast (by omega : (0 : ℤ) ≤ M)
  have hint : (1 : ℝ) ≤ |((M * a.p m - N * a.q m : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hbound : c * M / σ ^ m ≤ 1 / 2 := by
    rw [div_le_iff₀ hpow]; linarith
  have he : |(M : ℝ) * ((a.q m : ℝ) * θ - (a.p m : ℝ))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hM0]
    calc (M : ℝ) * |(a.q m : ℝ) * θ - (a.p m : ℝ)| ≤ M * (c / σ ^ m) :=
          mul_le_mul_of_nonneg_left hd hM0
      _ = c * M / σ ^ m := by ring
      _ ≤ 1 / 2 := hbound
  have hid : ((M * a.p m - N * a.q m : ℤ) : ℝ)
      = (M : ℝ) * ((a.q m : ℝ) * θ - (a.p m : ℝ)) * (-1)
        + (a.q m : ℝ) * ((M : ℝ) * θ - N) := by
    push_cast; ring
  have hq : (1 : ℝ) / 2 ≤ |(a.q m : ℝ) * ((M : ℝ) * θ - N)| := by
    have h2 := abs_add_le ((M : ℝ) * ((a.q m : ℝ) * θ - (a.p m : ℝ)) * (-1))
      ((a.q m : ℝ) * ((M : ℝ) * θ - N))
    rw [← hid] at h2
    have e : |(M : ℝ) * ((a.q m : ℝ) * θ - (a.p m : ℝ)) * (-1)|
        = |(M : ℝ) * ((a.q m : ℝ) * θ - (a.p m : ℝ))| := by
      rw [abs_mul, abs_neg, abs_one, mul_one]
    rw [e] at h2
    linarith
  rw [abs_mul] at hq
  have e : |(M : ℝ) * θ - N| * (2 * |(a.q m : ℝ)|)
      = 2 * (|(a.q m : ℝ)| * |(M : ℝ) * θ - N|) := by ring
  rw [e]; linarith

/-- **Criterion, index form.** -/
theorem Approximants1.form_ge (a : Approximants1 θ C c Q σ) (hσ : 1 ≤ σ) (hQ : 1 ≤ Q)
    (hC : 0 < C) (M N : ℤ) (hM : 1 ≤ M) (n : ℕ) (hsmall : 2 * c * M ≤ σ ^ n) :
    1 ≤ |(M : ℝ) * θ - N| * (2 * C * Q ^ (n + 1)) := by
  have hσ0 : 0 < σ := by linarith
  have key : ∀ m, n ≤ m → m ≤ n + 1 → M * a.p m - N * a.q m ≠ 0 →
      1 ≤ |(M : ℝ) * θ - N| * (2 * C * Q ^ (n + 1)) := by
    intro m h1 h2 hne
    have hs : 2 * c * M ≤ σ ^ m := le_trans hsmall (pow_le_pow_right₀ hσ h1)
    have h := a.form_ge_at hσ0 M N hM m hne hs
    have hq : |(a.q m : ℝ)| ≤ C * Q ^ (n + 1) :=
      le_trans (a.growth m) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ h2) hC.le)
    calc (1 : ℝ) ≤ |(M : ℝ) * θ - N| * (2 * |(a.q m : ℝ)|) := h
      _ ≤ |(M : ℝ) * θ - N| * (2 * C * Q ^ (n + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          linarith
  rcases a.exists_nonvanishing M N (by omega) n with h | h
  · exact key n le_rfl (by omega) h
  · exact key (n + 1) (by omega) le_rfl h

/-- **Irrationality-measure criterion.** If `Q ≤ σ ^ κ` then
    `|M θ - N| ≥ 1 / (K M ^ κ)` with `K = 2 C (2 c σ²) ^ κ`. -/
theorem Approximants1.measure (a : Approximants1 θ C c Q σ) (hσ : 1 < σ) (hQ : 1 ≤ Q)
    (hC : 0 < C) (hc : 1 ≤ 2 * c) (κ : ℕ) (hκ : Q ≤ σ ^ κ) (M N : ℤ) (hM : 1 ≤ M) :
    1 ≤ |(M : ℝ) * θ - N| * (2 * C * (2 * c * σ ^ 2) ^ κ * (M : ℝ) ^ κ) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx : 1 ≤ 2 * c * M := by nlinarith
  have hσ0 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_pow_window σ (2 * c * M) hσ hx
  have h := a.form_ge hσ.le hQ hC M N hM n hn1
  have hpow : Q ^ (n + 1) ≤ (2 * c * σ ^ 2) ^ κ * (M : ℝ) ^ κ := by
    calc Q ^ (n + 1) ≤ (σ ^ κ) ^ (n + 1) := pow_le_pow_left₀ (by linarith) hκ _
      _ = (σ ^ (n + 1)) ^ κ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 * c * M * σ * σ) ^ κ := by
          apply pow_le_pow_left₀ (by positivity)
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right hn2 hσ0.le
      _ = (2 * c * σ ^ 2) ^ κ * (M : ℝ) ^ κ := by rw [← mul_pow]; ring
  calc (1 : ℝ) ≤ |(M : ℝ) * θ - N| * (2 * C * Q ^ (n + 1)) := h
    _ ≤ |(M : ℝ) * θ - N| * (2 * C * ((2 * c * σ ^ 2) ^ κ * (M : ℝ) ^ κ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = |(M : ℝ) * θ - N| * (2 * C * (2 * c * σ ^ 2) ^ κ * (M : ℝ) ^ κ) := by ring

end CollatzAnalytic
