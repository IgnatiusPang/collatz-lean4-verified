import PerfectoidBridge.Stage4ConditionalClosure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Phase 57 (Frontier 2): Breuil–Kisin Real Generating Spectrum & Golden-Ratio Contraction (`B-17`)

Evaluates the canonical Breuil–Kisin polynomial `binPoly n` continuously across real bases `q > 0`
(`binPolyReal q n`), investigating the Golden Ratio `φ = (1 + √5) / 2` where `1 + φ = φ²`:

1. **Real Carry-Transfer Identity & 4-Foil Asymmetry (`syracuseStep_binPolyReal_identity`,
   `one_le_bkCarryReal_of_odd`, `minus_five_zero_bkCarry`):**
   Every odd integer `n` satisfies
   `(q + 1) * P_n(q) + 1 - q^v * P_{S(n)}(q) = (2 - q) * C_n(q)` with `C_n(q) ≥ 1` for all
   `q ≥ 0` (driven by `+1` carry at bit `0`, breaking on `3n - 1` at `n = 5` where carry = `0`).
2. **Unconditional Golden-Ratio Contraction (`goldenRatio_syracuse_drop_of_val_ge_three`,
   `goldenRatio_syracuse_drop_of_val_two_high_carry`, `goldenRatio_syracuse_tie_two_pow_add_one`):**
   At `q = φ` (`1 < φ < 2`, `φ² = φ + 1`, `(2 - φ) * φ² = 1`):
   - `P_{S(n)}(φ) < P_n(φ)` holds unconditionally for EVERY odd `n` with `syracuseVal n ≥ 3`;
   - for `syracuseVal n = 2`, `P_{S(n)}(φ) < P_n(φ)` whenever `φ² < C_n(φ)` (in particular,
     whenever `bkCarryPoly n` has any carry `≥ 1` at bit `k ≥ 2`, witnessed above `2^27` by `2^28 + 25`);
   - exact critical tie `P_{S(2^B + 1)}(φ) = P_{2^B + 1}(φ)` holds for every `B ≥ 3`.
3. **Barrier `B-17` — Positive Linear Spectral `binPoly` Impossibility
   (`no_positive_spectral_binPoly_lyapunov_above_threshold`):**
   No finite non-empty positive linear combination `∑ w_i * P_n(q_i)` (`w_i > 0, q_i > 0`) can
   strictly decrease in 1 Syracuse step above any threshold `M`: `2^B + 1` breaks every spectrum
   supported on `(0, 1]`, while Mersenne `2^B - 1` breaks every spectrum reaching `(1, ∞)`.
-/

namespace PerfectoidBridge

open scoped BigOperators
open Polynomial CollatzLean

noncomputable section

/-- Continuous real evaluation `P_n(q)` of the canonical Breuil–Kisin binary polynomial `binPoly n`. -/
def binPolyReal (q : ℝ) (n : ℕ) : ℝ :=
  Polynomial.eval₂ (Int.castRingHom ℝ) q (binPoly n)

/-- Continuous real evaluation `C_n(q)` of the total Breuil–Kisin `(×3 and +1)` carry polynomial. -/
def bkCarryReal (q : ℝ) (n : ℕ) : ℝ :=
  Polynomial.eval₂ (Int.castRingHom ℝ) q (bkCarryPoly n)

/-- **Real Breuil–Kisin Syracuse Carry-Transfer Law:**
    for all `q : ℝ` and `n : ℕ`,
    `(q + 1) * binPolyReal q n + 1 - q^(v₂(3n+1)) * binPolyReal q (S(n)) = (2 - q) * bkCarryReal q n`. -/
theorem syracuseStep_binPolyReal_identity (q : ℝ) (n : ℕ) :
    (q + 1) * binPolyReal q n + 1 - q ^ syracuseVal n * binPolyReal q (syracuseStep n) =
      (2 - q) * bkCarryReal q n := by
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) q) (syracuseStep_binPoly_eisenstein n)
  simp only [bkOddRaw, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat] at h
  simpa [binPolyReal, bkCarryReal] using h

theorem binPolyReal_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ binPolyReal q n := by
  unfold binPolyReal
  rw [Polynomial.eval₂_eq_sum_range]
  apply Finset.sum_nonneg
  intro k _
  have hc0 : (0 : ℤ) ≤ (binPoly n).coeff k := by
    rcases binPoly_coeff_zero_or_one n k with h | h <;> simp [h]
  have hc_r : (0 : ℝ) ≤ (Int.castRingHom ℝ) ((binPoly n).coeff k) := by
    simp only [eq_intCast]
    exact_mod_cast hc0
  exact mul_nonneg hc_r (pow_nonneg hq k)

theorem one_le_binPolyReal_of_odd {n : ℕ} (hodd : n % 2 = 1) {q : ℝ} (hq : 0 ≤ q) :
    1 ≤ binPolyReal q n := by
  unfold binPolyReal
  have hpos : 0 < n := by omega
  rw [binPoly_step hpos, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
  simp only [eq_intCast, hodd, Nat.cast_one, Int.cast_one]
  have hdiv := binPolyReal_nonneg hq (n / 2)
  unfold binPolyReal at hdiv
  nlinarith

theorem bkCarryPoly_coeff_nonneg (n k : ℕ) : 0 ≤ (bkCarryPoly n).coeff k := by
  unfold bkCarryPoly
  rw [Polynomial.coeff_add]
  exact add_nonneg (bkAddCarry_coeff_nonneg _ _ k) (bkAddCarry_coeff_nonneg _ _ k)

private theorem bkCarryPoly_coeff_zero_pos {n : ℕ} (hodd : n % 2 = 1) :
    1 ≤ (bkCarryPoly n).coeff 0 := by
  have hc0 : 1 ≤ (bkAddCarry (3 * n) 1).coeff 0 := by
    have hpos3 : 0 < 3 * n := by omega
    have hmod3 : (3 * n) % 2 = 1 := by omega
    rw [bkAddCarry_step hpos3 (by decide)]
    simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
    omega
  unfold bkCarryPoly
  rw [Polynomial.coeff_add]
  have h1 := bkAddCarry_coeff_nonneg (2 * n) n 0
  omega

/-- Every odd `n` injects at least `1` bit-0 carry into `bkCarryReal q n` for all `q ≥ 0`. -/
theorem one_le_bkCarryReal_of_odd {n : ℕ} (hodd : n % 2 = 1) {q : ℝ} (hq : 0 ≤ q) :
    1 ≤ bkCarryReal q n := by
  have hc_ge := bkCarryPoly_coeff_zero_pos hodd
  unfold bkCarryReal
  rw [Polynomial.eval₂_eq_sum_range]
  have hdeg0 : 0 ∈ Finset.range ((bkCarryPoly n).natDegree + 1) := Finset.mem_range.mpr (by omega)
  have hsplit := Finset.add_sum_erase (Finset.range ((bkCarryPoly n).natDegree + 1))
    (fun k => (Int.castRingHom ℝ ((bkCarryPoly n).coeff k)) * q ^ k) hdeg0
  have hrest_nonneg : 0 ≤ ∑ k ∈ (Finset.range ((bkCarryPoly n).natDegree + 1)).erase 0,
      (Int.castRingHom ℝ ((bkCarryPoly n).coeff k)) * q ^ k := by
    apply Finset.sum_nonneg
    intro k _
    have hcn : (0 : ℝ) ≤ Int.castRingHom ℝ ((bkCarryPoly n).coeff k) := by
      simp only [eq_intCast]
      exact_mod_cast bkCarryPoly_coeff_nonneg n k
    exact mul_nonneg hcn (pow_nonneg hq k)
  have h0_ge : (1 : ℝ) ≤ (Int.castRingHom ℝ ((bkCarryPoly n).coeff 0)) * q ^ 0 := by
    simp only [pow_zero, mul_one, eq_intCast]
    exact_mod_cast hc_ge
  linarith

/-- Whenever `bkCarryPoly n` also has a carry `≥ 1` at bit `k ≥ 2` and `1 ≤ q`,
    we have `1 + q^2 ≤ C_n(q)`. -/
theorem one_add_sq_le_bkCarryReal_of_high_carry {n k : ℕ} (hodd : n % 2 = 1) (hk : 2 ≤ k)
    (hck : 1 ≤ (bkCarryPoly n).coeff k) {q : ℝ} (hq : 1 ≤ q) :
    1 + q ^ 2 ≤ bkCarryReal q n := by
  have hc0 := bkCarryPoly_coeff_zero_pos hodd
  unfold bkCarryReal
  rw [Polynomial.eval₂_eq_sum_range]
  have hk_mem : k ∈ Finset.range ((bkCarryPoly n).natDegree + 1) := by
    rw [Finset.mem_range]
    by_contra hnot
    have hle : (bkCarryPoly n).natDegree < k := by omega
    have hz : (bkCarryPoly n).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hle
    omega
  have h0_mem : 0 ∈ (Finset.range ((bkCarryPoly n).natDegree + 1)).erase k := by
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have hsplit1 := Finset.add_sum_erase (Finset.range ((bkCarryPoly n).natDegree + 1))
    (fun j => (Int.castRingHom ℝ ((bkCarryPoly n).coeff j)) * q ^ j) hk_mem
  have hsplit2 := Finset.add_sum_erase ((Finset.range ((bkCarryPoly n).natDegree + 1)).erase k)
    (fun j => (Int.castRingHom ℝ ((bkCarryPoly n).coeff j)) * q ^ j) h0_mem
  have hrest_nonneg : 0 ≤ ∑ j ∈ ((Finset.range ((bkCarryPoly n).natDegree + 1)).erase k).erase 0,
      (Int.castRingHom ℝ ((bkCarryPoly n).coeff j)) * q ^ j := by
    apply Finset.sum_nonneg
    intro j _
    have hcn : (0 : ℝ) ≤ Int.castRingHom ℝ ((bkCarryPoly n).coeff j) := by
      simp only [eq_intCast]
      exact_mod_cast bkCarryPoly_coeff_nonneg n j
    exact mul_nonneg hcn (pow_nonneg (by linarith) j)
  have h0_ge : (1 : ℝ) ≤ (Int.castRingHom ℝ ((bkCarryPoly n).coeff 0)) * q ^ 0 := by
    simp only [pow_zero, mul_one, eq_intCast]
    exact_mod_cast hc0
  have hqk : q ^ 2 ≤ q ^ k := pow_le_pow_right₀ hq hk
  have hk_ge : q ^ 2 ≤ (Int.castRingHom ℝ ((bkCarryPoly n).coeff k)) * q ^ k := by
    have hck_r : (1 : ℝ) ≤ Int.castRingHom ℝ ((bkCarryPoly n).coeff k) := by
      simp only [eq_intCast]
      exact_mod_cast hck
    have hq2_nonneg : 0 ≤ q ^ 2 := by positivity
    nlinarith
  linarith

/-- Binary block-splitting identity for `binPoly`:
    for `r < 2^k`, `binPoly (r + 2^k * m) = binPoly r + X^k * binPoly m`. -/
theorem binPoly_add_mul_two_pow :
    ∀ k r m : ℕ, r < 2 ^ k → binPoly (r + 2 ^ k * m) = binPoly r + Polynomial.X ^ k * binPoly m
  | 0, r, m, hr => by
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [binPoly_zero]
  | k + 1, r, m, hr => by
    rcases Nat.eq_zero_or_pos (r + 2 ^ (k + 1) * m) with hz | hpos
    · have hr0 : r = 0 := by omega
      have hm0 : m = 0 := by
        have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide)
        nlinarith
      subst hr0 hm0
      simp [binPoly_zero]
    · have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ', Nat.mul_comm]
      have hdiv_lt : r / 2 < 2 ^ k := by rw [h2k] at hr; omega
      have ih := binPoly_add_mul_two_pow k (r / 2) m hdiv_lt
      have hmod : (r + 2 ^ (k + 1) * m) % 2 = r % 2 := by
        rw [h2k, Nat.mul_assoc]
        simp [Nat.add_mul_mod_self_left]
      have hdiv : (r + 2 ^ (k + 1) * m) / 2 = r / 2 + 2 ^ k * m := by
        rw [h2k, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      rw [binPoly_step hpos, hmod, hdiv, ih]
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp [binPoly_zero, pow_succ']; ring
      · rw [binPoly_step hr_pos, pow_succ']
        ring

/-- **Foil 1 Contrast (`3n - 1` at `n = 5`):** replacing `+1` by `-1` eliminates the carry polynomial
    entirely (`(X + 1) * P_5(X) - 1 = X * P_7(X)` identically in `ℤ[X]`). -/
theorem minus_five_zero_bkCarry :
    (Polynomial.X + 1) * binPoly 5 - 1 - Polynomial.X * binPoly 7 = 0 := by
  have h5 : binPoly 5 = 1 + Polynomial.X ^ 2 := by
    rw [binPoly_step (by decide), binPoly_step (by decide), binPoly_step (by decide), binPoly_zero]
    simp; ring
  have h7 : binPoly 7 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [binPoly_step (by decide), binPoly_step (by decide), binPoly_step (by decide), binPoly_zero]
    simp; ring
  rw [h5, h7]
  ring

/-! ### 1. Golden Ratio Fibonacci Resonance & Unconditional Contractions -/

/-- Golden ratio `φ = (1 + √5) / 2`. -/
def goldenRatioVal : ℝ := (1 + Real.sqrt 5) / 2

lemma goldenRatioVal_sq : goldenRatioVal ^ 2 = goldenRatioVal + 1 := by
  unfold goldenRatioVal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]

lemma two_sub_goldenRatioVal_mul_sq : (2 - goldenRatioVal) * goldenRatioVal ^ 2 = 1 := by
  have hsq := goldenRatioVal_sq
  nlinarith

lemma one_lt_goldenRatioVal : 1 < goldenRatioVal := by
  unfold goldenRatioVal
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma goldenRatioVal_lt_two : goldenRatioVal < 2 := by
  unfold goldenRatioVal
  have h3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma oddPart_two_pow_mul_odd (k y : ℕ) (hy : y % 2 = 1) :
    val2 (2 ^ k * y) = k ∧ oddPart (2 ^ k * y) = y := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    have hno : ¬ (0 < y ∧ y % 2 = 0) := by omega
    constructor
    · rw [val2]; simp [hno]
    · rw [oddPart]; simp [hno]
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by rw [Nat.pow_succ', Nat.mul_assoc]
    have hpos1 : 0 < 2 ^ (k + 1) * y := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hy1 : 1 ≤ y := by omega
      have hpy : 1 ≤ 2 ^ k * y := Nat.mul_pos hp hy1
      rw [hmul]; omega
    have hpos2 : (2 ^ (k + 1) * y) % 2 = 0 := by rw [hmul]; omega
    have hdiv : (2 ^ (k + 1) * y) / 2 = 2 ^ k * y := by
      rw [hmul, Nat.mul_div_right _ (by decide)]
    constructor
    · rw [val2]
      simp only [hpos1, hpos2, and_self, ↓reduceDIte, hdiv, ih.1]
    · rw [oddPart]
      simp only [hpos1, hpos2, and_self, ↓reduceDIte, hdiv, ih.2]

private lemma syracuse_val_step_of_eq (n k y : ℕ) (hy : y % 2 = 1)
    (heq : 3 * n + 1 = 2 ^ k * y) :
    syracuseVal n = k ∧ syracuseStep n = y := by
  unfold syracuseVal syracuseStep
  rw [heq]
  exact oddPart_two_pow_mul_odd k y hy

/-- **Golden-Ratio Unconditional Contraction (`v₂ ≥ 3`):**
    for EVERY odd `n` with `3 ≤ syracuseVal n`, `P_{S(n)}(φ) < P_n(φ)` strictly. -/
theorem goldenRatio_syracuse_drop_of_val_ge_three (n : ℕ) (hodd : n % 2 = 1)
    (hv : 3 ≤ syracuseVal n) :
    binPolyReal goldenRatioVal (syracuseStep n) < binPolyReal goldenRatioVal n := by
  have hid := syracuseStep_binPolyReal_identity goldenRatioVal n
  have hφ1 : 1 < goldenRatioVal := one_lt_goldenRatioVal
  have hφ2 : goldenRatioVal < 2 := goldenRatioVal_lt_two
  have hφ_nonneg : 0 ≤ goldenRatioVal := by linarith
  have hc1 : 1 ≤ bkCarryReal goldenRatioVal n := one_le_bkCarryReal_of_odd hodd hφ_nonneg
  have hp1 : 1 ≤ binPolyReal goldenRatioVal n := one_le_binPolyReal_of_odd hodd hφ_nonneg
  have hP_pos : 0 < binPolyReal goldenRatioVal (syracuseStep n) := by
    linarith [one_le_binPolyReal_of_odd (syracuseStep_odd n) hφ_nonneg]
  have hpow : goldenRatioVal ^ 3 ≤ goldenRatioVal ^ syracuseVal n :=
    pow_le_pow_right₀ hφ1.le hv
  have hφsq := goldenRatioVal_sq
  have h3_le_v : goldenRatioVal ^ 3 * binPolyReal goldenRatioVal (syracuseStep n) ≤
      goldenRatioVal ^ syracuseVal n * binPolyReal goldenRatioVal (syracuseStep n) :=
    mul_le_mul_of_nonneg_right hpow hP_pos.le
  have hcarry_lb : 2 - goldenRatioVal ≤ (2 - goldenRatioVal) * bkCarryReal goldenRatioVal n := by
    nlinarith
  have hφ3 : goldenRatioVal ^ 3 = goldenRatioVal ^ 2 + goldenRatioVal := by
    calc
      goldenRatioVal ^ 3 = goldenRatioVal * goldenRatioVal ^ 2 := by ring
      _ = goldenRatioVal * (goldenRatioVal + 1) := by rw [hφsq]
      _ = goldenRatioVal ^ 2 + goldenRatioVal := by ring
  have hstrict : goldenRatioVal ^ 3 * binPolyReal goldenRatioVal (syracuseStep n) <
      goldenRatioVal ^ 3 * binPolyReal goldenRatioVal n := by
    nlinarith
  have hφ3_pos : 0 < goldenRatioVal ^ 3 := pow_pos (by linarith) 3
  exact (mul_lt_mul_iff_right₀ hφ3_pos).mp hstrict

/-- Explicit Non-Vacuity Witness for `goldenRatio_syracuse_drop_of_val_ge_three` above `2^27`:
    `2^28 + 5 = 268,435,461` (`v₂ = 4`, mapping to `50,331,649`). -/
example : ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧ 3 ≤ syracuseVal n ∧
    binPolyReal goldenRatioVal (syracuseStep n) < binPolyReal goldenRatioVal n := by
  have hvs := syracuse_val_step_of_eq 268435461 4 50331649 (by decide) (by decide)
  have hv : 3 ≤ syracuseVal 268435461 := by omega
  exact ⟨268435461, by decide, by decide, hv,
    goldenRatio_syracuse_drop_of_val_ge_three 268435461 (by decide) hv⟩

/-- **Golden-Ratio High-Carry Contraction (`v₂ = 2`):**
    whenever `syracuseVal n = 2` and `bkCarryReal φ n > φ²`, `P_{S(n)}(φ) < P_n(φ)` strictly. -/
theorem goldenRatio_syracuse_drop_of_val_two_high_carry (n : ℕ)
    (hv : syracuseVal n = 2) (hc : goldenRatioVal ^ 2 < bkCarryReal goldenRatioVal n) :
    binPolyReal goldenRatioVal (syracuseStep n) < binPolyReal goldenRatioVal n := by
  have hid := syracuseStep_binPolyReal_identity goldenRatioVal n
  rw [hv] at hid
  have hφsq := goldenRatioVal_sq
  have hφ_pos : 0 < goldenRatioVal := by linarith [one_lt_goldenRatioVal]
  have h2_sub : 0 < 2 - goldenRatioVal := sub_pos.mpr goldenRatioVal_lt_two
  have hprod : 1 < (2 - goldenRatioVal) * bkCarryReal goldenRatioVal n := by
    have hlt := mul_lt_mul_of_pos_left hc h2_sub
    rw [two_sub_goldenRatioVal_mul_sq] at hlt
    exact hlt
  have hφ2_pos : 0 < goldenRatioVal ^ 2 := pow_pos hφ_pos 2
  have hstrict : goldenRatioVal ^ 2 * binPolyReal goldenRatioVal (syracuseStep n) <
      goldenRatioVal ^ 2 * binPolyReal goldenRatioVal n := by
    rw [← hφsq] at hid
    linarith
  exact (mul_lt_mul_iff_right₀ hφ2_pos).mp hstrict

/-- Explicit Non-Vacuity Witness for `v₂ = 2` high-carry Golden-Ratio contraction above `2^27`:
    `268,435,481 = 25 + 2^28` (`v₂ = 2`, `S(n) = 19 + 3 * 2^26`). -/
example : ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧ syracuseVal n = 2 ∧
    goldenRatioVal ^ 2 < bkCarryReal goldenRatioVal n ∧
    binPolyReal goldenRatioVal (syracuseStep n) < binPolyReal goldenRatioVal n := by
  have hvs := syracuse_val_step_of_eq 268435481 2 201326611 (by decide) (by decide)
  have hb25 : binPoly 25 = 1 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [binPoly_step (by decide), binPoly_step (by decide), binPoly_step (by decide),
      binPoly_step (by decide), binPoly_step (by decide), binPoly_zero]
    simp; ring
  have hb19 : binPoly 19 = 1 + Polynomial.X + Polynomial.X ^ 4 := by
    rw [binPoly_step (by decide), binPoly_step (by decide), binPoly_step (by decide),
      binPoly_step (by decide), binPoly_step (by decide), binPoly_zero]
    simp; ring
  have hb3 : binPoly 3 = 1 + Polynomial.X := by
    rw [binPoly_step (by decide), binPoly_step (by decide), binPoly_zero]
    simp
  have hp_in : binPoly 268435481 = 1 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 28 := by
    rw [show (268435481 : ℕ) = 25 + 2 ^ 28 * 1 by decide,
      binPoly_add_mul_two_pow 28 25 1 (by decide), hb25, binPoly_one]
    ring
  have hp_out : binPoly 201326611 =
      1 + Polynomial.X + Polynomial.X ^ 4 + Polynomial.X ^ 26 * (1 + Polynomial.X) := by
    rw [show (201326611 : ℕ) = 19 + 2 ^ 26 * 3 by decide,
      binPoly_add_mul_two_pow 26 19 3 (by decide), hb19, hb3]
  have hdiff : binPolyReal goldenRatioVal (syracuseStep 268435481) <
      binPolyReal goldenRatioVal 268435481 := by
    rw [hvs.2]
    unfold binPolyReal
    rw [hp_in, hp_out]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_one, eval₂_X]
    have hφsq := goldenRatioVal_sq
    have hφ1 := one_lt_goldenRatioVal
    have htop : goldenRatioVal ^ 26 * (1 + goldenRatioVal) = goldenRatioVal ^ 28 := by
      calc
        goldenRatioVal ^ 26 * (1 + goldenRatioVal)
            = goldenRatioVal ^ 26 * goldenRatioVal ^ 2 := by
              rw [add_comm 1 goldenRatioVal, hφsq]
        _ = goldenRatioVal ^ 28 := by ring
    have h3 : goldenRatioVal < goldenRatioVal ^ 3 := by
      nlinarith
    linarith
  have hc_gt : goldenRatioVal ^ 2 < bkCarryReal goldenRatioVal 268435481 := by
    have hid := syracuseStep_binPolyReal_identity goldenRatioVal 268435481
    rw [hvs.1] at hid
    have hφsq := goldenRatioVal_sq
    have hφ_pos : 0 < goldenRatioVal := by linarith [one_lt_goldenRatioVal]
    have h2sub : 0 < 2 - goldenRatioVal := sub_pos.mpr goldenRatioVal_lt_two
    have hφ2_pos : 0 < goldenRatioVal ^ 2 := pow_pos hφ_pos 2
    have hprod : 1 < (2 - goldenRatioVal) * bkCarryReal goldenRatioVal 268435481 := by
      rw [← hφsq] at hid
      have hpos_mul : 0 < goldenRatioVal ^ 2 *
          (binPolyReal goldenRatioVal 268435481 - binPolyReal goldenRatioVal (syracuseStep 268435481)) :=
        mul_pos hφ2_pos (sub_pos.mpr hdiff)
      linarith
    have hc_mul : (2 - goldenRatioVal) * goldenRatioVal ^ 2 <
        (2 - goldenRatioVal) * bkCarryReal goldenRatioVal 268435481 := by
      rw [two_sub_goldenRatioVal_mul_sq]
      exact hprod
    exact (mul_lt_mul_iff_right₀ h2sub).mp hc_mul
  exact ⟨268435481, by decide, by decide, hvs.1, hc_gt, hdiff⟩

/-- Exact formula for `binPolyReal q (syracuseStep (2^B + 1)) - binPolyReal q (2^B + 1)`
    when `B ≥ 3`. -/
lemma binPolyReal_two_pow_add_one_diff (B : ℕ) (hB : 3 ≤ B) (q : ℝ) :
    binPolyReal q (syracuseStep (2 ^ B + 1)) - binPolyReal q (2 ^ B + 1) =
      q ^ (B - 2) * (1 + q - q ^ 2) := by
  have h1 : 1 < 2 ^ B := by
    have h23 : 2 ^ 3 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    omega
  have h2m : 1 < 2 ^ (B - 2) := by
    have h21 : 2 ^ 1 ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hodd_y : (1 + 2 ^ (B - 2) * 3) % 2 = 1 := by
    have hsp : B - 2 = (B - 3) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    omega
  have h4 : 2 ^ B = 4 * 2 ^ (B - 2) := by
    have hsp : B = (B - 2) + 2 := by omega
    conv_lhs => rw [hsp, Nat.pow_add]
    have h22 : 2 ^ 2 = 4 := by decide
    rw [h22, Nat.mul_comm]
  have heq : 3 * (2 ^ B + 1) + 1 = 2 ^ 2 * (1 + 2 ^ (B - 2) * 3) := by omega
  have hvs := syracuse_val_step_of_eq (2 ^ B + 1) 2 (1 + 2 ^ (B - 2) * 3) hodd_y heq
  have hb_in : binPoly (2 ^ B + 1) = 1 + Polynomial.X ^ B := by
    rw [show 2 ^ B + 1 = 1 + 2 ^ B * 1 by omega,
      binPoly_add_mul_two_pow B 1 1 h1, binPoly_one]
    ring
  have hb3 : binPoly 3 = 1 + Polynomial.X := by
    rw [binPoly_step (by decide), binPoly_step (by decide), binPoly_zero]
    simp
  have hb_out : binPoly (syracuseStep (2 ^ B + 1)) =
      1 + Polynomial.X ^ (B - 2) * (1 + Polynomial.X) := by
    rw [hvs.2, binPoly_add_mul_two_pow (B - 2) 1 3 h2m, binPoly_one, hb3]
  unfold binPolyReal
  rw [hb_out, hb_in]
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_one, eval₂_X]
  have hqB : q ^ B = q ^ (B - 2) * q ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hqB]
  ring

/-- **Exact Golden-Ratio Critical Tie:**
    `binPolyReal φ (syracuseStep (2^B + 1)) = binPolyReal φ (2^B + 1)` for every `B ≥ 3`. -/
theorem goldenRatio_syracuse_tie_two_pow_add_one (B : ℕ) (hB : 3 ≤ B) :
    binPolyReal goldenRatioVal (syracuseStep (2 ^ B + 1)) =
      binPolyReal goldenRatioVal (2 ^ B + 1) := by
  have hd := binPolyReal_two_pow_add_one_diff B hB goldenRatioVal
  have hsq : 1 + goldenRatioVal - goldenRatioVal ^ 2 = 0 := by
    linarith [goldenRatioVal_sq]
  rw [hsq, mul_zero] at hd
  linarith

/-- Exact difference on Mersenne seeds `2^B - 1` (`B ≥ 2`):
    `binPolyReal q (syracuseStep (2^B - 1)) - binPolyReal q (2^B - 1) = q^(B - 1) * (q - 1)`. -/
lemma binPolyReal_two_pow_sub_one_diff (B : ℕ) (hB : 2 ≤ B) (q : ℝ) :
    binPolyReal q (syracuseStep (2 ^ B - 1)) - binPolyReal q (2 ^ B - 1) =
      q ^ (B - 1) * (q - 1) := by
  have hpow : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have hsp : B = (B - 1) + 1 := by omega
    conv_lhs => rw [hsp, Nat.pow_succ']
  have hge2 : 2 ≤ 2 ^ (B - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hevenB : 2 ^ B % 2 = 0 := by omega
  have hevenBm1 : 2 ^ (B - 1) % 2 = 0 := by
    have hsp : B - 1 = (B - 2) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    omega
  have hodd_y : (2 ^ (B - 1) - 1 + 2 ^ B * 1) % 2 = 1 := by omega
  have heq : 3 * (2 ^ B - 1) + 1 = 2 ^ 1 * (2 ^ (B - 1) - 1 + 2 ^ B * 1) := by omega
  have hvs := syracuse_val_step_of_eq (2 ^ B - 1) 1 (2 ^ (B - 1) - 1 + 2 ^ B * 1) hodd_y heq
  have h_in_eq : 2 ^ B - 1 = (2 ^ (B - 1) - 1) + 2 ^ (B - 1) * 1 := by omega
  have hb_in : binPoly (2 ^ B - 1) = binPoly (2 ^ (B - 1) - 1) + Polynomial.X ^ (B - 1) := by
    rw [h_in_eq, binPoly_add_mul_two_pow (B - 1) (2 ^ (B - 1) - 1) 1 (by omega), binPoly_one]
    ring
  have hlt_B : 2 ^ (B - 1) - 1 < 2 ^ B := by omega
  have hb_out : binPoly (syracuseStep (2 ^ B - 1)) =
      binPoly (2 ^ (B - 1) - 1) + Polynomial.X ^ B := by
    rw [hvs.2, binPoly_add_mul_two_pow B (2 ^ (B - 1) - 1) 1 hlt_B, binPoly_one]
    ring
  unfold binPolyReal
  rw [hb_out, hb_in]
  simp only [eval₂_add, eval₂_pow, eval₂_X]
  have hqB : q ^ B = q ^ (B - 1) * q := by
    have hsp : B = (B - 1) + 1 := by omega
    conv_lhs => rw [hsp, pow_succ]
  rw [hqB]
  ring

/-! ### 2. Barrier `B-17`: No Finite Positive Spectral `binPoly` Lyapunov Above Any Threshold -/

/-- Finite weighted spectral `binPoly` potential `∑ w_i * P_n(q_i)`. -/
def spectralBinPot (L : List (ℝ × ℝ)) (n : ℕ) : ℝ :=
  (L.map (fun p => p.1 * binPolyReal p.2 n)).sum

private lemma list_sum_pos_of_all_pos (xs : List ℝ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 0 < x) :
    0 < xs.sum := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    rw [List.sum_cons]
    have ha : 0 < a := hpos a (by simp)
    cases rest with
    | nil => simpa using ha
    | cons b bs =>
      have hrest := ih (by simp) (fun y hy => hpos y (by simp [hy]))
      linarith

private lemma spectralBinPot_sub_eq (L : List (ℝ × ℝ)) (a b : ℕ) (f : ℝ → ℝ)
    (hf : ∀ q : ℝ, binPolyReal q a - binPolyReal q b = f q) :
    spectralBinPot L a - spectralBinPot L b = (L.map (fun p => p.1 * f p.2)).sum := by
  unfold spectralBinPot
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf p.2
    calc
      (p.1 * binPolyReal p.2 a + (ps.map (fun p => p.1 * binPolyReal p.2 a)).sum) -
          (p.1 * binPolyReal p.2 b + (ps.map (fun p => p.1 * binPolyReal p.2 b)).sum)
        = p.1 * (binPolyReal p.2 a - binPolyReal p.2 b) +
            ((ps.map (fun p => p.1 * binPolyReal p.2 a)).sum -
              (ps.map (fun p => p.1 * binPolyReal p.2 b)).sum) := by ring
      _ = p.1 * f p.2 + (ps.map (fun p => p.1 * f p.2)).sum := by rw [h1, ih]

/-- **Barrier `B-17` (No Positive Linear Spectral `binPoly` Lyapunov Above Any Threshold):**
    for **every** threshold `M : ℕ` and **every** non-empty positive spectrum `L : List (ℝ × ℝ)`
    (`w > 0`, `q > 0` for all `(w, q) ∈ L`), there exists an odd integer `n > M` where
    `spectralBinPot L n < spectralBinPot L (syracuseStep n)` (`2^B + 1` kills `(0, 1]`;
    Mersenne `2^B - 1` kills spectra reaching `(1, ∞)`). -/
theorem no_positive_spectral_binPoly_lyapunov_above_threshold (M : ℕ) (L : List (ℝ × ℝ))
    (hne : L ≠ []) (hpos : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) :
    ∃ n : ℕ, M < n ∧ n % 2 = 1 ∧ spectralBinPot L n < spectralBinPot L (syracuseStep n) := by
  by_cases hall_le1 : ∀ p ∈ L, p.2 ≤ 1
  · let B := M + 3
    let n := 2 ^ B + 1
    have hB3 : 3 ≤ B := by omega
    have h2B : B < 2 ^ B := Nat.lt_pow_self (by decide)
    have hMB : M + 3 ≤ B := le_rfl
    have hn_gt : M < n := by
      dsimp [n]
      omega
    have hn_odd : n % 2 = 1 := by
      dsimp [n, B]
      rw [Nat.pow_add, show 2 ^ 3 = 8 by decide]
      omega
    have hdiff_eq := spectralBinPot_sub_eq L (syracuseStep n) n
      (fun q => q ^ (B - 2) * (1 + q - q ^ 2)) (binPolyReal_two_pow_add_one_diff B hB3)
    have hsum_pos :
        0 < (L.map (fun p => p.1 * (p.2 ^ (B - 2) * (1 + p.2 - p.2 ^ 2)))).sum := by
      apply list_sum_pos_of_all_pos
      · simpa using hne
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨p, hpL, rfl⟩ := hx
        have hp_pos := hpos p hpL
        have hp_le1 := hall_le1 p hpL
        have hqpow : 0 < p.2 ^ (B - 2) := pow_pos hp_pos.2 _
        have hquad : 1 ≤ 1 + p.2 - p.2 ^ 2 := by nlinarith
        have hprod1 : 0 < p.2 ^ (B - 2) * (1 + p.2 - p.2 ^ 2) := mul_pos hqpow (by linarith)
        exact mul_pos hp_pos.1 hprod1
    refine ⟨n, hn_gt, hn_odd, ?_⟩
    linarith
  · push Not at hall_le1
    obtain ⟨p₀, hp₀L, hp₀_gt1⟩ := hall_le1
    obtain ⟨L₁, L₂, hLsplit⟩ := List.append_of_mem hp₀L
    have hp₀_pos : 0 < p₀.1 := (hpos p₀ hp₀L).1
    let W : ℝ := (L.map Prod.fst).sum
    have hW_pos : 0 < W := by
      apply list_sum_pos_of_all_pos
      · simpa using hne
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨p, hpL, rfl⟩ := hx
        exact (hpos p hpL).1
    have hp02_sub : 0 < p₀.2 - 1 := sub_pos.mpr hp₀_gt1
    have hden_pos : 0 < p₀.1 * (p₀.2 - 1) ^ 2 := mul_pos hp₀_pos (sq_pos_of_pos hp02_sub)
    obtain ⟨K, hK⟩ := exists_nat_gt (W / (p₀.1 * (p₀.2 - 1) ^ 2))
    let B := max (M + 2) (K + 1)
    let n := 2 ^ B - 1
    have hB_M : M + 2 ≤ B := le_max_left _ _
    have hB2 : 2 ≤ B := by omega
    have hBK : K ≤ B - 1 := by
      have : K + 1 ≤ B := le_max_right _ _
      omega
    have h2B : B < 2 ^ B := Nat.lt_pow_self (by decide)
    have hn_gt : M < n := by
      dsimp [n]
      omega
    have hn_odd : n % 2 = 1 := by
      dsimp [n]
      have hev : 2 ^ B % 2 = 0 := by
        have hsp : B = (B - 1) + 1 := by omega
        rw [hsp, Nat.pow_succ']
        omega
      omega
    have hterm_lb : ∀ p ∈ L, -p.1 ≤ p.1 * (p.2 ^ (B - 1) * (p.2 - 1)) := by
      intro p hpL
      have hp := hpos p hpL
      by_cases hge : 1 ≤ p.2
      · have hprod : 0 ≤ p.1 * (p.2 ^ (B - 1) * (p.2 - 1)) :=
          mul_nonneg hp.1.le (mul_nonneg (pow_nonneg hp.2.le _) (by linarith))
        linarith
      · have hlt1 : p.2 < 1 := by linarith
        have hpow_le1 : p.2 ^ (B - 1) ≤ 1 := pow_le_one₀ hp.2.le hlt1.le
        have hpow_ge0 : 0 ≤ p.2 ^ (B - 1) := pow_nonneg hp.2.le _
        have h1mp : 0 ≤ 1 - p.2 := by linarith
        have h1mp_le1 : 1 - p.2 ≤ 1 := by linarith
        have hbound : p.2 ^ (B - 1) * (1 - p.2) ≤ 1 := by nlinarith
        nlinarith
    have hp₀_bern : p₀.1 * (p₀.2 - 1) * (1 + (K : ℝ) * (p₀.2 - 1)) ≤
        p₀.1 * (p₀.2 ^ (B - 1) * (p₀.2 - 1)) := by
      have h1add : 1 + (K : ℝ) * (p₀.2 - 1) ≤ p₀.2 ^ K := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ p₀.2 - 1 by linarith) K
        simpa [add_sub_cancel] using h
      have hpow_mono : p₀.2 ^ K ≤ p₀.2 ^ (B - 1) :=
        pow_le_pow_right₀ hp₀_gt1.le hBK
      have h0 : 0 ≤ p₀.1 * (p₀.2 - 1) := (mul_pos hp₀_pos hp02_sub).le
      nlinarith
    have hp₀_beat : W < p₀.1 * (p₀.2 - 1) * (1 + (K : ℝ) * (p₀.2 - 1)) := by
      have h1 : W < (K : ℝ) * (p₀.1 * (p₀.2 - 1) ^ 2) := (div_lt_iff₀ hden_pos).mp hK
      have h2 : p₀.1 * (p₀.2 - 1) * (1 + (K : ℝ) * (p₀.2 - 1)) =
          p₀.1 * (p₀.2 - 1) + (K : ℝ) * (p₀.1 * (p₀.2 - 1) ^ 2) := by ring
      have h3 : 0 < p₀.1 * (p₀.2 - 1) := mul_pos hp₀_pos hp02_sub
      linarith
    have hp₀_gt_W : W < p₀.1 * (p₀.2 ^ (B - 1) * (p₀.2 - 1)) := by linarith
    have hdiff_split := fun M : List (ℝ × ℝ) =>
      spectralBinPot_sub_eq M (syracuseStep n) n (fun q => q ^ (B - 1) * (q - 1))
        (binPolyReal_two_pow_sub_one_diff B hB2)
    have hsum_neg_bound : ∀ M : List (ℝ × ℝ), (∀ p ∈ M, p ∈ L) →
        -(M.map Prod.fst).sum ≤ (M.map (fun p => p.1 * (p.2 ^ (B - 1) * (p.2 - 1)))).sum := by
      intro M hsub
      induction M with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hterm_lb p (hsub p (by simp))
        have h2 := ih (fun q hq => hsub q (by simp [hq]))
        linarith
    have hW12 : (L₁.map Prod.fst).sum + (L₂.map Prod.fst).sum ≤ W := by
      dsimp [W]
      rw [hLsplit]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith
    have hsub1 : ∀ p ∈ L₁, p ∈ L := fun p hp => by rw [hLsplit]; simp [hp]
    have hsub2 : ∀ p ∈ L₂, p ∈ L := fun p hp => by rw [hLsplit]; simp [hp]
    have htotal :
        0 < spectralBinPot L (syracuseStep n) - spectralBinPot L n := by
      rw [hdiff_split L, hLsplit]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hb1 := hsum_neg_bound L₁ hsub1
      have hb2 := hsum_neg_bound L₂ hsub2
      linarith
    exact ⟨n, hn_gt, hn_odd, by linarith⟩

/-- Explicit Non-Vacuity Witness for `B-17`: threshold `M = 134,217,728` and spectrum `[1, φ]`
    with `[1, 1]` fails cleanly by `no_positive_spectral_binPoly_lyapunov_above_threshold`. -/
example : ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
    spectralBinPot [(1, 1), (1, goldenRatioVal)] n <
      spectralBinPot [(1, 1), (1, goldenRatioVal)] (syracuseStep n) :=
  no_positive_spectral_binPoly_lyapunov_above_threshold 134217728 [(1, 1), (1, goldenRatioVal)]
    (by decide) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · constructor <;> norm_num
      · exact ⟨by norm_num, by linarith [one_lt_goldenRatioVal]⟩)

end

end PerfectoidBridge
