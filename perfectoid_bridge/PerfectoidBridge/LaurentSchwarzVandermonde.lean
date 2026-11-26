import PerfectoidBridge.LaurentAnalyticBound
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Finset.Sort

/-!
# Stage 6B: Analytic Cauchy/Schwarz Remainder, Binomial-Vandermonde & Pólya–Rolle Zero-Multiplicity Bounds

Advances Stage 6A (`PerfectoidBridge.LaurentAnalyticBound`) in four parts:

1. **Iterated Complex `dslope` & Higher-Multiplicity Complex Schwarz Lemma:**
   Defines `iterDSlope` on `ℂ → ℂ`, proves `differentiable_iterDSlope` and the exact Taylor
   remainder expansion `iterDSlope_taylor_decomp`, and establishes `complex_schwarz_pow_div` and
   `complex_schwarz_at_one` via `Complex.norm_le_of_forall_mem_frontier_norm_le`.

2. **Analytic Cauchy/Schwarz Bound on `|(laurentConfluentIdealMatrix A S L rows cols).det|`:**
   Lifts `laurentConfluentIdealMatrix A S L rows cols` to the entire complex family
   `laurentComplexConfluentMatrix A S L rows cols z`, proves that its determinant vanishes at `z = 0`
   to order at least `L * (L - 1) / 2` (`laurentComplexConfluentDet_factors_pow`), and deduces the
   unconditional Schwarz determinant bounds `laurentConfluentIdealMatrix_det_schwarz_bound` and
   `laurentConfluentIdealMatrix_det_explicit_schwarz_bound`.

3. **Generalized Binomial-Vandermonde & Pólya–Rolle Exponential-Polynomial Zero Counting:**
   - Proves the exact lower-triangular polynomial reduction `binomial_vandermonde_det_eq` and
     unconditional integer determinant non-vanishing for single-frequency rows (`rows i = (i.val, t₀)`)
     on `laurentConfluentMatrix` and `laurentMatrix` over coprime grids.
   - Proves Pólya–Rolle's real exponential-polynomial zero-multiplicity theorem
     `real_exp_poly_eq_zero_of_strictMono_zeros` and deduces unconditional non-vanishing
     `laurentConfluentIdealMatrix_rect_det_ne_zero` for rectangular `(R₀ + 1) × (T₀ + 1)` bases.

4. **Master Schwarz + 2D Zero-Estimate Certificate Synthesis:**
   Defines `LaurentSchwarzSchedule` combining Stage 6A's `laurentConfluentMatrix_det_triangle_split`
   with Stage 6B's `laurentConfluentIdealMatrix_det_schwarz_bound`, discharging
   `LaurentDeterminantCertificate`, `EffectiveLaurent23`, `1 ≤ m ≤ 18` Collatz cycle exclusion,
   and all-`m` finiteness bounds.
-/

namespace PerfectoidBridge

open scoped BigOperators
open CollatzLean

noncomputable section

/-! ### 1. Iterated `dslope` & Higher-Multiplicity Complex Schwarz Lemma -/

/-- Iterated complex difference quotient at `0`: `iterDSlope 0 f = f` and
    `iterDSlope (k + 1) f = dslope (iterDSlope k f) 0`. -/
def iterDSlope : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | k + 1, f => dslope (iterDSlope k f) 0

@[simp]
theorem iterDSlope_zero (f : ℂ → ℂ) : iterDSlope 0 f = f := rfl

@[simp]
theorem iterDSlope_succ (k : ℕ) (f : ℂ → ℂ) :
    iterDSlope (k + 1) f = dslope (iterDSlope k f) 0 := rfl

/-- Iterating `dslope · 0` preserves entire holomorphicity on `ℂ`. -/
theorem differentiable_iterDSlope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    Differentiable ℂ (iterDSlope k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have hon : DifferentiableOn ℂ (dslope (iterDSlope k f) 0) Set.univ :=
      (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds trivial)).mpr ih.differentiableOn
    exact differentiableOn_univ.mp hon

/-- Exact Taylor-with-remainder decomposition of order `M` around `z = 0` via `iterDSlope`. -/
theorem iterDSlope_taylor_decomp (f : ℂ → ℂ) (M : ℕ) (z : ℂ) :
    f z = (∑ k ∈ Finset.range M, iterDSlope k f 0 * z ^ k) + z ^ M * iterDSlope M f z := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hds := sub_smul_dslope (iterDSlope M f) 0 z
    simp only [sub_zero, smul_eq_mul] at hds
    have hstep : iterDSlope M f z = iterDSlope M f 0 + z * iterDSlope (M + 1) f z := by
      rw [iterDSlope_succ, hds]
      ring
    rw [ih, hstep, Finset.sum_range_succ, pow_succ]
    ring

/-- Higher-multiplicity Complex Schwarz Lemma: if `F z = z ^ M * Ψ z` with `Ψ` entire and
    `‖F w‖ ≤ B_R` on `‖w‖ = R` (`0 < R`), then `‖F z‖ ≤ (‖z‖ / R) ^ M * B_R` for all `‖z‖ ≤ R`. -/
theorem complex_schwarz_pow_div {F Ψ : ℂ → ℂ} {M : ℕ} {R B_R : ℝ}
    (hΨ : Differentiable ℂ Ψ) (hfac : ∀ z, F z = z ^ M * Ψ z)
    (hR : 0 < R) (hbound : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ B_R)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖F z‖ ≤ (‖z‖ / R) ^ M * B_R := by
  have hfrontier : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖Ψ w‖ ≤ B_R / R ^ M := by
    intro w hw
    rw [frontier_ball (0 : ℂ) (ne_of_gt hR)] at hw
    have hw_norm : ‖w‖ = R := by simpa [dist_zero_right] using hw
    have hw_F : ‖F w‖ ≤ B_R := hbound w hw_norm
    have hnorm_fac : ‖F w‖ = R ^ M * ‖Ψ w‖ := by
      rw [hfac w, norm_mul, norm_pow, hw_norm]
    rw [hnorm_fac] at hw_F
    exact (le_div_iff₀' (pow_pos hR M)).mpr hw_F
  have hz_mem : z ∈ closure (Metric.ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) (ne_of_gt hR)]
    simpa [dist_zero_right] using hz
  have hPsi_le : ‖Ψ z‖ ≤ B_R / R ^ M :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hΨ.diffContOnCl
      hfrontier hz_mem
  have hzn_nn : 0 ≤ ‖z‖ ^ M := pow_nonneg (norm_nonneg z) M
  calc
    ‖F z‖ = ‖z‖ ^ M * ‖Ψ z‖ := by rw [hfac z, norm_mul, norm_pow]
    _ ≤ ‖z‖ ^ M * (B_R / R ^ M) := mul_le_mul_of_nonneg_left hPsi_le hzn_nn
    _ = (‖z‖ / R) ^ M * B_R := by
      rw [div_pow]
      ring

/-- Schwarz evaluation at `z = 1` for `1 ≤ R`: `‖F 1‖ ≤ B_R / R ^ M`. -/
theorem complex_schwarz_at_one {F Ψ : ℂ → ℂ} {M : ℕ} {R B_R : ℝ}
    (hΨ : Differentiable ℂ Ψ) (hfac : ∀ z, F z = z ^ M * Ψ z)
    (hR : 1 ≤ R) (hbound : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ B_R) :
    ‖F 1‖ ≤ B_R / R ^ M := by
  have h := complex_schwarz_pow_div hΨ hfac (by linarith) hbound (z := (1 : ℂ)) (by simpa using hR)
  have h1 : (‖(1 : ℂ)‖ / R) ^ M * B_R = B_R / R ^ M := by
    rw [norm_one, one_div, inv_pow, ← div_eq_inv_mul]
  rwa [h1] at h

/-! ### 2. Analytic Cauchy/Schwarz Bound on `|(laurentConfluentIdealMatrix A S L rows cols).det|` -/

/-- Entire complex generalized binomial polynomial `w ↦ (∏_{k < r} (w - k)) / r!`. -/
def complexBinom (r : ℕ) (w : ℂ) : ℂ :=
  ((r.factorial : ℂ))⁻¹ * ∏ k ∈ Finset.range r, (w - (k : ℂ))

theorem differentiable_complexBinom (r : ℕ) : Differentiable ℂ (complexBinom r) := by
  unfold complexBinom
  have hprod : Differentiable ℂ (fun w : ℂ => ∏ k ∈ Finset.range r, (w - (k : ℂ))) := by
    induction r with
    | zero => simp [differentiable_const]
    | succ r ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (differentiable_id.sub (differentiable_const _))
  exact (differentiable_const _).mul hprod

/-- On natural numbers `Y : ℕ`, `complexBinom r (Y : ℂ)` agrees with `(Nat.choose Y r : ℂ)`. -/
theorem complexBinom_natCast (Y r : ℕ) : complexBinom r (Y : ℂ) = (Nat.choose Y r : ℂ) := by
  unfold complexBinom
  rcases le_or_gt r Y with hle | hlt
  · have hprod :
        ∏ k ∈ Finset.range r, ((Y : ℂ) - (k : ℂ)) = (Nat.descFactorial Y r : ℂ) := by
      have hcast :
          ∏ k ∈ Finset.range r, ((Y : ℂ) - (k : ℂ)) =
            ∏ k ∈ Finset.range r, ((Y - k : ℕ) : ℂ) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hk_lt : k < r := Finset.mem_range.mp hk
        exact (Nat.cast_sub (le_trans hk_lt.le hle)).symm
      rw [hcast, ← Nat.cast_prod, Nat.descFactorial_eq_prod_range]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose Y r]
    have hfac0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hfac0, one_mul]
  · have hzero : ∏ k ∈ Finset.range r, ((Y : ℂ) - (k : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self (Y : ℂ))
    rw [hzero, mul_zero, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Entire complex confluent basis function `w ↦ complexBinom r w * exp (t * log 3 / S * w)`. -/
def laurentComplexBasis (S r t : ℕ) (w : ℂ) : ℂ :=
  complexBinom r w * Complex.exp ((((t : ℝ) * Real.log 3 / (S : ℝ)) : ℂ) * w)

theorem differentiable_laurentComplexBasis (S r t : ℕ) :
    Differentiable ℂ (laurentComplexBasis S r t) := by
  unfold laurentComplexBasis
  exact (differentiable_complexBinom r).mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

/-- Entire `ℂ`-valued interpolation matrix whose `z = 1` specialization is `laurentConfluentIdealMatrix`. -/
def laurentComplexConfluentMatrix (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) (z : ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j =>
    laurentComplexBasis S (rows i).1 (rows i).2 ((laurentExpNode A S (cols j) : ℂ) * z)

theorem laurentComplexConfluentMatrix_at_one (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) :
    laurentComplexConfluentMatrix A S L rows cols 1 =
      Complex.ofRealHom.mapMatrix (laurentConfluentIdealMatrix A S L rows cols) := by
  ext i j
  unfold laurentComplexConfluentMatrix laurentComplexBasis
    laurentConfluentIdealMatrix laurentIdealEntry
  dsimp only [Matrix.of_apply, RingHom.mapMatrix_apply]
  rw [mul_one, complexBinom_natCast]
  have hcast :
      (((rows i).2 * laurentExpNode A S (cols j) : ℕ) : ℝ) * Real.log 3 / (S : ℝ) =
        ((rows i).2 : ℝ) * Real.log 3 / (S : ℝ) * (laurentExpNode A S (cols j) : ℝ) := by
    push_cast
    ring
  change (Nat.choose (laurentExpNode A S (cols j)) (rows i).1 : ℂ) *
      Complex.exp ((((rows i).2 : ℝ) * Real.log 3 / (S : ℝ) : ℂ) *
        (laurentExpNode A S (cols j) : ℂ)) =
    Complex.ofRealHom
      ((Nat.choose (laurentExpNode A S (cols j)) (rows i).1 : ℝ) *
        Real.exp ((((rows i).2 * laurentExpNode A S (cols j) : ℕ) : ℝ) * Real.log 3 / (S : ℝ)))
  have hofReal : Complex.ofRealHom = (Complex.ofReal : ℝ → ℂ) := rfl
  rw [hofReal, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_natCast, hcast]
  push_cast
  rfl

theorem laurentComplexConfluentMatrix_det_at_one (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) :
    ‖(laurentComplexConfluentMatrix A S L rows cols 1).det‖ =
      |(laurentConfluentIdealMatrix A S L rows cols).det| := by
  rw [laurentComplexConfluentMatrix_at_one, ← RingHom.map_det]
  have hofReal :
      Complex.ofRealHom (laurentConfluentIdealMatrix A S L rows cols).det =
        ((laurentConfluentIdealMatrix A S L rows cols).det : ℂ) := rfl
  rw [hofReal, Complex.norm_real, Real.norm_eq_abs]

private theorem choose_two_succ_nat (n : ℕ) : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide)]
    omega

private theorem card_choose_two_le_sum_aux (n : ℕ) :
    ∀ s : Finset ℕ, s.card = n → n * (n - 1) / 2 ≤ ∑ x ∈ s, x := by
  induction n with
  | zero =>
    intro s _
    simp
  | succ n ih =>
    intro s hcard
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hs
    let s' := s.erase m
    have hm_mem : m ∈ s := s.max'_mem hs
    have hs'_card : s'.card = n := by
      have h := Finset.card_erase_of_mem hm_mem
      dsimp [s']
      omega
    have hs'_sub : s' ⊆ Finset.range m := by
      intro x hx
      rw [Finset.mem_range]
      have hx_mem : x ∈ s := Finset.mem_of_mem_erase hx
      have hx_ne : x ≠ m := Finset.ne_of_mem_erase hx
      exact lt_of_le_of_ne (s.le_max' x hx_mem) hx_ne
    have hn_le_m : n ≤ m := by
      calc
        n = s'.card := hs'_card.symm
        _ ≤ (Finset.range m).card := Finset.card_le_card hs'_sub
        _ = m := Finset.card_range m
    have hsum_split : ∑ x ∈ s, x = m + ∑ x ∈ s', x := by
      simpa [s', m] using (Finset.add_sum_erase s id hm_mem).symm
    have hih := ih s' hs'_card
    rw [Nat.add_sub_cancel, choose_two_succ_nat n, hsum_split]
    omega

/-- Any `Finset ℕ` of cardinality `k` has sum at least `k * (k - 1) / 2`. -/
theorem finset_card_choose_two_le_sum (s : Finset ℕ) :
    s.card * (s.card - 1) / 2 ≤ ∑ x ∈ s, x :=
  card_choose_two_le_sum_aux s.card s rfl

private theorem differentiableAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hsub : (fun w => ∏ i ∈ insert a s, f i w) = fun w => f a w * ∏ i ∈ s, f i w := by
      ext w
      rw [Finset.prod_insert ha]
    rw [hsub]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem differentiable_det_matrix_fun {L : ℕ} (A' : Matrix (Fin L) (Fin L) (ℂ → ℂ))
    (hA' : ∀ i j, Differentiable ℂ (fun z => A' i j z)) :
    Differentiable ℂ (fun z => (Matrix.of fun i j => A' i j z).det) := by
  have hdet :
      (fun z => (Matrix.of fun i j => A' i j z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin L),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin L, A' (σ i) i z := by
    ext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply]
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  intro z
  refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul ?_
  exact differentiableAt_finset_prod Finset.univ (fun i w => A' (σ i) i w) z
    fun i _ => (hA' (σ i) i).differentiableAt

/-- Exact order-`L(L-1)/2` zero factorization of `z ↦ (laurentComplexConfluentMatrix A S L rows cols z).det`
    at `z = 0`, valid for arbitrary `A, S, L, rows, cols`. -/
theorem laurentComplexConfluentDet_factors_pow (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) :
    ∃ Ψ : ℂ → ℂ, Differentiable ℂ Ψ ∧
      ∀ z : ℂ, (laurentComplexConfluentMatrix A S L rows cols z).det =
        z ^ (L * (L - 1) / 2) * Ψ z := by
  let M : ℕ := L * (L - 1) / 2
  let ϕ : Fin L → ℂ → ℂ := fun i => laurentComplexBasis S (rows i).1 (rows i).2
  let Y : Fin L → ℂ := fun j => (laurentExpNode A S (cols j) : ℂ)
  have hϕ : ∀ i, Differentiable ℂ (ϕ i) := fun i =>
    differentiable_laurentComplexBasis S (rows i).1 (rows i).2
  let H : Fin L → Fin L → Fin (M + 1) → ℂ → ℂ := fun i j a z =>
    if a.val < M then iterDSlope a.val (ϕ i) 0 * (Y j * z) ^ a.val
    else (Y j * z) ^ M * iterDSlope M (ϕ i) (Y j * z)
  have hsum_H : ∀ i j z, (∑ a : Fin (M + 1), H i j a z) = ϕ i (Y j * z) := by
    intro i j z
    rw [Fin.sum_univ_castSucc]
    have hfront :
        ∑ a : Fin M, H i j a.castSucc z =
          ∑ k ∈ Finset.range M, iterDSlope k (ϕ i) 0 * (Y j * z) ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [H, a.isLt]
    have hlast : H i j (Fin.last M) z = (Y j * z) ^ M * iterDSlope M (ϕ i) (Y j * z) := by
      simp [H]
    rw [hfront, hlast]
    exact (iterDSlope_taylor_decomp (ϕ i) M (Y j * z)).symm
  have hdet_split :
      ∀ z : ℂ,
        (laurentComplexConfluentMatrix A S L rows cols z).det =
          ∑ m : Fin L → Fin (M + 1), (Matrix.of fun i j => H i j (m i) z).det := by
    intro z
    rw [Matrix.det_apply]
    have hperm_eq :
        ∀ σ : Equiv.Perm (Fin L),
          Equiv.Perm.sign σ • ∏ i : Fin L,
              laurentComplexConfluentMatrix A S L rows cols z (σ i) i =
            ∑ m : Fin L → Fin (M + 1),
              Equiv.Perm.sign σ • ∏ i : Fin L, H (σ i) i (m (σ i)) z := by
      intro σ
      have hprod_sum :
          (∏ i : Fin L, laurentComplexConfluentMatrix A S L rows cols z (σ i) i) =
            ∑ f : Fin L → Fin (M + 1), ∏ i : Fin L, H (σ i) i (f i) z := by
        calc
          (∏ i : Fin L, laurentComplexConfluentMatrix A S L rows cols z (σ i) i)
              = ∏ i : Fin L, ∑ a : Fin (M + 1), H (σ i) i a z := by
                refine Finset.prod_congr rfl fun i _ => ?_
                exact (hsum_H (σ i) i z).symm
          _ = ∑ f : Fin L → Fin (M + 1), ∏ i : Fin L, H (σ i) i (f i) z := Fintype.prod_sum _
      let e : (Fin L → Fin (M + 1)) ≃ (Fin L → Fin (M + 1)) :=
        { toFun := fun m i => m (σ i)
          invFun := fun f i => f (σ.symm i)
          left_inv := fun m => funext fun i => by simp
          right_inv := fun f => funext fun i => by simp }
      have hreindex :
          (∑ f : Fin L → Fin (M + 1), ∏ i : Fin L, H (σ i) i (f i) z) =
            ∑ m : Fin L → Fin (M + 1), ∏ i : Fin L, H (σ i) i (m (σ i)) z :=
        (Equiv.sum_comp e fun f => ∏ i : Fin L, H (σ i) i (f i) z).symm
      rw [hprod_sum, hreindex, Finset.smul_sum]
    simp_rw [hperm_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.det_apply]
    rfl
  have hm_fac :
      ∀ m : Fin L → Fin (M + 1),
        ∃ Ψm : ℂ → ℂ, Differentiable ℂ Ψm ∧
          ∀ z : ℂ, (Matrix.of fun i j => H i j (m i) z).det = z ^ M * Ψm z := by
    intro m
    by_cases hrem : ∃ i₀ : Fin L, ¬ (m i₀).val < M
    · obtain ⟨i₀, hi₀⟩ := hrem
      let H' : Fin L → Fin L → ℂ → ℂ := fun i j z =>
        if i = i₀ then (Y j) ^ M * iterDSlope M (ϕ i) (Y j * z) else H i j (m i) z
      have hH'_diff : ∀ i j, Differentiable ℂ (fun z => H' i j z) := by
        intro i j
        by_cases hi : i = i₀
        · have hds := differentiable_iterDSlope (hϕ i) M
          have hsub :
              (fun z => H' i j z) =
                fun z => (Y j) ^ M * iterDSlope M (ϕ i) (Y j * z) := by
            ext z
            simp [H', hi]
          rw [hsub]
          exact (differentiable_const _).mul (hds.comp ((differentiable_const _).mul differentiable_id))
        · by_cases hlt' : (m i).val < M
          · have hsub :
                (fun z => H' i j z) =
                  fun z => iterDSlope (m i).val (ϕ i) 0 * (Y j * z) ^ (m i).val := by
              ext z
              simp [H', H, hi, hlt']
            rw [hsub]
            exact (differentiable_const _).mul
              (((differentiable_const _).mul differentiable_id).pow _)
          · have hds := differentiable_iterDSlope (hϕ i) M
            have hsub :
                (fun z => H' i j z) =
                  fun z => (Y j * z) ^ M * iterDSlope M (ϕ i) (Y j * z) := by
              ext z
              simp [H', H, hi, hlt']
            rw [hsub]
            exact (((differentiable_const _).mul differentiable_id).pow M).mul
              (hds.comp ((differentiable_const _).mul differentiable_id))
      refine ⟨fun z => (Matrix.of fun i j => H' i j z).det,
        differentiable_det_matrix_fun H' hH'_diff, ?_⟩
      intro z
      let v : Fin L → ℂ := fun i => if i = i₀ then z ^ M else 1
      let A' : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun i j => H' i j z
      have hcol :
          (Matrix.of fun i j => H i j (m i) z) =
            Matrix.of fun i j => v i * A' i j := by
        ext i j
        dsimp only [Matrix.of_apply, v, A', H']
        split_ifs with hi
        · subst hi
          simp only [H, hi₀, ↓reduceIte, mul_pow]
          ring
        · simp
      have hv_prod : ∏ i : Fin L, v i = z ^ M := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin L)),
            v i = if i = i₀ then z ^ M else 1 := fun _ _ => rfl
        rw [Finset.prod_congr rfl h1, Finset.prod_ite_eq']
        simp
      have hmul := Matrix.det_mul_column v A'
      change (Matrix.of fun i j => H i j (m i) z).det = z ^ M * A'.det
      rw [hcol, hmul, hv_prod]
    · push Not at hrem
      let c : Fin L → ℂ := fun i => iterDSlope (m i).val (ϕ i) 0
      let V : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun i j => (Y j) ^ (m i).val
      have hcol :
          ∀ z : ℂ,
            (Matrix.of fun i j => H i j (m i) z) =
              Matrix.of fun i j => (c i * z ^ (m i).val) * V i j := by
        intro z
        ext i j
        dsimp only [Matrix.of_apply, c, V]
        simp only [H, hrem i, ↓reduceIte, mul_pow]
        ring
      by_cases hinj : Function.Injective m
      · have hs_inj : Function.Injective (fun i : Fin L => (m i).val) :=
          Fin.val_injective.comp hinj
        let s : Finset ℕ := Finset.univ.image (fun i : Fin L => (m i).val)
        have hs_card : s.card = L := by
          rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ, Fintype.card_fin]
        have hs_sum : ∑ x ∈ s, x = ∑ i : Fin L, (m i).val :=
          Finset.sum_image fun a _ b _ hab => hs_inj hab
        have hM_le : M ≤ ∑ i : Fin L, (m i).val := by
          have h := finset_card_choose_two_le_sum s
          rw [hs_card, hs_sum] at h
          exact h
        let degDiff : ℕ := (∑ i : Fin L, (m i).val) - M
        refine ⟨fun z => z ^ degDiff * ((∏ i : Fin L, c i) * V.det), ?_, ?_⟩
        · exact (differentiable_id.pow degDiff).mul (differentiable_const _)
        · intro z
          have hmul := Matrix.det_mul_column (fun i => c i * z ^ (m i).val) V
          rw [hcol z, hmul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          have hpow_eq : z ^ (∑ i : Fin L, (m i).val) = z ^ M * z ^ degDiff := by
            rw [← pow_add, Nat.add_sub_cancel' hM_le]
          rw [hpow_eq]
          ring
      · have hnot_inj : ∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ m i₁ = m i₂ := by
          by_contra h
          push Not at h
          exact hinj fun a b hab => by
            by_contra hne
            exact h a b hne hab
        obtain ⟨i₁, i₂, hi_ne, hm_eq⟩ := hnot_inj
        have hV0 : V.det = 0 := by
          refine Matrix.det_zero_of_row_eq hi_ne ?_
          ext j
          simp [V, hm_eq]
        refine ⟨fun _ => 0, differentiable_const 0, ?_⟩
        intro z
        have hmul := Matrix.det_mul_column (fun i => c i * z ^ (m i).val) V
        rw [hcol z, hmul, hV0, mul_zero]
        simp
  refine ⟨fun z => ∑ m : Fin L → Fin (M + 1), Classical.choose (hm_fac m) z, ?_, ?_⟩
  · intro z
    exact DifferentiableAt.fun_sum fun m _ =>
      ((Classical.choose_spec (hm_fac m)).1).differentiableAt
  · intro z
    rw [hdet_split z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (Classical.choose_spec (hm_fac m)).2 z

private theorem finset_prod_le_pow_real_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B) :
    ∏ i ∈ s, f i ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha_b := hf a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => (hfs i hi).1
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul ha_b.2 (ih hfs) hprod_nn hB

/-- Leibniz-triangle norm bound for complex `L × L` determinants:
    if every entry has `‖M i j‖ ≤ C` (`0 ≤ C`), then `‖M.det‖ ≤ L! * C ^ L`. -/
theorem norm_det_le_factorial_mul_pow {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i j, ‖M i j‖ ≤ C) :
    ‖M.det‖ ≤ (Nat.factorial L : ℝ) * C ^ L := by
  rw [Matrix.det_apply]
  have htri :
      ‖∑ σ : Equiv.Perm (Fin L), Equiv.Perm.sign σ • ∏ i : Fin L, M (σ i) i‖ ≤
        ∑ σ : Equiv.Perm (Fin L), ‖Equiv.Perm.sign σ • ∏ i : Fin L, M (σ i) i‖ :=
    norm_sum_le _ _
  have hterm :
      ∀ σ : Equiv.Perm (Fin L),
        ‖Equiv.Perm.sign σ • ∏ i : Fin L, M (σ i) i‖ ≤ C ^ L := by
    intro σ
    have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin L, M (σ i) i‖ = ∏ i : Fin L, ‖M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
      · simp [norm_prod]
      · simp [norm_prod]
    rw [hsign]
    have hle := finset_prod_le_pow_real_of_nonneg (Finset.univ : Finset (Fin L))
      (fun i => ‖M (σ i) i‖) C hC (fun i _ => ⟨norm_nonneg _, hM (σ i) i⟩)
    simpa [Finset.card_univ, Fintype.card_fin] using hle
  calc
    ‖∑ σ : Equiv.Perm (Fin L), Equiv.Perm.sign σ • ∏ i : Fin L, M (σ i) i‖
        ≤ ∑ σ : Equiv.Perm (Fin L), ‖Equiv.Perm.sign σ • ∏ i : Fin L, M (σ i) i‖ := htri
    _ ≤ ∑ _σ : Equiv.Perm (Fin L), C ^ L := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial L : ℝ) * C ^ L := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Main Analytic Schwarz Determinant Bound (Stage 6B):**
    For all `A, S, L, rows, cols`, `1 ≤ R`, and uniform circle norm bound `M_R` on
    `‖w‖ = R`, `|(laurentConfluentIdealMatrix A S L rows cols).det| ≤ L! * M_R^L / R^(L(L-1)/2)`. -/
theorem laurentConfluentIdealMatrix_det_schwarz_bound (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ)
    (R M_R : ℝ) (hR : 1 ≤ R) (hM_R : 0 ≤ M_R)
    (hcirc : ∀ w : ℂ, ‖w‖ = R → ∀ i j : Fin L,
      ‖laurentComplexConfluentMatrix A S L rows cols w i j‖ ≤ M_R) :
    |(laurentConfluentIdealMatrix A S L rows cols).det| ≤
      (Nat.factorial L : ℝ) * M_R ^ L / R ^ (L * (L - 1) / 2) := by
  obtain ⟨Ψ, hΨ, hfac⟩ := laurentComplexConfluentDet_factors_pow A S L rows cols
  have hbound :
      ∀ w : ℂ, ‖w‖ = R →
        ‖(laurentComplexConfluentMatrix A S L rows cols w).det‖ ≤ (Nat.factorial L : ℝ) * M_R ^ L :=
    fun w hw => norm_det_le_factorial_mul_pow _ hM_R (hcirc w hw)
  have hsch := complex_schwarz_at_one hΨ hfac hR hbound
  rwa [laurentComplexConfluentMatrix_det_at_one] at hsch

/-- Explicit circle-norm entry bound for `laurentComplexConfluentMatrix` on `‖w‖ = R`. -/
theorem laurentComplexConfluentMatrix_entry_circle_bound {A S L R₀ T₀ Y_max : ℕ}
    (rows cols : Fin L → ℕ × ℕ)
    (hr : ∀ i, (rows i).1 ≤ R₀) (ht : ∀ i, (rows i).2 ≤ T₀)
    (hy : ∀ j, laurentExpNode A S (cols j) ≤ Y_max)
    {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ = R) (i j : Fin L) :
    ‖laurentComplexConfluentMatrix A S L rows cols w i j‖ ≤
      (1 + R * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ *
        Real.exp (R * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ)) := by
  unfold laurentComplexConfluentMatrix laurentComplexBasis complexBinom
  dsimp only [Matrix.of_apply]
  set r := (rows i).1
  set t := (rows i).2
  set Y := laurentExpNode A S (cols j)
  have hr_le : r ≤ R₀ := hr i
  have ht_le : t ≤ T₀ := ht i
  have hY_le : Y ≤ Y_max := hy j
  have hbase : (1 : ℝ) ≤ 1 + R * (Y_max : ℝ) + (R₀ : ℝ) := by
    have hRY : 0 ≤ R * (Y_max : ℝ) := mul_nonneg hR (Nat.cast_nonneg _)
    have hR0 : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg _
    linarith
  have hprod_le :
      ‖∏ k ∈ Finset.range r, ((Y : ℂ) * w - (k : ℂ))‖ ≤
        (1 + R * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ := by
    have hfac_le :
        ∀ k ∈ Finset.range r,
          0 ≤ ‖(Y : ℂ) * w - (k : ℂ)‖ ∧
            ‖(Y : ℂ) * w - (k : ℂ)‖ ≤ 1 + R * (Y_max : ℝ) + (R₀ : ℝ) := by
      intro k hk
      refine ⟨norm_nonneg _, ?_⟩
      have hk_lt : k < r := Finset.mem_range.mp hk
      have htri := norm_sub_le ((Y : ℂ) * w) (k : ℂ)
      have hYw : ‖(Y : ℂ) * w‖ ≤ R * (Y_max : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, hw]
        have hYr : (Y : ℝ) ≤ (Y_max : ℝ) := by exact_mod_cast hY_le
        nlinarith
      have hk_le : ‖(k : ℂ)‖ ≤ (R₀ : ℝ) := by
        rw [Complex.norm_natCast]
        exact_mod_cast (le_trans hk_lt.le hr_le)
      linarith
    have h1 := finset_prod_le_pow_real_of_nonneg (Finset.range r)
      (fun k => ‖(Y : ℂ) * w - (k : ℂ)‖) (1 + R * (Y_max : ℝ) + (R₀ : ℝ))
      (by linarith) hfac_le
    rw [Finset.card_range, ← norm_prod] at h1
    exact le_trans h1 (pow_le_pow_right₀ hbase hr_le)
  have hfac_inv : ‖((r.factorial : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    have hge1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos r)
    exact inv_le_one_of_one_le₀ hge1
  have hbinom_le :
      ‖((r.factorial : ℂ))⁻¹ * ∏ k ∈ Finset.range r, ((Y : ℂ) * w - (k : ℂ))‖ ≤
        (1 + R * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ := by
    rw [norm_mul]
    calc
      ‖((r.factorial : ℂ))⁻¹‖ * ‖∏ k ∈ Finset.range r, ((Y : ℂ) * w - (k : ℂ))‖
          ≤ 1 * (1 + R * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ :=
        mul_le_mul hfac_inv hprod_le (norm_nonneg _) zero_le_one
      _ = (1 + R * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ := one_mul _
  have hexp_le :
      ‖Complex.exp ((((t : ℝ) * Real.log 3 / (S : ℝ)) : ℂ) * ((Y : ℂ) * w))‖ ≤
        Real.exp (R * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre :
        ((((t : ℝ) * Real.log 3 / (S : ℝ)) : ℂ) * ((Y : ℂ) * w)).re =
          ((t : ℝ) * Real.log 3 / (S : ℝ)) * ((Y : ℝ) * w.re) := by
      have hsub :
          ((((t : ℝ) * Real.log 3 / (S : ℝ)) : ℂ) * ((Y : ℂ) * w)) =
            ((((t : ℝ) * Real.log 3 / (S : ℝ)) * (Y : ℝ) : ℝ) : ℂ) * w := by
        push_cast
        ring
      rw [hsub, Complex.re_ofReal_mul]
      ring
    have hcoeff_nn : 0 ≤ (t : ℝ) * Real.log 3 / (S : ℝ) := by
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      positivity
    have hre_bound : (Y : ℝ) * w.re ≤ R * (Y_max : ℝ) := by
      have hwre : w.re ≤ R := hw ▸ Complex.re_le_norm w
      have hYr : (Y : ℝ) ≤ (Y_max : ℝ) := by exact_mod_cast hY_le
      calc
        (Y : ℝ) * w.re ≤ (Y : ℝ) * R := mul_le_mul_of_nonneg_left hwre (Nat.cast_nonneg _)
        _ ≤ (Y_max : ℝ) * R := mul_le_mul_of_nonneg_right hYr hR
        _ = R * (Y_max : ℝ) := mul_comm _ _
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    have ht_real : (t : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast ht_le
    calc
      ((((t : ℝ) * Real.log 3 / (S : ℝ)) : ℂ) * ((Y : ℂ) * w)).re
          = ((t : ℝ) * Real.log 3 / (S : ℝ)) * ((Y : ℝ) * w.re) := hre
      _ ≤ ((t : ℝ) * Real.log 3 / (S : ℝ)) * (R * (Y_max : ℝ)) :=
          mul_le_mul_of_nonneg_left hre_bound hcoeff_nn
      _ ≤ ((T₀ : ℝ) * Real.log 3 / (S : ℝ)) * (R * (Y_max : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hR (Nat.cast_nonneg _))
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_real hlog3_nn) hS_nn
      _ = R * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ) := by ring
  rw [norm_mul]
  exact mul_le_mul hbinom_le hexp_le (norm_nonneg _) (by positivity)

/-- Closed-form Schwarz determinant upper bound on `|(laurentConfluentIdealMatrix A S L rows cols).det|`. -/
theorem laurentConfluentIdealMatrix_det_explicit_schwarz_bound {A S L R₀ T₀ Y_max : ℕ}
    (rows cols : Fin L → ℕ × ℕ)
    (hr : ∀ i, (rows i).1 ≤ R₀) (ht : ∀ i, (rows i).2 ≤ T₀)
    (hy : ∀ j, laurentExpNode A S (cols j) ≤ Y_max)
    {R : ℝ} (hR : 1 ≤ R) :
    |(laurentConfluentIdealMatrix A S L rows cols).det| ≤
      (Nat.factorial L : ℝ) *
        ((1 + R * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ *
          Real.exp (R * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ))) ^ L /
        R ^ (L * (L - 1) / 2) := by
  refine laurentConfluentIdealMatrix_det_schwarz_bound A S L rows cols R _ hR (by positivity) ?_
  intro w hw i j
  exact laurentComplexConfluentMatrix_entry_circle_bound rows cols hr ht hy (by linarith) hw i j

/-! ### 3. Generalized Binomial-Vandermonde & Pólya–Rolle Zero-Multiplicity Counting -/

/-- Falling-factorial polynomial `descPoly r = ∏ k ∈ range r, (X - k)` over `ℝ`. -/
def descPoly (r : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.range r, (Polynomial.X - Polynomial.C (k : ℝ))

theorem monic_and_natDegree_descPoly (r : ℕ) :
    (descPoly r).Monic ∧ (descPoly r).natDegree = r := by
  unfold descPoly
  have hmon : ∀ k ∈ Finset.range r, (Polynomial.X - Polynomial.C (k : ℝ)).Monic := fun k _ =>
    Polynomial.monic_X_sub_C (k : ℝ)
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  have hdeg_one : ∀ k ∈ Finset.range r, (Polynomial.X - Polynomial.C (k : ℝ)).natDegree = 1 :=
    fun k _ => Polynomial.natDegree_X_sub_C (k : ℝ)
  rw [Finset.sum_congr rfl hdeg_one, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem eval_descPoly_natCast (r y : ℕ) :
    (descPoly r).eval (y : ℝ) = (r.factorial : ℝ) * (Nat.choose y r : ℝ) := by
  unfold descPoly
  rw [Polynomial.eval_prod]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rcases le_or_gt r y with hle | hlt
  · have hcast :
        ∏ k ∈ Finset.range r, ((y : ℝ) - (k : ℝ)) =
          ∏ k ∈ Finset.range r, ((y - k : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk_lt : k < r := Finset.mem_range.mp hk
      exact (Nat.cast_sub (le_trans hk_lt.le hle)).symm
    rw [hcast, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose y r]
    push_cast
    rfl
  · have hzero : ∏ k ∈ Finset.range r, ((y : ℝ) - (k : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self (y : ℝ))
    rw [hzero, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

theorem eval_descPoly_eq_sum_fin {L : ℕ} (i : Fin L) (x : ℝ) :
    (descPoly i.val).eval x = ∑ k : Fin L, (descPoly i.val).coeff k.val * x ^ k.val := by
  rw [Polynomial.eval_eq_sum_range]
  have hdeg : (descPoly i.val).natDegree = i.val := (monic_and_natDegree_descPoly i.val).2
  have hsub : Finset.range ((descPoly i.val).natDegree + 1) ⊆ Finset.range L := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  have hsum :
      ∑ k ∈ Finset.range ((descPoly i.val).natDegree + 1), (descPoly i.val).coeff k * x ^ k =
        ∑ k ∈ Finset.range L, (descPoly i.val).coeff k * x ^ k := by
    refine Finset.sum_subset hsub ?_
    intro k _ hnot
    have hk_gt : (descPoly i.val).natDegree < k := by
      rw [Finset.mem_range] at hnot
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_mul]
  rw [hsum, ← Fin.sum_univ_eq_sum_range]

/-- **Exact Binomial-Vandermonde Determinant Identity:**
    `(∏ i, i!) * det (C(Y j, i)) = ∏ i < j, (Y j - Y i)`. -/
theorem binomial_vandermonde_det_eq {L : ℕ} (Y : Fin L → ℕ) :
    (∏ i : Fin L, (i.val.factorial : ℝ)) *
        (Matrix.of fun i j : Fin L => (Nat.choose (Y j) i.val : ℝ)).det =
      ∏ i : Fin L, ∏ j ∈ Finset.Ioi i, ((Y j : ℝ) - (Y i : ℝ)) := by
  let U : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i k => (descPoly i.val).coeff k.val
  have hU_lt : U.IsLowerTriangular := by
    intro i k hlt
    have hdeg : (descPoly i.val).natDegree < k.val := by
      rw [(monic_and_natDegree_descPoly i.val).2]
      exact hlt
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  have hU_diag : ∀ i : Fin L, U i i = 1 := by
    intro i
    have hmon := monic_and_natDegree_descPoly i.val
    dsimp only [U, Matrix.of_apply]
    have hlc := hmon.1.leadingCoeff
    rwa [Polynomial.leadingCoeff, hmon.2] at hlc
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_lt]
    simp [hU_diag]
  let V : Matrix (Fin L) (Fin L) ℝ := Matrix.vandermonde fun j => (Y j : ℝ)
  let B : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j => (Nat.choose (Y j) i.val : ℝ)
  have hfac_mat :
      Matrix.of (fun i j : Fin L => (i.val.factorial : ℝ) * B i j) =
        U * Matrix.transpose V := by
    ext i j
    rw [Matrix.of_apply]
    dsimp only [B, Matrix.of_apply]
    rw [Matrix.mul_apply, ← eval_descPoly_natCast i.val (Y j),
      eval_descPoly_eq_sum_fin i (Y j : ℝ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [U, V, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hmul_col := Matrix.det_mul_column (fun i : Fin L => (i.val.factorial : ℝ)) B
  calc
    (∏ i : Fin L, (i.val.factorial : ℝ)) * B.det
        = (Matrix.of fun i j : Fin L => (i.val.factorial : ℝ) * B i j).det := hmul_col.symm
    _ = (U * Matrix.transpose V).det := by rw [hfac_mat]
    _ = U.det * (Matrix.transpose V).det := Matrix.det_mul U (Matrix.transpose V)
    _ = V.det := by rw [hU_det, one_mul, Matrix.det_transpose]
    _ = ∏ i : Fin L, ∏ j ∈ Finset.Ioi i, ((Y j : ℝ) - (Y i : ℝ)) := by
          rw [Matrix.det_vandermonde]

/-- Single-frequency integer confluent determinant is nonzero whenever `j ↦ u_j S + v_j A` is injective. -/
theorem laurentConfluentMatrix_vandermonde_det_ne_zero (A S L t₀ : ℕ) (cols : Fin L → ℕ × ℕ)
    (hinj : Function.Injective fun j => laurentExpNode A S (cols j)) :
    (laurentConfluentMatrix A S L (fun i => (i.val, t₀)) cols).det ≠ 0 := by
  intro hz
  let Y : Fin L → ℕ := fun j => laurentExpNode A S (cols j)
  let B : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j : Fin L => (Nat.choose (Y j) i.val : ℝ)
  have hcast0 :
      ((laurentConfluentMatrix A S L (fun i => (i.val, t₀)) cols).map (Int.cast : ℤ → ℝ)).det = 0 := by
    have hmap :
        (Int.castRingHom ℝ).mapMatrix (laurentConfluentMatrix A S L (fun i => (i.val, t₀)) cols) =
          (laurentConfluentMatrix A S L (fun i => (i.val, t₀)) cols).map (Int.cast : ℤ → ℝ) := by
      ext i j; rfl
    rw [← hmap, ← RingHom.map_det, hz, map_zero]
  let c : Fin L → ℝ := fun j => (3 : ℝ) ^ (t₀ * (cols j).1) * (2 : ℝ) ^ (t₀ * (cols j).2)
  have hcol_split :
      (laurentConfluentMatrix A S L (fun i => (i.val, t₀)) cols).map (Int.cast : ℤ → ℝ) =
        Matrix.of fun i j => c j * B i j := by
    ext i j
    simp only [laurentConfluentMatrix, laurentExpNode, Matrix.map_apply, Matrix.of_apply, c, Y, B]
    push_cast
    ring
  have hmul_row := Matrix.det_mul_row c B
  rw [hcol_split, hmul_row] at hcast0
  have hc_ne : (∏ j : Fin L, c j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    dsimp [c]
    positivity
  have hchoose_det : B.det = 0 := (mul_eq_zero.mp hcast0).resolve_left hc_ne
  have hvand := binomial_vandermonde_det_eq Y
  rw [show (Matrix.of fun i j : Fin L => (Nat.choose (Y j) i.val : ℝ)) = B from rfl,
    hchoose_det, mul_zero] at hvand
  have hprod_ne : (∏ i : Fin L, ∏ j ∈ Finset.Ioi i, ((Y j : ℝ) - (Y i : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hne : Y j ≠ Y i := fun heq => (ne_of_gt hij) (hinj heq)
    exact sub_ne_zero.mpr (by exact_mod_cast hne)
  exact hprod_ne hvand.symm

/-- On a coprime grid with `u_j < A` and injective `cols`, single-frequency
    `laurentConfluentMatrix A S L (fun i => (i.val, t₀)) cols` is unconditionally non-singular. -/
theorem laurentConfluentMatrix_coprime_vandermonde_det_ne_zero {A S L t₀ : ℕ}
    (hA : 1 ≤ A) (hcop : Nat.Coprime A S) (cols : Fin L → ℕ × ℕ)
    (hinj : Function.Injective cols) (hu : ∀ j, (cols j).1 < A) :
    (laurentConfluentMatrix A S L (fun i => (i.val, t₀)) cols).det ≠ 0 := by
  refine laurentConfluentMatrix_vandermonde_det_ne_zero A S L t₀ cols ?_
  intro j₁ j₂ heq
  unfold laurentExpNode at heq
  have heq' : (cols j₁).2 * A + (cols j₁).1 * S = (cols j₂).2 * A + (cols j₂).1 * S := by
    linarith
  have huv := laurent_node_injective_of_coprime hA (hu j₁) (hu j₂) hcop heq'
  exact hinj (Prod.ext huv.2 huv.1)

/-- Single-frequency non-vanishing for the original `laurentMatrix` whenever
    `j ↦ u_j A + v_j S` is injective. -/
theorem laurentMatrix_vandermonde_det_ne_zero (A S L t₀ : ℕ) (cols : Fin L → ℕ × ℕ)
    (hinj : Function.Injective fun j => laurentPolyNode A S (cols j)) :
    (laurentMatrix A S L (fun i => (i.val, t₀)) cols).det ≠ 0 := by
  intro hz
  let X : Fin L → ℕ := fun j => laurentPolyNode A S (cols j)
  let B : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j : Fin L => (Nat.choose (X j) i.val : ℝ)
  have hcast0 :
      ((laurentMatrix A S L (fun i => (i.val, t₀)) cols).map (Int.cast : ℤ → ℝ)).det = 0 := by
    have hmap :
        (Int.castRingHom ℝ).mapMatrix (laurentMatrix A S L (fun i => (i.val, t₀)) cols) =
          (laurentMatrix A S L (fun i => (i.val, t₀)) cols).map (Int.cast : ℤ → ℝ) := by
      ext i j; rfl
    rw [← hmap, ← RingHom.map_det, hz, map_zero]
  let c : Fin L → ℝ := fun j => (3 : ℝ) ^ (t₀ * (cols j).1) * (2 : ℝ) ^ (t₀ * (cols j).2)
  have hcol_split :
      (laurentMatrix A S L (fun i => (i.val, t₀)) cols).map (Int.cast : ℤ → ℝ) =
        Matrix.of fun i j => c j * B i j := by
    ext i j
    simp only [laurentMatrix, laurentPolyNode, Matrix.map_apply, Matrix.of_apply, c, X, B]
    push_cast
    ring
  have hmul_row := Matrix.det_mul_row c B
  rw [hcol_split, hmul_row] at hcast0
  have hc_ne : (∏ j : Fin L, c j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    dsimp [c]
    positivity
  have hchoose_det : B.det = 0 := (mul_eq_zero.mp hcast0).resolve_left hc_ne
  have hvand := binomial_vandermonde_det_eq X
  rw [show (Matrix.of fun i j : Fin L => (Nat.choose (X j) i.val : ℝ)) = B from rfl,
    hchoose_det, mul_zero] at hvand
  have hprod_ne : (∏ i : Fin L, ∏ j ∈ Finset.Ioi i, ((X j : ℝ) - (X i : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hne : X j ≠ X i := fun heq => (ne_of_gt hij) (hinj heq)
    exact sub_ne_zero.mpr (by exact_mod_cast hne)
  exact hprod_ne hvand.symm

/-- On a coprime grid with `v_j < A` and injective `cols`, single-frequency
    `laurentMatrix A S L (fun i => (i.val, t₀)) cols` is unconditionally non-singular. -/
theorem laurentMatrix_coprime_vandermonde_det_ne_zero {A S L t₀ : ℕ}
    (hA : 1 ≤ A) (hcop : Nat.Coprime A S) (cols : Fin L → ℕ × ℕ)
    (hinj : Function.Injective cols) (hv : ∀ j, (cols j).2 < A) :
    (laurentMatrix A S L (fun i => (i.val, t₀)) cols).det ≠ 0 := by
  refine laurentMatrix_vandermonde_det_ne_zero A S L t₀ cols ?_
  intro j₁ j₂ heq
  unfold laurentPolyNode at heq
  have huv := laurent_node_injective_of_coprime hA (hv j₁) (hv j₂) hcop heq
  exact hinj (Prod.ext huv.1 huv.2)

/-! #### Pólya–Rolle Exponential-Polynomial Zero-Multiplicity & Rectangular Non-Vanishing -/

/-- Rolle step preserving strict monotonicity of real zeros. -/
theorem rolle_strict_zeros_step {f : ℝ → ℝ} (hf : Differentiable ℝ f) {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hmono : StrictMono x) (hz : ∀ k, f (x k) = 0) :
    ∃ y : Fin (n + 1) → ℝ, StrictMono y ∧ ∀ k, deriv f (y k) = 0 := by
  have hex : ∀ k : Fin (n + 1), ∃ c ∈ Set.Ioo (x k.castSucc) (x k.succ), deriv f c = 0 := by
    intro k
    have hlt : x k.castSucc < x k.succ := hmono (@Fin.castSucc_lt_succ (n + 1) k)
    have hcont : ContinuousOn f (Set.Icc (x k.castSucc) (x k.succ)) := hf.continuous.continuousOn
    exact exists_deriv_eq_zero hlt hcont (by rw [hz k.castSucc, hz k.succ])
  let y : Fin (n + 1) → ℝ := fun k => Classical.choose (hex k)
  refine ⟨y, ?_, fun k => (Classical.choose_spec (hex k)).2⟩
  intro a b hab
  have ha := (Classical.choose_spec (hex a)).1
  have hb := (Classical.choose_spec (hex b)).1
  have hmid : x a.succ ≤ x b.castSucc := hmono.monotone (by
    change a.val + 1 ≤ b.val
    exact hab)
  exact lt_of_lt_of_le ha.2 (le_trans hmid (le_of_lt hb.1))

/-- Iterated Rolle step reducing `k` zeros across `r` differentiations. -/
theorem rolle_strict_zeros_iter (r : ℕ) :
    ∀ {m : ℕ} {f : ℕ → ℝ → ℝ},
      (∀ s, Differentiable ℝ (f s)) →
      (∀ s, deriv (f s) = f (s + 1)) →
      ∀ {x : Fin (m + r) → ℝ}, StrictMono x → (∀ k, f 0 (x k) = 0) →
        ∃ y : Fin m → ℝ, StrictMono y ∧ ∀ k, f r (y k) = 0 := by
  induction r with
  | zero =>
    intro m f _ _ x hmono hz
    exact ⟨x, hmono, hz⟩
  | succ r ih =>
    intro m f hf hderiv x hmono hz
    rcases m with _ | m
    · exact ⟨fun k => Fin.elim0 k, fun a => Fin.elim0 a, fun k => Fin.elim0 k⟩
    · have hassoc : m + 1 + (r + 1) = (m + r) + 2 := by omega
      let x' : Fin ((m + r) + 2) → ℝ := x ∘ Fin.cast hassoc.symm
      have hx'_mono : StrictMono x' := fun a b hab => hmono (by exact hab)
      obtain ⟨y', hy'_mono, hy'_z⟩ :=
        rolle_strict_zeros_step (hf 0) hx'_mono (fun k => hz _)
      let f' : ℕ → ℝ → ℝ := fun s => f (s + 1)
      have hf' : ∀ s, Differentiable ℝ (f' s) := fun s => hf (s + 1)
      have hderiv' : ∀ s, deriv (f' s) = f' (s + 1) := fun s => hderiv (s + 1)
      have hy'_f' : ∀ k, f' 0 (y' k) = 0 := by
        intro k
        have hd := hderiv 0
        dsimp [f']
        rw [← hd]
        exact hy'_z k
      have hassoc2 : (m + 1) + r = m + r + 1 := by omega
      let y'' : Fin ((m + 1) + r) → ℝ := y' ∘ Fin.cast hassoc2
      have hy''_mono : StrictMono y'' := fun a b hab => hy'_mono (by exact hab)
      have hy''_z : ∀ k, f' 0 (y'' k) = 0 := fun k => hy'_f' _
      exact ih hf' hderiv' hy''_mono hy''_z

/-- Differential shift operator `P ↦ P' + c * P` acting on polynomials multiplied by `exp (c x)`. -/
def expDerivPoly (c : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative P + Polynomial.C c * P

theorem hasDerivAt_eval_mul_exp (P : Polynomial ℝ) (c x : ℝ) :
    HasDerivAt (fun y => P.eval y * Real.exp (c * y))
      ((expDerivPoly c P).eval x * Real.exp (c * x)) x := by
  have hP : HasDerivAt (fun y => P.eval y) (Polynomial.eval x (Polynomial.derivative P)) x :=
    P.hasDerivAt x
  have hc : HasDerivAt (fun y => c * y) (c * 1) x := (hasDerivAt_id x).const_mul c
  have he : HasDerivAt (fun y => Real.exp (c * y)) (Real.exp (c * x) * (c * 1)) x :=
    (Real.hasDerivAt_exp (c * x)).comp x hc
  have hmul := hP.mul he
  convert hmul using 1
  unfold expDerivPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mul_one]
  ring

theorem expDerivPoly_deg_pres {c : ℝ} (hc : c ≠ 0) (P : Polynomial ℝ) (hP : P ≠ 0) :
    expDerivPoly c P ≠ 0 ∧ (expDerivPoly c P).natDegree = P.natDegree := by
  unfold expDerivPoly
  by_cases hp0 : P.natDegree = 0
  · have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
    have hd0 : Polynomial.derivative P = 0 := by rw [hP_eq, Polynomial.derivative_C]
    have hmul_ne : Polynomial.C c * P ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hP
    rw [hd0, zero_add]
    exact ⟨hmul_ne, Polynomial.natDegree_C_mul hc⟩
  · have hlt_der : (Polynomial.derivative P).natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt hp0
    have hdeg_mul : (Polynomial.C c * P).natDegree = P.natDegree :=
      Polynomial.natDegree_C_mul hc
    have hdeg_add : (Polynomial.derivative P + Polynomial.C c * P).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdeg_mul]
    have hne : Polynomial.derivative P + Polynomial.C c * P ≠ 0 := by
      intro hz
      rw [hz, Polynomial.natDegree_zero] at hdeg_add
      exact hp0 hdeg_add.symm
    exact ⟨hne, hdeg_add⟩

theorem expDerivPoly_iter_iff_and_deg {c : ℝ} (hc : c ≠ 0) (r : ℕ) (P : Polynomial ℝ)
    {d : ℕ} (hdeg : P = 0 ∨ P.natDegree < d) :
    ((expDerivPoly c)^[r] P = 0 ↔ P = 0) ∧
      ((expDerivPoly c)^[r] P = 0 ∨ ((expDerivPoly c)^[r] P).natDegree < d) := by
  induction r with
  | zero =>
    exact ⟨Iff.rfl, hdeg⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hstep0 : expDerivPoly c 0 = 0 := by simp [expDerivPoly]
    by_cases hP : P = 0
    · subst hP
      have hiter0 : (expDerivPoly c)^[r] 0 = 0 := (ih.1).mpr rfl
      rw [hiter0, hstep0]
      simp
    · have hr_ne : (expDerivPoly c)^[r] P ≠ 0 := mt (ih.1).mp hP
      have hr_lt : ((expDerivPoly c)^[r] P).natDegree < d := ih.2.resolve_left hr_ne
      obtain ⟨hsucc_ne, hsucc_deg⟩ := expDerivPoly_deg_pres hc _ hr_ne
      exact ⟨⟨fun h => False.elim (hsucc_ne h), fun h => False.elim (hP h)⟩,
        Or.inr (by omega)⟩

theorem expDerivPoly_zero_iter_eq_zero (d : ℕ) (P : Polynomial ℝ)
    (hdeg : P = 0 ∨ P.natDegree < d) : (expDerivPoly 0)^[d] P = 0 := by
  have hexp0 : ∀ Q : Polynomial ℝ, expDerivPoly 0 Q = Polynomial.derivative Q := by
    intro Q
    simp [expDerivPoly]
  have hiter_eq : ∀ (k : ℕ) (Q : Polynomial ℝ),
      (expDerivPoly 0)^[k] Q = (Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[k] Q := by
    intro k
    induction k with
    | zero => intro Q; rfl
    | succ k ih =>
      intro Q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hexp0]
  rw [hiter_eq d P]
  induction d generalizing P with
  | zero =>
    rcases hdeg with rfl | hlt
    · rfl
    · exact absurd hlt (Nat.not_lt_zero _)
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    rcases hdeg with rfl | hlt
    · rw [Polynomial.derivative_zero]
      exact ih 0 (Or.inl rfl)
    · by_cases hp0 : P.natDegree = 0
      · have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
        rw [hP_eq, Polynomial.derivative_C]
        exact ih 0 (Or.inl rfl)
      · have hlt' : (Polynomial.derivative P).natDegree < d := by
          have hder := Polynomial.natDegree_derivative_lt hp0
          omega
        exact ih (Polynomial.derivative P) (Or.inr hlt')

/-- A polynomial of degree `< d` vanishing on `d` strictly increasing points in `ℝ` is identically `0`. -/
theorem poly_eq_zero_of_strictMono_zeros {d : ℕ} (P : Polynomial ℝ)
    (hdeg : P = 0 ∨ P.natDegree < d) {x : Fin d → ℝ} (hmono : StrictMono x)
    (hz : ∀ k, P.eval (x k) = 0) : P = 0 := by
  by_contra hP
  have hlt : P.natDegree < d := hdeg.resolve_left hP
  let s : Finset ℝ := Finset.univ.image x
  have hs_card : s.card = d := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  have hs_le : s.val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ s
    · have ha_x : ∃ k, x k = a := by simpa [s] using ha
      obtain ⟨k, rfl⟩ := ha_x
      have hmem : x k ∈ P.roots := (Polynomial.mem_roots hP).mpr (hz k)
      have hcnt_le : s.val.count (x k) ≤ 1 := Multiset.nodup_iff_count_le_one.mp s.nodup (x k)
      have hpos : 0 < P.roots.count (x k) := Multiset.count_pos.mpr hmem
      omega
    · have hcnt0 : s.val.count a = 0 := Multiset.count_eq_zero.mpr (by simpa [Finset.mem_val] using ha)
      omega
  have hcard_le : s.card ≤ P.roots.card := Multiset.card_le_card hs_le
  have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- **Pólya–Rolle Real Exponential-Polynomial Zero-Multiplicity Theorem:**
    Any real exponential polynomial `∑ t : Fin m, (P t).eval x * Real.exp (μ t * x)` with distinct
    frequencies `μ` and `deg (P t) < d` that vanishes on `m * d` strictly increasing real points has
    every polynomial coefficient `P t = 0`. -/
theorem real_exp_poly_eq_zero_of_strictMono_zeros :
    ∀ {m d : ℕ} (P : Fin m → Polynomial ℝ) (μ : Fin m → ℝ),
      Function.Injective μ →
      (∀ t, P t = 0 ∨ (P t).natDegree < d) →
      ∀ {x : Fin (m * d) → ℝ}, StrictMono x →
      (∀ k, ∑ t : Fin m, (P t).eval (x k) * Real.exp (μ t * x k) = 0) →
      ∀ t, P t = 0 := by
  intro m
  induction m with
  | zero =>
    intro d P μ _ _ x _ _ t
    exact Fin.elim0 t
  | succ m' ih =>
    intro d P μ hμ hdeg x hmono hz
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · intro t
      rcases hdeg t with h0 | hlt
      · exact h0
      · exact absurd hlt (Nat.not_lt_zero _)
    · rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
      · intro t
        have ht0 : t = 0 := Fin.eq_zero t
        subst ht0
        let x' : Fin d → ℝ := fun k => x (Fin.cast (Nat.one_mul d).symm k)
        have hx'_mono : StrictMono x' := fun a b hab => by
          apply hmono
          change (Fin.cast (Nat.one_mul d).symm a).val < (Fin.cast (Nat.one_mul d).symm b).val
          simpa using hab
        have hx'_z : ∀ k, (P 0).eval (x' k) = 0 := by
          intro k
          have hk := hz (Fin.cast (Nat.one_mul d).symm k)
          rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun i _ => Fin.elim0 i), zero_add] at hk
          change (P 0).eval (x' k) * Real.exp (μ 0 * x' k) = 0 at hk
          exact (mul_eq_zero.mp hk).resolve_right (Real.exp_ne_zero _)
        exact poly_eq_zero_of_strictMono_zeros (P 0) (hdeg 0) hx'_mono hx'_z
      · let c : Fin (m' + 1) → ℝ := fun t => μ t - μ (Fin.last m')
        let g : ℕ → ℝ → ℝ := fun r y =>
          ∑ t : Fin (m' + 1), ((expDerivPoly (c t))^[r] (P t)).eval y * Real.exp (c t * y)
        have hg_diff : ∀ r, Differentiable ℝ (g r) := by
          intro r y
          refine DifferentiableAt.fun_sum fun t _ => ?_
          exact (hasDerivAt_eval_mul_exp ((expDerivPoly (c t))^[r] (P t)) (c t) y).differentiableAt
        have hg_deriv : ∀ r, deriv (g r) = g (r + 1) := by
          intro r
          ext y
          have hsum_d :
              HasDerivAt (g r)
                (∑ t : Fin (m' + 1),
                  (expDerivPoly (c t) ((expDerivPoly (c t))^[r] (P t))).eval y *
                    Real.exp (c t * y)) y := by
            refine HasDerivAt.fun_sum fun t _ => ?_
            exact hasDerivAt_eval_mul_exp ((expDerivPoly (c t))^[r] (P t)) (c t) y
          rw [hsum_d.deriv]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Function.iterate_succ_apply']
        have hg0_z : ∀ k, g 0 (x k) = 0 := by
          intro k
          have hmul :
              g 0 (x k) =
                Real.exp (-μ (Fin.last m') * x k) *
                  ∑ t : Fin (m' + 1), (P t).eval (x k) * Real.exp (μ t * x k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [g, c]
            rw [← mul_assoc, mul_comm (Real.exp (-μ (Fin.last m') * x k)) ((P t).eval (x k)),
              mul_assoc ((P t).eval (x k)), ← Real.exp_add]
            congr 2
            ring
          rw [hmul, hz k, mul_zero]
        have hlen : (m' + 1) * d = m' * d + d := Nat.succ_mul m' d
        let x' : Fin (m' * d + d) → ℝ := x ∘ Fin.cast hlen.symm
        have hx'_mono : StrictMono x' := fun a b hab => hmono (by exact hab)
        have hx'_z : ∀ k, g 0 (x' k) = 0 := fun k => hg0_z _
        obtain ⟨y, hy_mono, hy_z⟩ := rolle_strict_zeros_iter d hg_diff hg_deriv hx'_mono hx'_z
        have hlast_c : c (Fin.last m') = 0 := sub_self _
        have hlast_zero : (expDerivPoly (c (Fin.last m')))^[d] (P (Fin.last m')) = 0 := by
          rw [hlast_c]
          exact expDerivPoly_zero_iter_eq_zero d (P (Fin.last m')) (hdeg (Fin.last m'))
        let P' : Fin m' → Polynomial ℝ := fun t =>
          (expDerivPoly (c t.castSucc))^[d] (P t.castSucc)
        let c' : Fin m' → ℝ := fun t => c t.castSucc
        have hc'_inj : Function.Injective c' := by
          intro a b hab
          have hab' : μ a.castSucc = μ b.castSucc := by
            dsimp [c', c] at hab
            linarith
          exact Fin.castSucc_injective m' (hμ hab')
        have hc'_ne : ∀ t : Fin m', c' t ≠ 0 := by
          intro t h0
          have heq : μ t.castSucc = μ (Fin.last m') := by
            dsimp [c', c] at h0
            linarith
          exact Fin.castSucc_ne_last t (hμ heq)
        have hP'_deg : ∀ t : Fin m', P' t = 0 ∨ (P' t).natDegree < d := fun t =>
          (expDerivPoly_iter_iff_and_deg (hc'_ne t) d (P t.castSucc) (hdeg t.castSucc)).2
        have hy_red :
            ∀ k : Fin (m' * d),
              ∑ t : Fin m', (P' t).eval (y k) * Real.exp (c' t * y k) = 0 := by
          intro k
          have hk := hy_z k
          dsimp [g] at hk
          rw [Fin.sum_univ_castSucc, hlast_zero, Polynomial.eval_zero, zero_mul, add_zero] at hk
          exact hk
        have hP'_zero : ∀ t : Fin m', P' t = 0 := ih P' c' hc'_inj hP'_deg hy_mono hy_red
        have hP_front_zero : ∀ t : Fin m', P t.castSucc = 0 := fun t =>
          (expDerivPoly_iter_iff_and_deg (hc'_ne t) d (P t.castSucc) (hdeg t.castSucc)).1.mp
            (hP'_zero t)
        have hd_le_prod : d ≤ (m' + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos m')
        let x_front : Fin d → ℝ := fun k => x (Fin.castLE hd_le_prod k)
        have hx_front_mono : StrictMono x_front := fun a b hab => hmono (by exact hab)
        have hx_front_z : ∀ k : Fin d, (P (Fin.last m')).eval (x_front k) = 0 := by
          intro k
          have hk := hz (Fin.castLE hd_le_prod k)
          rw [Fin.sum_univ_castSucc] at hk
          have hsum0 :
              ∑ t : Fin m',
                  (P t.castSucc).eval (x (Fin.castLE hd_le_prod k)) *
                    Real.exp (μ t.castSucc * x (Fin.castLE hd_le_prod k)) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [hP_front_zero t, Polynomial.eval_zero, zero_mul]
          rw [hsum0, zero_add] at hk
          exact (mul_eq_zero.mp hk).resolve_right (Real.exp_ne_zero _)
        have hP_last_zero : P (Fin.last m') = 0 :=
          poly_eq_zero_of_strictMono_zeros (P (Fin.last m')) (hdeg (Fin.last m'))
            hx_front_mono hx_front_z
        intro t
        refine Fin.lastCases hP_last_zero hP_front_zero t

/-- Canonical rectangular `(r, t)` enumeration over `Fin ((R₀ + 1) * (T₀ + 1))`. -/
def laurentRectRows (R₀ T₀ : ℕ) (i : Fin ((R₀ + 1) * (T₀ + 1))) : ℕ × ℕ :=
  (i.val % (R₀ + 1), i.val / (R₀ + 1))

private theorem natDegree_sum_le_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℝ) (n : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ n) :
    (∑ i ∈ s, f i).natDegree ≤ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_le : (f a).natDegree ≤ n := hf a (Finset.mem_insert_self a s)
    have hs_le : (∑ i ∈ s, f i).natDegree ≤ n := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ha_le hs_le)

private theorem eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

/-- **Unconditional Pólya–Rolle Rectangular Determinant Non-Vanishing:**
    For any `A, S, R₀, T₀ : ℕ` (`1 ≤ S`) and rectangular row grid `laurentRectRows R₀ T₀`, the
    ideal confluent matrix `laurentConfluentIdealMatrix` is unconditionally non-singular whenever
    `j ↦ laurentExpNode A S (cols j)` is injective. -/
theorem laurentConfluentIdealMatrix_rect_det_ne_zero {A S R₀ T₀ : ℕ} (hS : 1 ≤ S)
    (cols : Fin ((R₀ + 1) * (T₀ + 1)) → ℕ × ℕ)
    (hinj : Function.Injective fun j => laurentExpNode A S (cols j)) :
    (laurentConfluentIdealMatrix A S ((R₀ + 1) * (T₀ + 1)) (laurentRectRows R₀ T₀) cols).det ≠ 0 := by
  let L : ℕ := (R₀ + 1) * (T₀ + 1)
  let Q : Matrix (Fin L) (Fin L) ℝ :=
    laurentConfluentIdealMatrix A S L (laurentRectRows R₀ T₀) cols
  let QT : Matrix (Fin L) (Fin L) ℝ := Matrix.transpose Q
  have hT_inj : ∀ w : Fin L → ℝ, QT.mulVec w = 0 → w = 0 := by
    intro w hw
    have hcol_zero :
        ∀ j : Fin L,
          ∑ i : Fin L, w i * Q i j = 0 := by
      intro j
      have hj := congrFun hw j
      simpa [QT, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hj
    let pairFin : Fin (R₀ + 1) → Fin (T₀ + 1) → Fin L := fun r t =>
      ⟨r.val + (R₀ + 1) * t.val, by
        have hr := r.isLt
        have ht := t.isLt
        dsimp [L]
        nlinarith⟩
    let ePair : Fin (R₀ + 1) × Fin (T₀ + 1) ≃ Fin L :=
      { toFun := fun p => pairFin p.1 p.2
        invFun := fun i =>
          (⟨i.val % (R₀ + 1), Nat.mod_lt _ (Nat.succ_pos R₀)⟩,
           ⟨i.val / (R₀ + 1), Nat.div_lt_of_lt_mul (by
             have hi := i.isLt
             dsimp [L] at hi
             linarith)⟩)
        left_inv := fun p => by
          ext
          · dsimp [pairFin]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
          · dsimp [pairFin]
            rw [Nat.add_mul_div_left _ _ (Nat.succ_pos R₀), Nat.div_eq_of_lt p.1.isLt, zero_add]
        right_inv := fun i => by
          ext
          dsimp [pairFin]
          exact Nat.mod_add_div i.val (R₀ + 1) }
    let P : Fin (T₀ + 1) → Polynomial ℝ := fun t =>
      ∑ r : Fin (R₀ + 1),
        Polynomial.C (w (pairFin r t) * ((r.val.factorial : ℝ))⁻¹) * descPoly r.val
    let μ : Fin (T₀ + 1) → ℝ := fun t => (t.val : ℝ) * Real.log 3 / (S : ℝ)
    have hμ_inj : Function.Injective μ := by
      intro t₁ t₂ heq
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      have hval : (t₁.val : ℝ) = (t₂.val : ℝ) := by
        dsimp [μ] at heq
        have heq1 : (t₁.val : ℝ) * (Real.log 3 / (S : ℝ)) =
            (t₂.val : ℝ) * (Real.log 3 / (S : ℝ)) := by
          rw [mul_div_assoc, mul_div_assoc] at heq
          exact heq
        exact mul_right_cancel₀ (div_ne_zero hlog3.ne' hS_pos.ne') heq1
      exact Fin.ext (by exact_mod_cast hval)
    have hP_deg : ∀ t, P t = 0 ∨ (P t).natDegree < R₀ + 1 := by
      intro t
      right
      have hlt_all :
          ∀ r ∈ (Finset.univ : Finset (Fin (R₀ + 1))),
            (Polynomial.C (w (pairFin r t) * ((r.val.factorial : ℝ))⁻¹) * descPoly r.val).natDegree ≤
              R₀ := by
        intro r _
        have h1 := Polynomial.natDegree_C_mul_le
          (w (pairFin r t) * ((r.val.factorial : ℝ))⁻¹) (descPoly r.val)
        have h2 : (descPoly r.val).natDegree = r.val := (monic_and_natDegree_descPoly r.val).2
        have hr := r.isLt
        omega
      have hle := natDegree_sum_le_bound Finset.univ _ R₀ hlt_all
      dsimp [P]
      omega
    have hsum_rewrite :
        ∀ j : Fin L,
          ∑ i : Fin L, w i * Q i j =
            ∑ t : Fin (T₀ + 1),
              (P t).eval (laurentExpNode A S (cols j) : ℝ) *
                Real.exp (μ t * (laurentExpNode A S (cols j) : ℝ)) := by
      intro j
      rw [← Equiv.sum_comp ePair (fun i => w i * Q i j), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun t _ => ?_
      have heval_sum :
          (P t).eval (laurentExpNode A S (cols j) : ℝ) =
            ∑ r : Fin (R₀ + 1),
              w (pairFin r t) * (Nat.choose (laurentExpNode A S (cols j)) r.val : ℝ) := by
        dsimp [P]
        rw [eval_sum_poly]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, eval_descPoly_natCast]
        have hfac0 : (r.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.val)
        rw [mul_assoc, ← mul_assoc ((r.val.factorial : ℝ))⁻¹, inv_mul_cancel₀ hfac0, one_mul]
      rw [heval_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpair_rows :
          laurentRectRows R₀ T₀ (pairFin r t) = (r.val, t.val) := by
        unfold laurentRectRows
        dsimp [pairFin]
        exact Prod.ext
          (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
          (by rw [Nat.add_mul_div_left _ _ (Nat.succ_pos R₀), Nat.div_eq_of_lt r.isLt, zero_add])
      change w (pairFin r t) *
          laurentIdealEntry S (laurentRectRows R₀ T₀ (pairFin r t)).1
            (laurentRectRows R₀ T₀ (pairFin r t)).2
            (laurentExpNode A S (cols j)) (laurentExpNode A S (cols j)) =
        w (pairFin r t) * (Nat.choose (laurentExpNode A S (cols j)) r.val : ℝ) *
          Real.exp (μ t * (laurentExpNode A S (cols j) : ℝ))
      rw [hpair_rows]
      unfold laurentIdealEntry
      have hexp_eq :
          (((t.val * laurentExpNode A S (cols j) : ℕ) : ℝ) * Real.log 3 / (S : ℝ)) =
            μ t * (laurentExpNode A S (cols j) : ℝ) := by
        dsimp [μ]
        push_cast
        ring
      rw [hexp_eq]
      ring
    let Yset : Finset ℕ := Finset.univ.image (fun j : Fin L => laurentExpNode A S (cols j))
    have hYset_card : Yset.card = L := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hcomm_card : Yset.card = (T₀ + 1) * (R₀ + 1) := by
      rw [hYset_card]
      dsimp [L]
      ring
    let emb : Fin ((T₀ + 1) * (R₀ + 1)) ↪o ℕ := Yset.orderEmbOfFin hcomm_card
    let x : Fin ((T₀ + 1) * (R₀ + 1)) → ℝ := fun k => (emb k : ℝ)
    have hx_mono : StrictMono x := fun a b hab => by
      dsimp [x]
      exact_mod_cast emb.strictMono hab
    have hx_z :
        ∀ k, ∑ t : Fin (T₀ + 1), (P t).eval (x k) * Real.exp (μ t * x k) = 0 := by
      intro k
      have hk_mem : emb k ∈ Yset := Finset.orderEmbOfFin_mem Yset hcomm_card k
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk_mem
      have hxj : x k = (laurentExpNode A S (cols j) : ℝ) := by
        dsimp [x]
        exact congrArg Nat.cast hj.symm
      rw [hxj, ← hsum_rewrite j]
      exact hcol_zero j
    have hP_zero := real_exp_poly_eq_zero_of_strictMono_zeros P μ hμ_inj hP_deg hx_mono hx_z
    have hw_zero_pair : ∀ t r, w (pairFin r t) = 0 := by
      intro t
      have hPt0 := hP_zero t
      let v : Fin (R₀ + 1) → ℝ := fun r => w (pairFin r t) * ((r.val.factorial : ℝ))⁻¹
      let U : Matrix (Fin (R₀ + 1)) (Fin (R₀ + 1)) ℝ :=
        Matrix.of fun k r => (descPoly r.val).coeff k.val
      have hU_ut : ∀ k r : Fin (R₀ + 1), r < k → U k r = 0 := by
        intro k r hlt
        have hdeg : (descPoly r.val).natDegree < k.val := by
          rw [(monic_and_natDegree_descPoly r.val).2]
          exact hlt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
      have hU_diag : ∀ r : Fin (R₀ + 1), U r r = 1 := by
        intro r
        have hmon := monic_and_natDegree_descPoly r.val
        dsimp only [U, Matrix.of_apply]
        have hlc := hmon.1.leadingCoeff
        rwa [Polynomial.leadingCoeff, hmon.2] at hlc
      have hU_mul : U.mulVec v = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff k.val) hPt0
        rw [coeff_sum_poly, Polynomial.coeff_zero] at hcoeff
        simp_rw [Polynomial.coeff_C_mul] at hcoeff
        simpa [U, v, mul_comm] using hcoeff
      have hv_zero : ∀ r : Fin (R₀ + 1), v r = 0 := by
        have hind : ∀ m : ℕ, m ≤ R₀ + 1 → ∀ r : Fin (R₀ + 1), R₀ + 1 - m ≤ r.val → v r = 0 := by
          intro m
          induction m with
          | zero =>
            intro _ r hr
            have hrlt := r.isLt
            omega
          | succ m ihm =>
            intro hm r hr
            by_cases hr_top : r.val = R₀ - m
            · have hrow := congrFun hU_mul r
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
              have hsplit := Finset.add_sum_erase Finset.univ (fun s => U r s * v s) (Finset.mem_univ r)
              have hrest :
                  ∑ s ∈ Finset.univ.erase r, U r s * v s = 0 := by
                refine Finset.sum_eq_zero fun s hs => ?_
                have hs_ne : s ≠ r := Finset.ne_of_mem_erase hs
                rcases lt_or_gt_of_ne hs_ne with hlt | hgt
                · rw [hU_ut r s hlt, zero_mul]
                · have hs_ge : R₀ + 1 - m ≤ s.val := by omega
                  rw [ihm (by omega) s hs_ge, mul_zero]
              rw [← hsplit, hrest, add_zero, hU_diag r, one_mul] at hrow
              exact hrow
            · refine ihm (by omega) r ?_
              omega
        intro r
        exact hind (R₀ + 1) le_rfl r (by simp)
      intro r
      have hr0 := hv_zero r
      dsimp [v] at hr0
      have hfac0 : ((r.val.factorial : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.val))
      exact (mul_eq_zero.mp hr0).resolve_right hfac0
    ext i
    rw [← ePair.right_inv i]
    exact hw_zero_pair (ePair.symm i).2 (ePair.symm i).1
  have hlin_inj : Function.Injective (Matrix.toLin' QT) := by
    intro u v huv
    simp only [Matrix.toLin'_apply] at huv
    exact sub_eq_zero.mp (hT_inj (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  let eqv : (Fin L → ℝ) ≃ₗ[ℝ] (Fin L → ℝ) :=
    LinearEquiv.ofBijective (Matrix.toLin' QT) ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
  have hQT_det : QT.det ≠ 0 := by
    rw [← LinearMap.det_toLin']
    exact (LinearEquiv.isUnit_det' eqv).ne_zero
  dsimp [QT] at hQT_det
  rwa [← Matrix.det_transpose Q]

/-! ### 4. Master Schwarz + 2D Zero-Estimate Certificate Synthesis -/

/-- Quantitative Schwarz + perturbation schedule on a 2D integer grid closing `LaurentDeterminantCertificate`.
    Captures any construction providing non-singular confluent `(L × L)` integer minors whose
    circle Schwarz bound `< 1/2` and Stage 6A perturbation error `≤ 1/2` combine to `|det| < 1`. -/
def LaurentSchwarzSchedule : Prop :=
  ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S →
    (2 : ℝ) ^ (30 * (bitLen A) ^ 2) * linearForm23 A S < 1 →
    ∃ (L T V : ℕ) (rows cols : Fin L → ℕ × ℕ) (R M_R B : ℝ),
      1 ≤ R ∧ 0 ≤ M_R ∧ 0 ≤ B ∧
      (laurentConfluentMatrix A S L rows cols).det ≠ 0 ∧
      (∀ i, (rows i).2 ≤ T) ∧
      (∀ j, (cols j).2 ≤ V) ∧
      (∀ i j, ((laurentConfluentMatrix A S L rows cols i j : ℤ) : ℝ) ≤ B) ∧
      (∀ w : ℂ, ‖w‖ = R → ∀ i j : Fin L,
        ‖laurentComplexConfluentMatrix A S L rows cols w i j‖ ≤ M_R) ∧
      (Nat.factorial L : ℝ) * M_R ^ L / R ^ (L * (L - 1) / 2) < 1 / 2 ∧
      (Nat.factorial L : ℝ) * (L : ℝ) *
        (((T * V : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * B ^ L ≤ 1 / 2

/-- Combining Stage 6A (`laurentConfluentMatrix_det_triangle_split`) with Stage 6B
    (`laurentConfluentIdealMatrix_det_schwarz_bound`) unconditionally discharges
    `LaurentDeterminantCertificate` from `LaurentSchwarzSchedule`. -/
theorem laurent_schwarz_schedule_implies_certificate
    (h : LaurentSchwarzSchedule) : LaurentDeterminantCertificate := by
  refine laurent_confluent_small_det_implies_certificate ?_
  intro A S hA hratio hlt
  obtain ⟨L, T, V, rows, cols, R, M_R, B, hR, hM_R, hB_nn, hdet_ne,
    ht, hv, hB, hcirc, hsch, hpert⟩ := h A S hA hratio hlt
  have hA1 : 1 ≤ A := by omega
  have htri := laurentConfluentMatrix_det_triangle_split hA1 hratio rows cols B hB_nn ht hv hB
  have hideal := laurentConfluentIdealMatrix_det_schwarz_bound A S L rows cols R M_R hR hM_R hcirc
  exact ⟨L, rows, cols, hdet_ne, by linarith⟩

/-- Discharges `EffectiveLaurent23` from `LaurentSchwarzSchedule`. -/
theorem laurent_schwarz_schedule_implies_effectiveLaurent23
    (h : LaurentSchwarzSchedule) : EffectiveLaurent23 :=
  laurent_certificate_implies_effectiveLaurent23 (laurent_schwarz_schedule_implies_certificate h)

/-- Excludes all `1 ≤ m ≤ 18`-circuit Collatz cycles from `LaurentSchwarzSchedule`. -/
theorem laurent_schwarz_schedule_closes_eighteen_circuits
    (h : LaurentSchwarzSchedule) :
    ∀ (cs : List (ℕ × ℕ)) (n : ℕ),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  laurent_certificate_closes_eighteen_circuit_cycles (laurent_schwarz_schedule_implies_certificate h)

/-- Discharges effective finiteness of `m`-circuit Collatz cycles for every `m ≥ 1` from `LaurentSchwarzSchedule`. -/
theorem laurent_schwarz_schedule_implies_all_m_finiteness
    (h : LaurentSchwarzSchedule)
    (cs : List (ℕ × ℕ)) (x₀ : ℕ)
    (hne : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs < 2 ^ (2 * cs.length + 32) ∧
    totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 32) ∧
    x₀ < 2 ^ (2 ^ cs.length * (2 * cs.length + 33 + 30 * (2 * cs.length + 33) ^ 2)) :=
  laurent_certificate_implies_all_m_finiteness (laurent_schwarz_schedule_implies_certificate h)
    cs x₀ hne hx₀ hv hcyc hnontriv

end

end PerfectoidBridge
