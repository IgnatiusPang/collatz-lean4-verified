import CollatzAnalytic.GaloisResultantDivisibility
import Mathlib.Tactic

/-!
# Phase 67 (Track 2): Barrier `B-35` — the polynomial carry cone is blind to integrality

Barrier `B-30` (`all_roots_galois_divisibility_is_classical`) left one escape direction for the
identity (same sign convention as `GaloisResultantDivisibility.lean`)

`((X + 1)^A - X^S) * B + M * wordCPolyX1 S w = (2 - X) * C`,   `A = onesTotal S w`, `3^A < 2^S`,

namely the coefficient cone: the start value's digit polynomial `B / M` has coefficients in
`[0, 1]` and the carry quotient `C` has non-negative coefficients. At `X = 2` the identity reads
`M * wordC S w = (2^S - 3^A) * B(2)` (the cycle equation with `x₀ = B(2) / M`).

This file proves that the cone does not see integrality:

* `poly_cone_carry_nonneg_of_identity`: for every word with `3^A < 2^S`, every `M` and every `B`
  with non-negative coefficients, **every** `C` solving the identity has non-negative
  coefficients. Non-negativity of the carry quotient is automatic.
* `poly_cone_relaxation_admits_every_word`: every word with `3^A < 2^S` admits `M ≥ 1`, `B` with
  `0 ≤ B.coeff i ≤ M` and `C ≥ 0` solving the identity.
* `poly_cone_identity_eval_perron`, `poly_cone_identity_eval_neg_one`: evaluations at a real root
  `ρ ∈ [0, 2]` of `(X + 1)^A - X^S` and at `X = -1` are consequences of the identity and `C ≥ 0`.

Proof idea: with `lowEvalTwo n P = ∑_{j < n} P.coeff j * 2^j`, the identity gives
`2^(i+1) * C.coeff i = lowEvalTwo (i+1) (F * B + M * W)`. Below degree `S` all coefficients of the
left side are non-negative; from degree `S` on, `lowEvalTwo m F ≥ -(2^S - 3^A)` for every `m`,
`lowEvalTwo n W = wordC` and `lowEvalTwo n B ≤ B(2)`.

Four-foil check (lab `simulations/discovery/poly_cone_ghost_pole_lab.py`): the ghost `5/7` is
admitted (`B = 5`, `M = 7`, `C = 6 + 15 X + 10 X^2 + 5 X^3`); the `5n + 1` cycles `13`, `17` and all
`5n + 1` words with `5^A < 2^S` are admitted; the `3n - 1` cycles `5`, `17` have `C ≥ 0`; the
statement is pointwise on every word and excludes none.

**Live escape:** the constraint `B.coeff i ∈ {0, 1}` with `M = 1` (integrality itself), or size
laws on `x₀`; the real cone carries no information.
-/

namespace CollatzSynthesis

open Polynomial
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.EffectiveMultiTermSUnit
open CollatzAnalytic.GaloisResultantDivisibility

/-! ### 1. Low partial evaluation at `2` -/

/-- Partial evaluation at `2` of the coefficients below degree `n`. -/
def lowEvalTwo (n : ℕ) (P : ℤ[X]) : ℤ :=
  ∑ j ∈ Finset.range n, P.coeff j * 2 ^ j

lemma lowEvalTwo_succ (n : ℕ) (P : ℤ[X]) :
    lowEvalTwo (n + 1) P = lowEvalTwo n P + P.coeff n * 2 ^ n :=
  Finset.sum_range_succ _ _

lemma lowEvalTwo_add (n : ℕ) (P Q : ℤ[X]) :
    lowEvalTwo n (P + Q) = lowEvalTwo n P + lowEvalTwo n Q := by
  unfold lowEvalTwo
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_add]; ring

lemma lowEvalTwo_C_mul (n : ℕ) (c : ℤ) (P : ℤ[X]) :
    lowEvalTwo n (C c * P) = c * lowEvalTwo n P := by
  unfold lowEvalTwo
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul]; ring

lemma lowEvalTwo_succ_X_mul (n : ℕ) (P : ℤ[X]) :
    lowEvalTwo (n + 1) (X * P) = 2 * lowEvalTwo n P := by
  unfold lowEvalTwo
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [coeff_X_mul, coeff_X_mul_zero, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma lowEvalTwo_succ_divX (n : ℕ) (B : ℤ[X]) :
    lowEvalTwo (n + 1) B = B.coeff 0 + 2 * lowEvalTwo n B.divX := by
  unfold lowEvalTwo
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [coeff_divX, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma lowEvalTwo_eq_eval {n : ℕ} {P : ℤ[X]} (h : P.natDegree < n) :
    lowEvalTwo n P = P.eval 2 :=
  (eval_eq_sum_range' h 2).symm

lemma lowEvalTwo_le_eval {B : ℤ[X]} (hB : ∀ i, 0 ≤ B.coeff i) (n : ℕ) :
    lowEvalTwo n B ≤ B.eval 2 := by
  rw [eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_right n (B.natDegree + 1))) 2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
    (fun j _ _ => mul_nonneg (hB j) (by positivity))

/-- If `N = (2 - X) * C` then `2^(i+1) * C.coeff i` is the low partial evaluation of `N`. -/
lemma two_pow_mul_coeff_eq_lowEvalTwo (N C : ℤ[X]) (h : N = (2 - X) * C) (i : ℕ) :
    2 ^ (i + 1) * C.coeff i = lowEvalTwo (i + 1) N := by
  have h2 : (2 : ℤ[X]) = Polynomial.C 2 := rfl
  have hc0 : N.coeff 0 = 2 * C.coeff 0 := by
    rw [h, sub_mul, coeff_sub, h2, coeff_C_mul, coeff_X_mul_zero, sub_zero]
  have hcs : ∀ j, N.coeff (j + 1) = 2 * C.coeff (j + 1) - C.coeff j := fun j => by
    rw [h, sub_mul, coeff_sub, h2, coeff_C_mul, coeff_X_mul]
  induction i with
  | zero =>
    rw [lowEvalTwo_succ, hc0]
    simp [lowEvalTwo]
  | succ i ih =>
    rw [lowEvalTwo_succ, ← ih, hcs]
    ring

/-- Convolution bound: if every low partial evaluation of `F` is at least `-D`, then for `B` with
    non-negative coefficients `lowEvalTwo n (F * B) ≥ -D * lowEvalTwo n B`. -/
lemma lowEvalTwo_mul_ge (F : ℤ[X]) (D : ℤ) (hF : ∀ m, -D ≤ lowEvalTwo m F) :
    ∀ (n : ℕ) (B : ℤ[X]), (∀ i, 0 ≤ B.coeff i) →
      -D * lowEvalTwo n B ≤ lowEvalTwo n (F * B) := by
  intro n
  induction n with
  | zero =>
    intro B _
    simp [lowEvalTwo]
  | succ n ih =>
    intro B hB
    have hdec : F * B = X * (F * B.divX) + C (B.coeff 0) * F := by
      conv_lhs => rw [← divX_mul_X_add B]
      ring
    have hB' : ∀ i, 0 ≤ B.divX.coeff i := fun i => by
      rw [coeff_divX]
      exact hB _
    have h1 := ih B.divX hB'
    have h2 := mul_le_mul_of_nonneg_left (hF (n + 1)) (hB 0)
    rw [hdec, lowEvalTwo_add, lowEvalTwo_succ_X_mul, lowEvalTwo_C_mul, lowEvalTwo_succ_divX]
    nlinarith [h1, h2]

/-! ### 2. Coefficient facts for `(X + 1)^A - X^S` and `wordCPolyX1` -/

lemma coeff_mul_nonneg_of_nonneg {P Q : ℤ[X]} (hP : ∀ i, 0 ≤ P.coeff i)
    (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) : 0 ≤ (P * Q).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP _) (hQ _)

lemma coeff_X_add_one_nonneg (i : ℕ) : 0 ≤ ((X + 1 : ℤ[X])).coeff i := by
  rw [coeff_add, coeff_X, coeff_one]
  split_ifs <;> norm_num

lemma coeff_X_add_one_pow_nonneg (A i : ℕ) : 0 ≤ ((X + 1 : ℤ[X]) ^ A).coeff i := by
  induction A generalizing i with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ A ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg_of_nonneg ih coeff_X_add_one_nonneg i

lemma coeff_wordCPolyX1_nonneg (H : ℕ) (w : ℕ → Bool) (i : ℕ) :
    0 ≤ (wordCPolyX1 H w).coeff i := by
  induction H generalizing i with
  | zero => simp [wordCPolyX1]
  | succ t ih =>
    rw [wordCPolyX1_succ]
    cases hwt : w t
    · simpa using ih i
    · simp only [↓reduceIte, coeff_add]
      refine add_nonneg (coeff_mul_nonneg_of_nonneg coeff_X_add_one_nonneg ih i) ?_
      rw [coeff_X_pow]
      split_ifs <;> norm_num

lemma natDegree_wordCPolyX1_le (H : ℕ) (w : ℕ → Bool) : (wordCPolyX1 H w).natDegree ≤ H := by
  have hX1 : (X + 1 : ℤ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  induction H with
  | zero => simp [wordCPolyX1]
  | succ t ih =>
    rw [wordCPolyX1_succ]
    cases hwt : w t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have := natDegree_mul_le (p := (X + 1 : ℤ[X])) (q := wordCPolyX1 t w)
        omega
      · rw [natDegree_X_pow]
        omega

lemma natDegree_cycle_poly_le {A S : ℕ} (hAS : A ≤ S) :
    ((X + 1 : ℤ[X]) ^ A - X ^ S).natDegree ≤ S := by
  have hX1 : (X + 1 : ℤ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have := natDegree_pow_le (p := (X + 1 : ℤ[X])) (n := A)
    nlinarith
  · rw [natDegree_X_pow]

/-- Every low partial evaluation of `(X + 1)^A - X^S` at `2` is at least `-(2^S - 3^A)`. -/
lemma lowEvalTwo_cycle_poly_ge {A S : ℕ} (hAS : 3 ^ A < 2 ^ S) (m : ℕ) :
    -((2 : ℤ) ^ S - 3 ^ A) ≤ lowEvalTwo m ((X + 1) ^ A - X ^ S) := by
  have hD : (0 : ℤ) ≤ 2 ^ S - 3 ^ A := by
    have : (3 : ℤ) ^ A < 2 ^ S := by exact_mod_cast hAS
    linarith
  rcases Nat.lt_or_ge S m with hlt | hle
  · rw [lowEvalTwo_eq_eval (lt_of_le_of_lt
      (natDegree_cycle_poly_le (lt_of_three_pow_lt_two_pow hAS).le) hlt), eval_two_cycle_poly]
    linarith
  · refine le_trans (by linarith) (Finset.sum_nonneg fun j hj => ?_)
    have hj' : j ≠ S := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_sub, coeff_X_pow]
    simp only [hj', ↓reduceIte, sub_zero]
    exact mul_nonneg (coeff_X_add_one_pow_nonneg A j) (by positivity)

/-! ### 3. Barrier `B-35` -/

/-- **Carry positivity is automatic.** For every parity word with `3^A < 2^S`, every denominator
    `M` and every `B` with non-negative coefficients, every `C` solving
    `((X + 1)^A - X^S) * B + M * wordCPolyX1 S w = (2 - X) * C` has non-negative coefficients. -/
theorem poly_cone_carry_nonneg_of_identity (S : ℕ) (w : ℕ → Bool)
    (hAS : 3 ^ onesTotal S w < 2 ^ S) (M : ℕ) (B C : ℤ[X]) (hB : ∀ i, 0 ≤ B.coeff i)
    (h : ((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w =
      (2 - X) * C) :
    ∀ i, 0 ≤ C.coeff i := by
  intro i
  have hD : (0 : ℤ) ≤ 2 ^ S - 3 ^ onesTotal S w := by
    have : (3 : ℤ) ^ onesTotal S w < 2 ^ S := by exact_mod_cast hAS
    linarith
  have hev := two_sub_X_solution_eval _ _ B C h
  rw [eval_two_cycle_poly, eval_mul, eval_C, eval_two_wordCPolyX1] at hev
  have hlow := two_pow_mul_coeff_eq_lowEvalTwo _ C h i
  have hnn : 0 ≤ lowEvalTwo (i + 1)
      (((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w) := by
    rcases Nat.lt_or_ge S (i + 1) with hlt | hle
    · have h1 := lowEvalTwo_mul_ge _ _ (lowEvalTwo_cycle_poly_ge hAS) (i + 1) B hB
      have h2 : lowEvalTwo (i + 1) (wordCPolyX1 S w) = (wordC S w : ℤ) := by
        rw [lowEvalTwo_eq_eval (lt_of_le_of_lt (natDegree_wordCPolyX1_le S w) hlt),
          eval_two_wordCPolyX1]
      have h3 := mul_le_mul_of_nonneg_left (lowEvalTwo_le_eval hB (i + 1)) hD
      rw [lowEvalTwo_add, lowEvalTwo_C_mul, h2]
      nlinarith [h1, h3, hev]
    · refine Finset.sum_nonneg fun j hj => mul_nonneg ?_ (by positivity)
      have hj' : ¬ S ≤ j := by
        have := Finset.mem_range.mp hj
        omega
      rw [coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_X_pow_mul']
      simp only [hj', ↓reduceIte, sub_zero]
      exact add_nonneg (coeff_mul_nonneg_of_nonneg (coeff_X_add_one_pow_nonneg _) hB j)
        (mul_nonneg (Int.natCast_nonneg M) (coeff_wordCPolyX1_nonneg S w j))
  rw [← hlow] at hnn
  exact nonneg_of_mul_nonneg_right hnn (by positivity)

/-- **Existence form.** If `B ≥ 0` meets the evaluation constraint
    `M * wordC S w = (2^S - 3^A) * B(2)` then a carry quotient `C ≥ 0` exists. -/
theorem poly_cone_carry_nonneg (S : ℕ) (w : ℕ → Bool)
    (hAS : 3 ^ onesTotal S w < 2 ^ S) (M : ℕ) (B : ℤ[X]) (hB : ∀ i, 0 ≤ B.coeff i)
    (hM : (M : ℤ) * (wordC S w : ℤ) = ((2 : ℤ) ^ S - 3 ^ onesTotal S w) * B.eval 2) :
    ∃ C : ℤ[X], (∀ i, 0 ≤ C.coeff i) ∧
      ((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w =
        (2 - X) * C := by
  have hroot : IsRoot
      (((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w) 2 := by
    rw [IsRoot.def, eval_add, eval_mul, eval_mul, eval_two_cycle_poly, eval_C,
      eval_two_wordCPolyX1]
    linarith
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  have h2 : (Polynomial.C (2 : ℤ) : ℤ[X]) = 2 := rfl
  have hid : ((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w =
      (2 - X) * (-Q) := by
    rw [hQ, h2]
    ring
  exact ⟨-Q, poly_cone_carry_nonneg_of_identity S w hAS M B (-Q) hB hid, hid⟩

/-- **The cone relaxation admits every word.** For every word with `3^A < 2^S` there are `M ≥ 1`,
    `B` with digits `0 ≤ B.coeff i ≤ M` (so `B / M` has coefficients in `[0, 1]`) and `C ≥ 0`
    solving the identity. Witness: `B = wordC * X^wordC`, `M = (2^S - 3^A) * 2^wordC`. -/
theorem poly_cone_relaxation_admits_every_word (S : ℕ) (w : ℕ → Bool)
    (hAS : 3 ^ onesTotal S w < 2 ^ S) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ B C : ℤ[X],
      (∀ i, 0 ≤ B.coeff i ∧ B.coeff i ≤ (M : ℤ)) ∧ (∀ i, 0 ≤ C.coeff i) ∧
      ((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w =
        (2 - X) * C := by
  have hDpos : 1 ≤ 2 ^ S - 3 ^ onesTotal S w := Nat.sub_pos_of_lt hAS
  have hMpos : 1 ≤ (2 ^ S - 3 ^ onesTotal S w) * 2 ^ wordC S w :=
    Nat.mul_pos hDpos (by positivity)
  have hle : wordC S w ≤ (2 ^ S - 3 ^ onesTotal S w) * 2 ^ wordC S w :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ hDpos)
  have hBc : ∀ i, 0 ≤ (Polynomial.C (wordC S w : ℤ) * X ^ wordC S w : ℤ[X]).coeff i ∧
      (Polynomial.C (wordC S w : ℤ) * X ^ wordC S w : ℤ[X]).coeff i ≤
        (((2 ^ S - 3 ^ onesTotal S w) * 2 ^ wordC S w : ℕ) : ℤ) := by
    intro i
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast hle⟩
    · exact ⟨le_refl _, Int.natCast_nonneg _⟩
  obtain ⟨C, hC, hid⟩ := poly_cone_carry_nonneg S w hAS
    ((2 ^ S - 3 ^ onesTotal S w) * 2 ^ wordC S w)
    (Polynomial.C (wordC S w : ℤ) * X ^ wordC S w) (fun i => (hBc i).1) (by
      rw [eval_mul, eval_C, eval_pow, eval_X]
      push_cast [Nat.cast_sub hAS.le]
      ring)
  exact ⟨_, hMpos, _, C, hBc, hC, hid⟩

/-- **Perron-root evaluation adds nothing.** Any solution with `C ≥ 0` satisfies
    `M * W(ρ) = (2 - ρ) * C(ρ) ≥ 0` at every real root `ρ ∈ [0, 2]` of `(X + 1)^A - X^S`
    (in particular at the root in `(1, 2)` of `exists_perron_cycle_root_Ioo_one_two`). -/
theorem poly_cone_identity_eval_perron (A S M : ℕ) (B W C : ℤ[X]) (hC : ∀ i, 0 ≤ C.coeff i)
    (h : ((X + 1) ^ A - X ^ S) * B + Polynomial.C (M : ℤ) * W = (2 - X) * C)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) (hroot : (ρ + 1) ^ A = ρ ^ S) :
    (M : ℝ) * W.eval₂ (Int.castRingHom ℝ) ρ = (2 - ρ) * C.eval₂ (Int.castRingHom ℝ) ρ ∧
      0 ≤ C.eval₂ (Int.castRingHom ℝ) ρ ∧
      0 ≤ (2 - ρ) * C.eval₂ (Int.castRingHom ℝ) ρ := by
  have hCnn : 0 ≤ C.eval₂ (Int.castRingHom ℝ) ρ := by
    rw [eval₂_eq_sum_range]
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (pow_nonneg hρ0 j)
    rw [eq_intCast]
    exact_mod_cast hC j
  have he := congrArg (eval₂ (Int.castRingHom ℝ) ρ) h
  simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, eval₂_C,
    eval₂_ofNat, hroot, sub_self, zero_mul, zero_add] at he
  simp only [eq_intCast, Int.cast_natCast] at he
  exact ⟨he, hCnn, mul_nonneg (by linarith) hCnn⟩

/-- **The `X = -1` evaluation adds nothing:** it is the identity evaluated at `-1`. -/
theorem poly_cone_identity_eval_neg_one (A S M : ℕ) (B W C : ℤ[X])
    (h : ((X + 1) ^ A - X ^ S) * B + Polynomial.C (M : ℤ) * W = (2 - X) * C) :
    ((0 : ℤ) ^ A - (-1) ^ S) * B.eval (-1) + (M : ℤ) * W.eval (-1) = 3 * C.eval (-1) := by
  have he := congrArg (eval (-1)) h
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_ofNat] at he
  have h0 : ((-1 : ℤ) + 1) = 0 := by norm_num
  rw [h0] at he
  linarith

/-- **Barrier `B-35` (`poly_cone_positivity_blind_to_integrality`):** (1) carry positivity is
    automatic for every word with `3^A < 2^S`, every `M` and every `B ≥ 0`; (2) every such word
    has a solution with digits `B / M` in `[0, 1]` and `C ≥ 0`; (3) the ghost `5/7`
    (`ghostWord57`, `D = 7`, `wordC = 5`, `7 ∤ 5`) is admitted with `B = 5`, `M = 7`. -/
theorem poly_cone_positivity_blind_to_integrality :
    (∀ (S : ℕ) (w : ℕ → Bool), 3 ^ onesTotal S w < 2 ^ S →
      ∀ (M : ℕ) (B C : ℤ[X]), (∀ i, 0 ≤ B.coeff i) →
        ((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w =
          (2 - X) * C →
        ∀ i, 0 ≤ C.coeff i) ∧
    (∀ (S : ℕ) (w : ℕ → Bool), 3 ^ onesTotal S w < 2 ^ S →
      ∃ M : ℕ, 1 ≤ M ∧ ∃ B C : ℤ[X],
        (∀ i, 0 ≤ B.coeff i ∧ B.coeff i ≤ (M : ℤ)) ∧ (∀ i, 0 ≤ C.coeff i) ∧
        ((X + 1) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w =
          (2 - X) * C) ∧
    (¬ ((2 : ℤ) ^ 4 - 3 ^ 2) ∣ (wordC 4 ghostWord57 : ℤ)) ∧
    (∃ C : ℤ[X], (∀ i, 0 ≤ C.coeff i) ∧
      ((X + 1) ^ 2 - X ^ 4) * Polynomial.C 5 + Polynomial.C 7 * wordCPolyX1 4 ghostWord57 =
        (2 - X) * C) := by
  have hA : onesTotal 4 ghostWord57 = 2 := by decide
  have hC : wordC 4 ghostWord57 = 5 := by decide
  refine ⟨fun S w hAS M B C hB h => poly_cone_carry_nonneg_of_identity S w hAS M B C hB h,
    fun S w hAS => poly_cone_relaxation_admits_every_word S w hAS, ?_, ?_⟩
  · rw [hC]
    decide
  · have h := poly_cone_carry_nonneg 4 ghostWord57 (by rw [hA]; norm_num) 7 (Polynomial.C 5)
      (fun i => by rw [coeff_C]; split_ifs <;> norm_num) (by rw [hA, hC, eval_C]; norm_num)
    rw [hA] at h
    exact h

/-! ### 4. Non-vacuity -/

/-- Parity word with a single odd step at position `0`. -/
def singleOddWord : ℕ → Bool
  | k => k == 0

/-- Non-vacuity (ghost `5/7`, explicit certificate): `B = 5`, `M = 7`,
    `C = 6 + 15 X + 10 X^2 + 5 X^3` although `7 ∤ 5`. -/
example : (3 ^ onesTotal 4 ghostWord57 < 2 ^ 4) ∧ ¬ ((7 : ℤ) ∣ 5) ∧
    ((X + 1 : ℤ[X]) ^ 2 - X ^ 4) * Polynomial.C 5 + Polynomial.C 7 * wordCPolyX1 4 ghostWord57 =
      (2 - X) * (Polynomial.C 6 + Polynomial.C 15 * X + Polynomial.C 10 * X ^ 2 +
        Polynomial.C 5 * X ^ 3) := by
  have hA : onesTotal 4 ghostWord57 = 2 := by decide
  refine ⟨by rw [hA]; norm_num, by decide, ?_⟩
  have hW : wordCPolyX1 4 ghostWord57 = 2 * X + 1 := by
    change wordCPolyX1 (0 + 1 + 1 + 1 + 1) ghostWord57 = 2 * X + 1
    rw [wordCPolyX1_succ, wordCPolyX1_succ, wordCPolyX1_succ, wordCPolyX1_succ]
    simp [wordCPolyX1, ghostWord57]
    ring
  have h5 : (Polynomial.C 5 : ℤ[X]) = 5 := rfl
  have h7 : (Polynomial.C 7 : ℤ[X]) = 7 := rfl
  have h6 : (Polynomial.C 6 : ℤ[X]) = 6 := rfl
  have h15 : (Polynomial.C 15 : ℤ[X]) = 15 := rfl
  have h10 : (Polynomial.C 10 : ℤ[X]) = 10 := rfl
  rw [hW, h5, h7, h6, h15, h10]
  ring

/-- Non-vacuity above `2^27`: `S = 28`, one odd step, `D = 2^28 - 3 = 268435453 > 2^27`,
    `wordC = 1`. The ghost `x₀ = 1 / 268435453` has digit polynomial `B / M = 1 / 268435453` in
    `[0, 1]` and a non-negative carry quotient, although `268435453 ∤ 1`. -/
example : (2 ^ 27 < 2 ^ 28 - 3 ^ onesTotal 28 singleOddWord) ∧
    ¬ (((2 : ℤ) ^ 28 - 3 ^ onesTotal 28 singleOddWord) ∣ (wordC 28 singleOddWord : ℤ)) ∧
    ∃ C : ℤ[X], (∀ i, 0 ≤ C.coeff i) ∧
      ((X + 1) ^ 1 - X ^ 28) * 1 +
        Polynomial.C ((268435453 : ℕ) : ℤ) * wordCPolyX1 28 singleOddWord = (2 - X) * C := by
  have hA : onesTotal 28 singleOddWord = 1 := by decide
  have hC : wordC 28 singleOddWord = 1 := by decide
  refine ⟨by rw [hA]; norm_num, ?_, ?_⟩
  · rw [hA, hC]
    norm_num
  · have h := poly_cone_carry_nonneg 28 singleOddWord (by rw [hA]; norm_num) 268435453 1
      (fun i => by rw [coeff_one]; split_ifs <;> norm_num) (by rw [hA, hC, eval_one]; norm_num)
    rw [hA] at h
    exact h

/-- Non-vacuity (genuine cycle): the trivial cycle `1 → 2 → 1` (`trivialWord2`, `S = 2`, `M = 1`,
    `B = 1` with digits in `{0, 1}`) satisfies the hypotheses of the main theorem. -/
example : ∃ C : ℤ[X], (∀ i, 0 ≤ C.coeff i) ∧
    ((X + 1) ^ onesTotal 2 trivialWord2 - X ^ 2) * 1 +
      Polynomial.C ((1 : ℕ) : ℤ) * wordCPolyX1 2 trivialWord2 = (2 - X) * C := by
  have hA : onesTotal 2 trivialWord2 = 1 := by decide
  have hC : wordC 2 trivialWord2 = 1 := by decide
  exact poly_cone_carry_nonneg 2 trivialWord2 (by rw [hA]; norm_num) 1 1
    (fun i => by rw [coeff_one]; split_ifs <;> norm_num) (by rw [hA, hC, eval_one]; norm_num)

end CollatzSynthesis

#print axioms CollatzSynthesis.poly_cone_carry_nonneg_of_identity
#print axioms CollatzSynthesis.poly_cone_carry_nonneg
#print axioms CollatzSynthesis.poly_cone_relaxation_admits_every_word
#print axioms CollatzSynthesis.poly_cone_identity_eval_perron
#print axioms CollatzSynthesis.poly_cone_identity_eval_neg_one
#print axioms CollatzSynthesis.poly_cone_positivity_blind_to_integrality
