import CollatzAnalytic.EffectiveMultiTermSUnit
import CollatzAnalytic.GaloisCycleHeightBounds
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Wall 2: the all-roots Galois / resultant condition is the classical `D ∣ wordC` (Barrier `B-30`)

A closed Collatz cycle with parity word `w` (`S` steps, `A` odd steps) yields
`F * binPoly (x 0) + W = (2 - X) * C` with `F = (X + 1)^A - X^S`, `W = wordCPolyX1 S w`.
Evaluating at **every** root `ζ` of `F` gives `(2 - ζ) * C(ζ) = W(ζ)`, and multiplying over all
roots gives `Res(F, 2 - X) * Res(F, C) = Res(F, W)`, i.e. `D ∣ Res(F, W)` with `D = 2^S - 3^A`.

This file proves that none of this sees more than the classical integer divisibility:

1. `two_sub_X_ideal_iff`: for arbitrary `F W : ℤ[X]`,
   `(∃ P C, F * P + W = (2 - X) * C) ↔ F.eval 2 ∣ W.eval 2`.
2. `galois_ideal_iff_dvd_eval`, `galois_ideal_iff_dvd_wordC`,
   `quotient_two_sub_X_dvd_iff_dvd_wordC`: for the cycle polynomial the all-roots condition
   (solvability in `ℤ[X]`, equivalently `(2 - X) ∣ W` in `ℤ[X] / (F)`) is `2^S - 3^A ∣ wordC S w`.
3. `dvd_resultant_of_dvd_eval`, `cycle_resultant_dvd_of_dvd_wordC`: `D ∣ wordC → D ∣ Res(F, W)`;
   the resultant divisibility is a *consequence* of the classical condition (strictly weaker: see
   `simulations/discovery/galois_resultant_lab.py`), so it can never exclude an additional word.
4. Barrier `B-30` (`all_roots_galois_divisibility_is_classical`) with exact witnesses: the ghost
   `5/7` fails the Galois condition exactly because `7 ∤ 5`, while the negative-integer cycle
   through `-17` and the doubled trivial cycle both satisfy it.

Any genuine gain must therefore come from the coefficient constraints (`binPoly` has `{0,1}`
coefficients, the carry polynomial is non-negative), not from using more Galois roots.
-/

namespace CollatzAnalytic.GaloisResultantDivisibility

open Polynomial
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.EffectiveMultiTermSUnit

/-! ### 1. The `(2 - X)` ideal condition is evaluation at `2` -/

/-- **`two_sub_X_ideal_iff`:** solvability of `F * P + W = (2 - X) * C` in `ℤ[X]` is exactly the
    integer divisibility `F(2) ∣ W(2)` (`ℤ[X] / (2 - X) ≅ ℤ` via `X ↦ 2`). -/
theorem two_sub_X_ideal_iff (F W : Polynomial ℤ) :
    (∃ P C : Polynomial ℤ, F * P + W = (2 - X) * C) ↔ F.eval 2 ∣ W.eval 2 := by
  constructor
  · rintro ⟨P, C, h⟩
    have h2 := congrArg (eval 2) h
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_ofNat, sub_self, zero_mul] at h2
    exact ⟨-P.eval 2, by linear_combination h2⟩
  · rintro ⟨k, hk⟩
    obtain ⟨QF, hQF⟩ := X_sub_C_dvd_sub_C_eval (a := (2 : ℤ)) (p := F)
    obtain ⟨QW, hQW⟩ := X_sub_C_dvd_sub_C_eval (a := (2 : ℤ)) (p := W)
    refine ⟨-C k, C k * QF - QW, ?_⟩
    have hC : (C (W.eval 2) : Polynomial ℤ) = C (F.eval 2) * C k := by rw [hk, C_mul]
    have h2 : (C (2 : ℤ) : Polynomial ℤ) = 2 := rfl
    rw [h2] at hQF hQW
    linear_combination (-(C k)) * hQF + hQW + hC

/-- Every solution has `P(2) * F(2) = -W(2)`: the solution set is `{P | P(2) = wordC / D}`. -/
theorem two_sub_X_solution_eval (F W P C : Polynomial ℤ) (h : F * P + W = (2 - X) * C) :
    F.eval 2 * P.eval 2 + W.eval 2 = 0 := by
  have h2 := congrArg (eval 2) h
  simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_ofNat, sub_self, zero_mul] using h2

/-! ### 2. Specialisation to the cycle polynomial `(X + 1)^A - X^S` -/

lemma eval_two_cycle_poly (A S : ℕ) :
    ((X + 1 : Polynomial ℤ) ^ A - X ^ S).eval 2 = (3 : ℤ) ^ A - 2 ^ S := by
  simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one]
  norm_num

@[simp]
theorem eval_two_wordCPolyX1 (H : ℕ) (w : ℕ → Bool) :
    (wordCPolyX1 H w).eval 2 = (wordC H w : ℤ) := by
  induction H with
  | zero => simp [wordCPolyX1, wordC]
  | succ t ih =>
    rw [wordCPolyX1_succ, wordC_succ]
    cases hwt : w t
    · simp [ih]
    · simp only [↓reduceIte, eval_add, eval_mul, eval_X, eval_one, eval_pow, ih]
      push_cast
      ring

/-- All-roots Galois condition for an arbitrary numerator `W` (no hypothesis on `A`, `S`). -/
theorem galois_ideal_iff_dvd_eval (A S : ℕ) (W : Polynomial ℤ) :
    (∃ P C : Polynomial ℤ, ((X + 1) ^ A - X ^ S) * P + W = (2 - X) * C) ↔
      ((2 : ℤ) ^ S - 3 ^ A) ∣ W.eval 2 := by
  have hneg : (3 : ℤ) ^ A - 2 ^ S = -((2 : ℤ) ^ S - 3 ^ A) := by ring
  rw [two_sub_X_ideal_iff, eval_two_cycle_poly, hneg, neg_dvd]

/-- All-roots Galois condition for the Collatz word numerator `wordCPolyX1 S w`. -/
theorem galois_ideal_iff_dvd_wordC (A S : ℕ) (w : ℕ → Bool) :
    (∃ P C : Polynomial ℤ, ((X + 1) ^ A - X ^ S) * P + wordCPolyX1 S w = (2 - X) * C) ↔
      ((2 : ℤ) ^ S - 3 ^ A) ∣ (wordC S w : ℤ) := by
  rw [galois_ideal_iff_dvd_eval, eval_two_wordCPolyX1]

/-- The same condition phrased in the Galois algebra `ℤ[X] / (F)` ("`(2 - ζ) ∣ W(ζ)` at all roots
    of `F` simultaneously"). -/
theorem quotient_two_sub_X_dvd_iff (F W : Polynomial ℤ) :
    (Ideal.Quotient.mk (Ideal.span {F}) (2 - X) ∣ Ideal.Quotient.mk (Ideal.span {F}) W) ↔
      F.eval 2 ∣ W.eval 2 := by
  rw [← two_sub_X_ideal_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨C, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc
    obtain ⟨Q, hQ⟩ := hc
    exact ⟨-Q, C, by linear_combination hQ⟩
  · rintro ⟨P, C, h⟩
    refine ⟨Ideal.Quotient.mk _ C, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-P, by linear_combination h⟩

theorem quotient_two_sub_X_dvd_iff_dvd_wordC (A S : ℕ) (w : ℕ → Bool) :
    (Ideal.Quotient.mk (Ideal.span {((X + 1) ^ A - X ^ S : Polynomial ℤ)}) (2 - X) ∣
        Ideal.Quotient.mk (Ideal.span {((X + 1) ^ A - X ^ S : Polynomial ℤ)}) (wordCPolyX1 S w)) ↔
      ((2 : ℤ) ^ S - 3 ^ A) ∣ (wordC S w : ℤ) := by
  have hneg : (3 : ℤ) ^ A - 2 ^ S = -((2 : ℤ) ^ S - 3 ^ A) := by ring
  rw [quotient_two_sub_X_dvd_iff, eval_two_cycle_poly, eval_two_wordCPolyX1, hneg, neg_dvd]

/-! ### 3. Resultant divisibility is a consequence of the classical condition -/

/-- If `d` divides both `F(2)` and `W(2)` then `d ∣ Res(F, W)` (Bezout form of the resultant). -/
theorem dvd_resultant_of_dvd_eval (F W : Polynomial ℤ) (d : ℤ)
    (hdeg : F.natDegree ≠ 0 ∨ W.natDegree ≠ 0) (hF : d ∣ F.eval 2) (hW : d ∣ W.eval 2) :
    d ∣ resultant F W := by
  obtain ⟨p, q, -, -, h⟩ :=
    exists_mul_add_mul_eq_C_resultant F W le_rfl le_rfl hdeg
  have h2 := congrArg (eval 2) h
  simp only [eval_add, eval_mul, eval_C] at h2
  rw [← h2]
  exact dvd_add (Dvd.dvd.mul_right hF _) (Dvd.dvd.mul_right hW _)

lemma lt_of_three_pow_lt_two_pow {A S : ℕ} (h : 3 ^ A < 2 ^ S) : A < S := by
  by_contra hcon
  have h1 : 2 ^ S ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hcon)
  have h2 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by norm_num) A
  omega

lemma cycle_poly_natDegree {A S : ℕ} (h : A < S) :
    ((X + 1 : Polynomial ℤ) ^ A - X ^ S).natDegree = S := by
  have h1 : ((X + 1 : Polynomial ℤ) ^ A).natDegree = A := by
    have : (X + 1 : Polynomial ℤ) = X + C 1 := by simp
    rw [this, natDegree_pow, natDegree_X_add_C, mul_one]
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [h1, natDegree_X_pow]; exact h),
    natDegree_X_pow]

/-- **Resultant corollary:** the all-roots Galois condition implies `D ∣ Res(F, W)`. The lab
    `galois_resultant_lab.py` shows the converse fails, so this is strictly weaker than `D ∣ wordC`. -/
theorem cycle_resultant_dvd_of_galois_ideal {A S : ℕ} (hAS : 3 ^ A < 2 ^ S) (W : Polynomial ℤ)
    (h : ∃ P C : Polynomial ℤ, ((X + 1) ^ A - X ^ S) * P + W = (2 - X) * C) :
    ((2 : ℤ) ^ S - 3 ^ A) ∣ resultant ((X + 1 : Polynomial ℤ) ^ A - X ^ S) W := by
  have hlt := lt_of_three_pow_lt_two_pow hAS
  refine dvd_resultant_of_dvd_eval _ W _ (Or.inl ?_) ?_ ((galois_ideal_iff_dvd_eval A S W).mp h)
  · rw [cycle_poly_natDegree hlt]
    omega
  · rw [eval_two_cycle_poly]
    exact ⟨-1, by ring⟩

theorem cycle_resultant_dvd_of_dvd_wordC {A S : ℕ} (hAS : 3 ^ A < 2 ^ S) (w : ℕ → Bool)
    (h : ((2 : ℤ) ^ S - 3 ^ A) ∣ (wordC S w : ℤ)) :
    ((2 : ℤ) ^ S - 3 ^ A) ∣
      resultant ((X + 1 : Polynomial ℤ) ^ A - X ^ S) (wordCPolyX1 S w) :=
  cycle_resultant_dvd_of_galois_ideal hAS _ ((galois_ideal_iff_dvd_wordC A S w).mpr h)

/-! ### 4. Barrier `B-30` and exact witnesses -/

/-- Parity word `10 10` of the doubled trivial cycle `1 → 2 → 1 → 2 → 1` (`S = 4`, `A = 2`). -/
def trivialWord2 : ℕ → Bool
  | k => k % 2 == 0

/-- Parity word `11110111000` of the negative-integer cycle through `-17` (`S = 11`, `A = 7`). -/
def negWord17 : ℕ → Bool
  | k => (k % 11 < 4) || ((4 < k % 11) && (k % 11 < 8))

theorem wordC_trivialWord2 : onesTotal 4 trivialWord2 = 2 ∧ wordC 4 trivialWord2 = 7 := by
  decide

theorem wordC_negWord17 : wordC 11 negWord17 = 2363 := by
  decide

/-- **Barrier `B-30` (`all_roots_galois_divisibility_is_classical`):** for every `S`, `A` and
    parity word `w` (in particular whenever `3^A < 2^S`), the all-roots Galois condition
    "there are `P C : ℤ[X]` with `((X+1)^A - X^S) * P + wordCPolyX1 S w = (2 - X) * C`"
    (equivalently `(2 - ζ) ∣ W(ζ)` simultaneously at all roots, i.e. in `ℤ[X] / (F)`) holds
    **iff** the classical `2^S - 3^A ∣ wordC S w`. Hence products over all Galois roots, norms and
    resultants of this identity carry no information beyond integer divisibility. Witnesses:
    the `ℤ[1/6]` ghost `5/7` (`ghostWord57`) fails it exactly because `7 ∤ 5`; the doubled trivial
    cycle (`3^2 < 2^4`, `D = 7 ∣ 7`) and the negative-integer cycle through `-17`
    (`D = 2^11 - 3^7 = -139`, `wordC = 17 * 139`) both satisfy it, so the condition cannot separate
    `ℕ`-cycles from negative-integer cycles. -/
theorem all_roots_galois_divisibility_is_classical :
    (∀ (S A : ℕ) (w : ℕ → Bool),
      (∃ P C : Polynomial ℤ, ((X + 1) ^ A - X ^ S) * P + wordCPolyX1 S w = (2 - X) * C) ↔
        ((2 : ℤ) ^ S - 3 ^ A) ∣ (wordC S w : ℤ)) ∧
    (∀ (S A : ℕ) (w : ℕ → Bool), 3 ^ A < 2 ^ S →
      ((2 : ℤ) ^ S - 3 ^ A) ∣ (wordC S w : ℤ) →
        ((2 : ℤ) ^ S - 3 ^ A) ∣
          resultant ((X + 1 : Polynomial ℤ) ^ A - X ^ S) (wordCPolyX1 S w)) ∧
    (¬ ∃ P C : Polynomial ℤ,
      ((X + 1) ^ 2 - X ^ 4) * P + wordCPolyX1 4 ghostWord57 = (2 - X) * C) ∧
    (∃ P C : Polynomial ℤ,
      ((X + 1) ^ 2 - X ^ 4) * P + wordCPolyX1 4 trivialWord2 = (2 - X) * C) ∧
    (∃ P C : Polynomial ℤ,
      ((X + 1) ^ 7 - X ^ 11) * P + wordCPolyX1 11 negWord17 = (2 - X) * C) := by
  refine ⟨fun S A w => galois_ideal_iff_dvd_wordC A S w,
    fun S A w hAS h => cycle_resultant_dvd_of_dvd_wordC hAS w h, ?_, ?_, ?_⟩
  · rw [galois_ideal_iff_dvd_wordC]
    have hC : wordC 4 ghostWord57 = 5 := by decide
    rw [hC]
    decide
  · rw [galois_ideal_iff_dvd_wordC, wordC_trivialWord2.2]
    decide
  · rw [galois_ideal_iff_dvd_wordC, wordC_negWord17]
    exact ⟨-17, by norm_num⟩

/-! ### 5. Non-vacuity -/

/-- Non-vacuity (trivial cycle `1 → 2 → 1`, `S = 2`, `A = 1`, `D = 1`): the Galois condition holds
    with the explicit solution `P = 1 = binPoly 1`, `C = X + 1` (non-negative coefficients). -/
example : (3 ^ 1 < 2 ^ 2) ∧
    ((X + 1 : Polynomial ℤ) ^ 1 - X ^ 2) * 1 + wordCPolyX1 2 trivialWord2 = (2 - X) * (X + 1) := by
  refine ⟨by norm_num, ?_⟩
  have hW : wordCPolyX1 2 trivialWord2 = 1 := by
    change wordCPolyX1 (0 + 1 + 1) trivialWord2 = 1
    rw [wordCPolyX1_succ, wordCPolyX1_succ]
    simp [wordCPolyX1, trivialWord2]
  rw [hW]
  ring

/-- Non-vacuity above `2^27`: at `(A, S) = (17, 27)` (`3^17 < 2^27 = 134217728`,
    `D = 5077565`) the equivalence is a genuine two-sided constraint: `W = C 5077565` satisfies the
    Galois condition and `W = 1` does not. -/
example : (3 ^ 17 < 2 ^ 27) ∧
    (∃ P C : Polynomial ℤ, ((X + 1) ^ 17 - X ^ 27) * P + Polynomial.C 5077565 = (2 - X) * C) ∧
    (¬ ∃ P C : Polynomial ℤ, ((X + 1) ^ 17 - X ^ 27) * P + 1 = (2 - X) * C) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [galois_ideal_iff_dvd_eval, eval_C]
    norm_num
  · rw [galois_ideal_iff_dvd_eval, eval_one]
    norm_num

end CollatzAnalytic.GaloisResultantDivisibility
