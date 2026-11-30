/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.EffectiveMultiTermSUnit

/-!
# Stab #2 Helper: Exact `X = 1` Evaluation of `wordCPolyX1` (`KummerWordCPolyEvalOne`)

Proves the unconditional Kummer carry polynomial evaluation formula for arbitrary parity words:
1. **`wordCPolyX1_eval_one`:**
   `(wordCPolyX1 S w).eval 1 = (2 : ℤ) ^ onesTotal S w - 1` for all `S : ℕ`, `w : ℕ → Bool`.
2. **`kummer_eval_one_divisibility`:**
   Whenever `((X + 1)^A - X^S) * B + M * wordCPolyX1 S w = (2 - X) * C` with `A = onesTotal S w`,
   we obtain `(2^A - 1) ∣ C.eval 1` explicitly via `C.eval 1 = ((2 : ℤ)^A - 1) * (B.eval 1 + M)`.
-/

namespace CollatzAnalytic.KummerWordCPolyEvalOne

open Polynomial
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.EffectiveMultiTermSUnit

/-- Exact Kummer `X = 1` evaluation of `wordCPolyX1 S w`: `(wordCPolyX1 S w).eval 1 = 2^A - 1`. -/
theorem wordCPolyX1_eval_one (S : ℕ) (w : ℕ → Bool) :
    (wordCPolyX1 S w).eval 1 = (2 : ℤ) ^ onesTotal S w - 1 := by
  induction S with
  | zero =>
    simp [wordCPolyX1, onesTotal]
  | succ t ih =>
    rw [wordCPolyX1_succ, onesTotal_succ]
    cases hwt : w t
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih
    · simp only [↓reduceIte, eval_add, eval_mul, eval_X, eval_one, eval_pow]
      rw [ih, pow_succ']
      ring

/-- Generalized Kummer carry divisibility: every `(2 - X)` polynomial carry quotient `C`
satisfies `C.eval 1 = (2^A - 1) * (B.eval 1 + M)`. -/
theorem kummer_eval_one_divisibility (S M : ℕ) (w : ℕ → Bool) (B C : ℤ[X])
    (h : ((X + 1 : ℤ[X]) ^ onesTotal S w - X ^ S) * B + Polynomial.C (M : ℤ) * wordCPolyX1 S w =
      (2 - X) * C) :
    C.eval 1 = ((2 : ℤ) ^ onesTotal S w - 1) * (B.eval 1 + (M : ℤ)) := by
  have he := congrArg (eval 1) h
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, eval_ofNat] at he
  rw [wordCPolyX1_eval_one, one_pow S] at he
  have h11 : (1 : ℤ) + 1 = 2 := by norm_num
  rw [h11] at he
  linarith

/-- Non-vacuity (`> 2^27`) & 5-foil contrast:
checks `wordCPolyX1_eval_one` on `ghostWord28` (`D = 2^28 - 9 > 2^27, A = 2`),
`3n-1` at `5` (`A = 2`), `5n+1` (`D = 899`), and `3n+13` (`D = 13`). -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    (wordCPolyX1 28 (fun k => decide (k % 28 < 2))).eval 1 = (2 : ℤ) ^ 2 - 1 ∧
    (wordCPolyX1 3 (fun k => decide (k % 3 < 2))).eval 1 = 3 ∧
    (2 ^ 10 - 5 ^ 3 = 899) ∧
    (2 ^ 8 - 3 ^ 5 = 13) := by
  refine ⟨by norm_num, ?_, ?_, by decide, by decide⟩
  · have h : onesTotal 28 (fun k => decide (k % 28 < 2)) = 2 := by decide
    rw [wordCPolyX1_eval_one, h]
  · have h : onesTotal 3 (fun k => decide (k % 3 < 2)) = 2 := by decide
    rw [wordCPolyX1_eval_one, h]
    norm_num

end CollatzAnalytic.KummerWordCPolyEvalOne

#print axioms CollatzAnalytic.KummerWordCPolyEvalOne.wordCPolyX1_eval_one
#print axioms CollatzAnalytic.KummerWordCPolyEvalOne.kummer_eval_one_divisibility
