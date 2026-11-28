import CollatzLean.EisensteinUnitaryScattering
import CollatzSynthesis.Stage4ConditionalClosure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Phase 58 (Frontier 1B): Unit-Circle Spectral Norm Scattering & Mahler/Bit-Reversal Barrier (`B-19`)

Lifts `CollatzLean.EisensteinUnitaryScattering` onto the full unit circle `{z ∈ ℂ | ‖z‖ = 1}`:

1. **Unitary Carry-Transfer Norm Identity (`syracuseStep_binPolyComplex_unitary_norm`):**
   Evaluating `binPoly n` on `|z| = 1` satisfies
   `‖P_{S(n)}(z)‖ = ‖(z + 1) * P_n(z) + 1 - (2 - z) * C_n(z)‖`, eliminating `z^{v₂(3n+1)}` in norm.
2. **Polynomial-Digit Bridge & Unit-Circle Bit-Reversal Symmetry (`binPolyComplex_bitRevSeed_norm_eq`):**
   Since `z * evalDigitsComplex z ds.reverse = z ^ ds.length * star (evalDigitsComplex z ds)`
   whenever `‖z‖ = 1` (`z * star z = 1`), and `binDigits (syracuseStep (bitRevSeed k)) =
   (binDigits (bitRevSeed k)).reverse`, every `bitRevSeed k` preserves `‖P_n(z)‖` pointwise at
   ALL `z ∈ ℂ` on the unit circle simultaneously!
3. **Barrier `B-19` (`no_unit_circle_modulus_lyapunov_above_threshold`):**
   No functional of the unit-circle Fourier modulus `g n + Ψ (fun z => ‖P_n(z)‖)` (`StrictMono g`,
   any `Ψ` depending only on `‖P_n(·)‖|_{S¹}`—including every `L^p(S¹)` norm, Mahler measure, and
   spectral radius) can decrease in 1 Syracuse step above any threshold `M`.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean

noncomputable section

/-- Complex evaluation `P_n(z)` of the canonical Breuil–Kisin binary polynomial `binPoly n`. -/
def binPolyComplex (z : ℂ) (n : ℕ) : ℂ :=
  Polynomial.eval₂ (Int.castRingHom ℂ) z (binPoly n)

/-- Complex evaluation `C_n(z)` of the total Breuil–Kisin carry polynomial `bkCarryPoly n`. -/
def bkCarryComplex (z : ℂ) (n : ℕ) : ℂ :=
  Polynomial.eval₂ (Int.castRingHom ℂ) z (bkCarryPoly n)

/-- **Unitary Carry-Transfer Norm Identity:**
    for every `z : ℂ` with `‖z‖ = 1` and every `n : ℕ`,
    `‖P_{S(n)}(z)‖ = ‖(z + 1) * P_n(z) + 1 - (2 - z) * C_n(z)‖`. -/
theorem syracuseStep_binPolyComplex_unitary_norm {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖binPolyComplex z (syracuseStep n)‖ =
      ‖(z + 1) * binPolyComplex z n + 1 - (2 - z) * bkCarryComplex z n‖ := by
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) z) (syracuseStep_binPoly_eisenstein n)
  simp only [bkOddRaw, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat] at h
  change (z + 1) * binPolyComplex z n + 1 - z ^ syracuseVal n * binPolyComplex z (syracuseStep n) =
      (2 - z) * bkCarryComplex z n at h
  have heq : z ^ syracuseVal n * binPolyComplex z (syracuseStep n) =
      (z + 1) * binPolyComplex z n + 1 - (2 - z) * bkCarryComplex z n := by
    linear_combination -h
  have hnorm := congrArg norm heq
  simpa [norm_mul, norm_pow, hz] using hnorm

/-- Evaluate an LSB-first digit list as a polynomial in `z : ℂ`. -/
def evalDigitsComplex (z : ℂ) : List ℕ → ℂ
  | [] => 0
  | d :: ds => (d : ℂ) + z * evalDigitsComplex z ds

private lemma evalDigitsComplex_append (z : ℂ) (xs ys : List ℕ) :
    evalDigitsComplex z (xs ++ ys) =
      evalDigitsComplex z xs + z ^ xs.length * evalDigitsComplex z ys := by
  induction xs with
  | nil => simp [evalDigitsComplex]
  | cons x xs ih =>
    simp only [List.cons_append, evalDigitsComplex, List.length_cons, pow_succ', ih]
    ring

theorem binPolyComplex_eq_evalDigitsComplex (z : ℂ) (n : ℕ) :
    binPolyComplex z n = evalDigitsComplex z (binDigits n) := by
  refine Nat.strongRecOn (motive := fun x => binPolyComplex z x = evalDigitsComplex z (binDigits x)) n ?_
  intro x ih
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [binPolyComplex, binDigits_zero, evalDigitsComplex]
  · unfold binPolyComplex
    rw [binPoly_step hx, binDigits_step hx, evalDigitsComplex,
      Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    simp only [eq_intCast, Int.cast_natCast]
    exact congrArg (((x % 2 : ℕ) : ℂ) + z * ·) (ih (x / 2) (by omega))

private lemma unit_circle_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  have h1 : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  have h2 : z * star z = (Complex.normSq z : ℂ) := by
    simpa [RCLike.star_def] using Complex.mul_conj z
  rw [h2, h1, Complex.ofReal_one]

private lemma z_mul_evalDigitsComplex_reverse {z : ℂ} (hz : ‖z‖ = 1) (ds : List ℕ) :
    z * evalDigitsComplex z ds.reverse =
      z ^ ds.length * star (evalDigitsComplex z ds) := by
  have hunit := unit_circle_mul_conj hz
  induction ds with
  | nil => simp [evalDigitsComplex]
  | cons d ds ih =>
    simp only [List.reverse_cons, evalDigitsComplex_append, evalDigitsComplex,
      List.length_reverse, List.length_cons, mul_zero, add_zero, mul_add]
    rw [ih]
    simp only [star_add, star_mul', star_natCast]
    calc
      z ^ ds.length * star (evalDigitsComplex z ds) + z * (z ^ ds.length * (d : ℂ))
          = z ^ ds.length * (z * star z) * star (evalDigitsComplex z ds) +
              z ^ ds.length * z * (d : ℂ) := by
            rw [hunit]
            ring
      _ = z ^ (ds.length + 1) * ((d : ℂ) + star z * star (evalDigitsComplex z ds)) := by
            rw [pow_succ']
            ring

theorem evalDigitsComplex_reverse_norm {z : ℂ} (hz : ‖z‖ = 1) (ds : List ℕ) :
    ‖evalDigitsComplex z ds.reverse‖ = ‖evalDigitsComplex z ds‖ := by
  have h := congrArg norm (z_mul_evalDigitsComplex_reverse hz ds)
  simpa [norm_mul, norm_pow, hz] using h

/-- **Exact Unit-Circle Spectral Modulus Invariance on `bitRevSeed k`:**
    for ALL `k : ℕ` and ALL `z : ℂ` with `‖z‖ = 1`,
    `‖P_{S(bitRevSeed k)}(z)‖ = ‖P_{bitRevSeed k}(z)‖`. -/
theorem binPolyComplex_bitRevSeed_norm_eq (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖binPolyComplex z (syracuseStep (bitRevSeed k))‖ = ‖binPolyComplex z (bitRevSeed k)‖ := by
  rw [binPolyComplex_eq_evalDigitsComplex, binPolyComplex_eq_evalDigitsComplex,
    binDigits_syracuseStep_bitRevSeed k, evalDigitsComplex_reverse_norm hz]

/-- **Barrier `B-19` (Unit-Circle Spectral-Modulus / Mahler Measure Lyapunov Wall):**
    for **every** threshold `M : ℕ`, **every** strictly monotone `g : ℕ → ℝ`, and **every**
    functional `Ψ : (ℂ → ℝ) → ℝ` depending only on unit-circle values (`∀ z, ‖z‖ = 1 → f₁ z = f₂ z →
    Ψ f₁ = Ψ f₂` — including all `L^p(S¹)` norms, sup norms, and Mahler measures), there exists
    an odd integer `n > M` (`bitRevSeed M`) where `g n + Ψ (‖P_n(·)‖) < g (S(n)) + Ψ (‖P_{S(n)}(·)‖)`. -/
theorem no_unit_circle_modulus_lyapunov_above_threshold (M : ℕ) (g : ℕ → ℝ) (hg : StrictMono g)
    (Ψ : (ℂ → ℝ) → ℝ)
    (hunit : ∀ f₁ f₂ : ℂ → ℝ, (∀ z : ℂ, ‖z‖ = 1 → f₁ z = f₂ z) → Ψ f₁ = Ψ f₂) :
    ∃ n : ℕ, M < n ∧ n % 2 = 1 ∧
      g n + Ψ (fun z => ‖binPolyComplex z n‖) <
        g (syracuseStep n) + Ψ (fun z => ‖binPolyComplex z (syracuseStep n)‖) := by
  let n := bitRevSeed M
  have hgt : M < n := lt_bitRevSeed M
  have hodd : n % 2 = 1 := bitRevSeed_odd M
  have hrise : n < syracuseStep n := bitRevSeed_lt_syracuse M
  have hpsi : Ψ (fun z => ‖binPolyComplex z (syracuseStep n)‖) = Ψ (fun z => ‖binPolyComplex z n‖) :=
    hunit _ _ (fun _ hz => binPolyComplex_bitRevSeed_norm_eq M hz)
  have hg_lt : g n < g (syracuseStep n) := hg hrise
  refine ⟨n, hgt, hodd, ?_⟩
  linarith

/-- Explicit Non-Vacuity Witness for `B-19`: `bitRevSeed 6 = 2,362,232,011 > 2^27` jumps to
    `3,543,348,017` while preserving `‖P_n(z)‖` everywhere on the unit circle `‖z‖ = 1`. -/
example : 134217728 < bitRevSeed 6 ∧ bitRevSeed 6 % 2 = 1 ∧
    bitRevSeed 6 < syracuseStep (bitRevSeed 6) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖binPolyComplex z (syracuseStep (bitRevSeed 6))‖ = ‖binPolyComplex z (bitRevSeed 6)‖ := by
  refine ⟨bitRevSeed_six_gt_134m, bitRevSeed_odd 6, bitRevSeed_lt_syracuse 6,
    fun _ hz => binPolyComplex_bitRevSeed_norm_eq 6 hz⟩

end

end CollatzSynthesis
