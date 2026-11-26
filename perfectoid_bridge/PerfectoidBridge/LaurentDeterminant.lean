import PerfectoidBridge.SiegelLemmaInt
import CollatzLean.CircuitTelescoping
import CollatzLean.SuperConvergentOctillion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Michel Laurent Interpolation Determinant Foundation Toward `EffectiveLaurent23`

This module connects Track 1's Thue–Siegel integer pigeonhole & determinant integrality
(`PerfectoidBridge.SiegelLemmaInt`) to `CollatzLean.EffectiveLaurent23` and the downstream
cycle-exclusion theorems in `CollatzLean`:

1. **Two-logarithm linear form (`linearForm23 A S`)**:
   `Λ(A, S) = S * log 2 - A * log 3`, with `exp (Λ(A, S)) = 2^S / 3^A`, positivity for
   `3^A < 2^S`, and the exact convexity upper bound `Λ(A, S) ≤ (2^S - 3^A) / 3^A`.
2. **Laurent integer interpolation matrix (`laurentMatrix`)**:
   the `L × L` integer matrix with entries `C(u * A + v * S, r) * 3^(t * u) * 2^(t * v)`,
   together with Liouville's determinant gap `1 ≤ |det (M : ℝ)|` when `M.det ≠ 0` and an
   explicit `2 × 2` non-vanishing witness `det = -1`.
3. **End-to-end conditional closure (`LaurentDeterminantCertificate`)**:
   proving `laurent_certificate_implies_effectiveLaurent23`,
   `laurent_certificate_closes_eighteen_circuit_cycles` (`1 ≤ m ≤ 18`), and
   `laurent_certificate_implies_all_m_finiteness` (all `m ≥ 1`).
-/

namespace PerfectoidBridge

open CollatzLean

noncomputable section

/-- Two-logarithm linear form `Λ(A, S) = S * log 2 - A * log 3` over `ℝ`. -/
def linearForm23 (A S : ℕ) : ℝ :=
  (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3

/-- Exact exponential identity `exp (Λ(A, S)) = 2^S / 3^A`. -/
theorem exp_linearForm23_eq_ratio (A S : ℕ) :
    Real.exp (linearForm23 A S) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
  unfold linearForm23
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num)]

/-- Positivity of the two-logarithm linear form whenever `3^A < 2^S`. -/
theorem linearForm23_pos {A S : ℕ} (hratio : 3 ^ A < 2 ^ S) :
    0 < linearForm23 A S := by
  have hreal : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hratio
  have hone : (1 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ A :=
    (one_lt_div (by positivity)).mpr hreal
  rw [← exp_linearForm23_eq_ratio A S, Real.one_lt_exp_iff] at hone
  exact hone

/-- Convexity inequality `Λ(A, S) ≤ (2^S - 3^A) / 3^A` from `x + 1 ≤ exp x`. -/
theorem linearForm23_le_rel_gap {A S : ℕ} (hratio : 3 ^ A < 2 ^ S) :
    linearForm23 A S ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) / (3 : ℝ) ^ A := by
  have hexp := Real.add_one_le_exp (linearForm23 A S)
  rw [exp_linearForm23_eq_ratio] at hexp
  have hsub : linearForm23 A S ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ A - 1 := by linarith
  have h3 : (3 : ℝ) ^ A ≠ 0 := by positivity
  have hcast : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
    rw [Nat.cast_sub (Nat.le_of_lt hratio)]
    push_cast
    rfl
  calc
    linearForm23 A S ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ A - 1 := hsub
    _ = ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A := by
        rw [sub_div, div_self h3]
    _ = ((2 ^ S - 3 ^ A : ℕ) : ℝ) / (3 : ℝ) ^ A := by
        rw [hcast]

/-- Michel Laurent's integer binomial-exponential interpolation matrix for `log 2` and `log 3`:
for row index `rows i = (r, t)` and column index `cols j = (u, v)`, entry `(i, j)` is
`C(u * A + v * S, r) * 3^(t * u) * 2^(t * v)`. -/
def laurentMatrix (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) : Matrix (Fin L) (Fin L) ℤ :=
  Matrix.of fun i j =>
    let r := (rows i).1
    let t := (rows i).2
    let u := (cols j).1
    let v := (cols j).2
    (Nat.choose (u * A + v * S) r : ℤ) * (3 : ℤ) ^ (t * u) * (2 : ℤ) ^ (t * v)

/-- Liouville integrality gap for Laurent's interpolation matrix: any non-singular `laurentMatrix`
satisfies `1 ≤ |det (M : ℝ)|`. -/
theorem laurentMatrix_real_det_ge_one_of_ne_zero (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ)
    (hne : (laurentMatrix A S L rows cols).det ≠ 0) :
    (1 : ℝ) ≤ |((laurentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)).det| :=
  (int_det_abs_ge_one_of_ne_zero (laurentMatrix A S L rows cols) hne).2

/-- Explicit `2 × 2` non-vanishing witness for Laurent's interpolation matrix at rows
`[(0, 0), (0, 1)]` and columns `[(1, 0), (0, 1)]`, whose determinant is `-1`. -/
theorem laurentMatrix_two_by_two_det_eq_neg_one (A S : ℕ) :
    (laurentMatrix A S 2 (![(0, 0), (0, 1)]) (![(1, 0), (0, 1)])).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [laurentMatrix]

/-- Non-vanishing corollary for the explicit `2 × 2` Laurent interpolation determinant. -/
theorem laurentMatrix_two_by_two_det_ne_zero (A S : ℕ) :
    (laurentMatrix A S 2 (![(0, 0), (0, 1)]) (![(1, 0), (0, 1)])).det ≠ 0 := by
  rw [laurentMatrix_two_by_two_det_eq_neg_one]
  decide

/-- Certificate interface encapsulating the non-vanishing and analytic determinant upper bound
step of Laurent's two-logarithm interpolation proof for `(log 2, log 3)`. -/
def LaurentDeterminantCertificate : Prop :=
  ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S →
    ∃ (L : ℕ) (rows cols : Fin L → ℕ × ℕ),
      (laurentMatrix A S L rows cols).det ≠ 0 ∧
        |((laurentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)).det| ≤
          (2 : ℝ) ^ (30 * (bitLen A) ^ 2) * linearForm23 A S

/-- Any analytic lower bound `(1 : ℝ) ≤ 2^(30 * (bitLen A)^2) * Λ(A, S)` for `11801 ≤ A`
and `3^A < 2^S` immediately implies `CollatzLean.EffectiveLaurent23`. -/
theorem linearForm_lower_bound_implies_effectiveLaurent23
    (hlb : ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S →
      (1 : ℝ) ≤ (2 : ℝ) ^ (30 * (bitLen A) ^ 2) * linearForm23 A S) :
    EffectiveLaurent23 := by
  intro A S hA hratio
  have h1 := hlb A S hA hratio
  have h2 := linearForm23_le_rel_gap hratio
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (30 * (bitLen A) ^ 2) := by positivity
  have hmul : (1 : ℝ) ≤ (2 : ℝ) ^ (30 * (bitLen A) ^ 2) *
      (((2 ^ S - 3 ^ A : ℕ) : ℝ) / (3 : ℝ) ^ A) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 hpow_nonneg)
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have hmul' : (1 : ℝ) ≤ (((2 ^ S - 3 ^ A : ℕ) : ℝ) *
      (2 : ℝ) ^ (30 * (bitLen A) ^ 2)) / (3 : ℝ) ^ A := by
    calc
      (1 : ℝ) ≤ (2 : ℝ) ^ (30 * (bitLen A) ^ 2) *
          (((2 ^ S - 3 ^ A : ℕ) : ℝ) / (3 : ℝ) ^ A) := hmul
      _ = (((2 ^ S - 3 ^ A : ℕ) : ℝ) * (2 : ℝ) ^ (30 * (bitLen A) ^ 2)) / (3 : ℝ) ^ A := by
          ring
  have hreal : (3 : ℝ) ^ A ≤
      ((2 ^ S - 3 ^ A : ℕ) : ℝ) * (2 : ℝ) ^ (30 * (bitLen A) ^ 2) := by
    have := (le_div_iff₀ h3_pos).mp hmul'
    simpa using this
  exact_mod_cast hreal

/-- Supplying `LaurentDeterminantCertificate` unconditionally proves `EffectiveLaurent23`. -/
theorem laurent_certificate_implies_effectiveLaurent23
    (hcert : LaurentDeterminantCertificate) : EffectiveLaurent23 := by
  apply linearForm_lower_bound_implies_effectiveLaurent23
  intro A S hA hratio
  obtain ⟨L, rows, cols, hne, hdet_ub⟩ := hcert A S hA hratio
  exact le_trans (laurentMatrix_real_det_ge_one_of_ne_zero A S L rows cols hne) hdet_ub

/-- Bridge from `LaurentDeterminantCertificate` to unconditional exclusion of all nontrivial
`1 ≤ m ≤ 18`-circuit Collatz cycles via `SuperConvergentOctillion`. -/
theorem laurent_certificate_closes_eighteen_circuit_cycles
    (hcert : LaurentDeterminantCertificate) :
    ∀ (cs : List (ℕ × ℕ)) (n : ℕ),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  laurent_implies_no_nontrivial_le_eighteen_circuits
    (laurent_certificate_implies_effectiveLaurent23 hcert)

/-- Bridge from `LaurentDeterminantCertificate` to unconditional finiteness bounds on odd
steps, total steps, and starting integer `x₀` for every `m ≥ 1`-circuit nontrivial cycle. -/
theorem laurent_certificate_implies_all_m_finiteness
    (hcert : LaurentDeterminantCertificate)
    (cs : List (ℕ × ℕ)) (x₀ : ℕ)
    (hne : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs < 2 ^ (2 * cs.length + 32) ∧
    totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 32) ∧
    x₀ < 2 ^ (2 ^ cs.length * (2 * cs.length + 33 + 30 * (2 * cs.length + 33) ^ 2)) :=
  laurent_implies_finiteness_for_every_m
    (laurent_certificate_implies_effectiveLaurent23 hcert) cs x₀ hne hx₀ hv hcyc hnontriv

end

end PerfectoidBridge
