import CollatzSynthesis.LaurentDeterminant

/-!
# Stage 6A: Laurent Analytic Determinant Factorization, Irrationality, & Perturbation Bound

Advances Track 1 (`CollatzSynthesis.SiegelLemmaInt` & `CollatzSynthesis.LaurentDeterminant`) toward
proving `EffectiveLaurent23`:

1. **Multiplicative Independence & Node Injectivity:**
   Proves `two_pow_eq_three_pow_iff`, `zpow_two_mul_zpow_three_eq_one_iff`, non-vanishing
   `linearForm23_ne_zero`, and coprime grid node injectivity `laurent_node_injective_of_coprime`.
2. **Certificate Equivalence & Small-Determinant Contradiction Principle:**
   Establishes `laurentDeterminantCertificate_iff_linearForm_lower_bound` and
   `LaurentSmallDetContradiction`, reducing `EffectiveLaurent23` and `m ≤ 18` cycle exclusion to
   exhibiting any non-singular `laurentMatrix` with real determinant `< 1` whenever `Λ(A, S)` violates
   the conjectured lower bound.
3. **Confluent Exponential-Polynomial Factorization of `laurentMatrix` & `laurentConfluentMatrix`:**
   Decomposes every entry of `laurentMatrix` (and its single-node confluent counterpart
   `laurentConfluentMatrix`) into the `Λ`-free confluent matrix multiplied by
   `exp (t * v * linearForm23 A S / S)` (`laurentMatrix_entry_eq_ideal_mul_exp`,
   `laurentConfluentMatrix_entry_eq_ideal_mul_exp`).
4. **Leibniz Determinant Perturbation Triangle Bound:**
   Proves `exp_sub_one_bounds`, `finset_prod_sub_prod_le`, `det_sub_det_le_of_entry_perturbation`,
   `laurentMatrix_det_triangle_split`, and `laurentConfluentMatrix_det_triangle_split`.
-/

namespace CollatzSynthesis

open scoped BigOperators
open CollatzLean

noncomputable section

/-! ### 1. Multiplicative Independence of `2` and `3` & Node Injectivity -/

private theorem three_pow_mod_two_la (v : ℕ) : 3 ^ v % 2 = 1 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [Nat.pow_succ]
    omega

/-- Multiplicative independence of `2` and `3` over `ℕ`: `2^u = 3^v` iff `u = 0 ∧ v = 0`. -/
theorem two_pow_eq_three_pow_iff (u v : ℕ) : 2 ^ u = 3 ^ v ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [Nat.pow_zero] at heq
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · exact ⟨rfl, rfl⟩
      · have hsp : v = (v - 1) + 1 := by omega
        have h3ge : 3 ≤ 3 ^ v := by
          rw [hsp, Nat.pow_succ]
          have hp : 1 ≤ 3 ^ (v - 1) := Nat.one_le_pow _ _ (by decide)
          omega
        omega
    · exfalso
      have hsp : u = (u - 1) + 1 := by omega
      have h2ev : 2 ^ u % 2 = 0 := by
        rw [hsp, Nat.pow_succ]
        omega
      have h3odd := three_pow_mod_two_la v
      omega
  · rintro ⟨rfl, rfl⟩
    decide

/-- Multiplicative independence of `2` and `3` over `ℚˣ`:
    `(2 : ℚ)^u * (3 : ℚ)^v = 1` iff `u = 0 ∧ v = 0`. -/
theorem zpow_two_mul_zpow_three_eq_one_iff (u v : ℤ) :
    (2 : ℚ) ^ u * (3 : ℚ) ^ v = 1 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    rcases Int.eq_nat_or_neg u with ⟨a, rfl | rfl⟩ <;>
      rcases Int.eq_nat_or_neg v with ⟨b, rfl | rfl⟩
    · have hnat : 2 ^ a * 3 ^ b = 1 := by exact_mod_cast h
      have h2_ge : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      have h3_ge : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ a = 1 := by nlinarith
      have h3 : 3 ^ b = 1 := by nlinarith
      have ha : a = 0 := ((two_pow_eq_three_pow_iff a 0).mp (by simpa using h2)).1
      have hb : b = 0 := ((two_pow_eq_three_pow_iff 0 b).mp (by simpa using h3.symm)).2
      simp [ha, hb]
    · have h3 : (3 : ℚ) ^ b ≠ 0 := by positivity
      simp only [zpow_natCast, zpow_neg, mul_inv_eq_one₀ h3] at h
      have hnat : 2 ^ a = 3 ^ b := by exact_mod_cast h
      have hab := (two_pow_eq_three_pow_iff a b).mp hnat
      simp [hab.1, hab.2]
    · have h2 : (2 : ℚ) ^ a ≠ 0 := by positivity
      simp only [zpow_neg, zpow_natCast, inv_mul_eq_one₀ h2] at h
      have hnat : 2 ^ a = 3 ^ b := by exact_mod_cast h
      have hab := (two_pow_eq_three_pow_iff a b).mp hnat
      simp [hab.1, hab.2]
    · simp only [zpow_neg, zpow_natCast, ← mul_inv, inv_eq_one] at h
      have hnat : 2 ^ a * 3 ^ b = 1 := by exact_mod_cast h
      have h2_ge : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      have h3_ge : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ a = 1 := by nlinarith
      have h3 : 3 ^ b = 1 := by nlinarith
      have ha : a = 0 := ((two_pow_eq_three_pow_iff a 0).mp (by simpa using h2)).1
      have hb : b = 0 := ((two_pow_eq_three_pow_iff 0 b).mp (by simpa using h3.symm)).2
      simp [ha, hb]
  · rintro ⟨rfl, rfl⟩
    simp

/-- Irrationality of `log 2 / log 3`: for every `A ≥ 1` and `S : ℕ`, `S * log 2 - A * log 3 ≠ 0`. -/
theorem linearForm23_ne_zero {A S : ℕ} (hA : 1 ≤ A) : linearForm23 A S ≠ 0 := by
  intro hz
  have hexp := congrArg Real.exp hz
  rw [exp_linearForm23_eq_ratio, Real.exp_zero, div_eq_one_iff_eq (by positivity)] at hexp
  have hnat : 2 ^ S = 3 ^ A := by exact_mod_cast hexp
  have h0 := (two_pow_eq_three_pow_iff S A).mp hnat
  omega

private theorem laurent_node_inj_ordered {A S u₁ v₁ u₂ v₂ : ℕ}
    (hA : 1 ≤ A) (hv₂ : v₂ < A) (hcop : Nat.Coprime A S) (hle : v₁ ≤ v₂)
    (hnode : u₁ * A + v₁ * S = u₂ * A + v₂ * S) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hvS : v₁ * S ≤ v₂ * S := Nat.mul_le_mul_right S hle
  have huA : u₂ * A ≤ u₁ * A := by omega
  have hdiff : (u₁ - u₂) * A = (v₂ - v₁) * S := by
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have hdvd_mul : A ∣ S * (v₂ - v₁) := ⟨u₁ - u₂, by linarith⟩
  have hdvd : A ∣ v₂ - v₁ := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hv_eq : v₁ = v₂ := by
    by_contra hne
    have hpos : 0 < v₂ - v₁ := Nat.pos_of_ne_zero (by omega)
    have hleA : A ≤ v₂ - v₁ := Nat.le_of_dvd hpos hdvd
    omega
  subst hv_eq
  have hu_eq : u₁ = u₂ := Nat.mul_right_cancel hA (by omega)
  exact ⟨hu_eq, rfl⟩

/-- Coprime interpolation node injectivity: when `gcd(A, S) = 1` and `v₁, v₂ < A`,
    `u₁ * A + v₁ * S = u₂ * A + v₂ * S` implies `(u₁, v₁) = (u₂, v₂)`. -/
theorem laurent_node_injective_of_coprime {A S u₁ v₁ u₂ v₂ : ℕ}
    (hA : 1 ≤ A) (hv₁ : v₁ < A) (hv₂ : v₂ < A) (hcop : Nat.Coprime A S)
    (hnode : u₁ * A + v₁ * S = u₂ * A + v₂ * S) : u₁ = u₂ ∧ v₁ = v₂ := by
  rcases Nat.le_total v₁ v₂ with hle | hle
  · exact laurent_node_inj_ordered hA hv₂ hcop hle hnode
  · have hsym := laurent_node_inj_ordered hA hv₁ hcop hle hnode.symm
    exact ⟨hsym.1.symm, hsym.2.symm⟩

/-! ### 2. Certificate Equivalence & Laurent Small-Determinant Contradiction Principle -/

/-- Exact equivalence between `LaurentDeterminantCertificate` and the target lower bound
    `(1 : ℝ) ≤ 2 ^ (30 * (bitLen A) ^ 2) * linearForm23 A S`. -/
theorem laurentDeterminantCertificate_iff_linearForm_lower_bound :
    LaurentDeterminantCertificate ↔
      ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S →
        (1 : ℝ) ≤ (2 : ℝ) ^ (30 * (bitLen A) ^ 2) * linearForm23 A S := by
  constructor
  · intro hcert A S hA hratio
    obtain ⟨L, rows, cols, hne, hub⟩ := hcert A S hA hratio
    exact le_trans (laurentMatrix_real_det_ge_one_of_ne_zero A S L rows cols hne) hub
  · intro hlb A S hA hratio
    refine ⟨2, ![(0, 0), (0, 1)], ![(1, 0), (0, 1)], laurentMatrix_two_by_two_det_ne_zero A S, ?_⟩
    let D := laurentMatrix A S 2 ![(0, 0), (0, 1)] ![(1, 0), (0, 1)]
    have hmap : (Int.castRingHom ℝ).mapMatrix D = D.map (Int.cast : ℤ → ℝ) := by
      ext i j
      rfl
    have hdet_cast : ((D.map (Int.cast : ℤ → ℝ)).det) = (D.det : ℝ) := by
      rw [← hmap, ← RingHom.map_det]
      rfl
    have hdet1 : |((D.map (Int.cast : ℤ → ℝ)).det)| = 1 := by
      rw [hdet_cast, laurentMatrix_two_by_two_det_eq_neg_one]
      norm_num
    rw [hdet1]
    exact hlb A S hA hratio

/-- Contradiction principle matching Laurent's proof strategy: to certify `EffectiveLaurent23`,
    it suffices whenever `2 ^ (30 * (bitLen A) ^ 2) * Λ(A, S) < 1` to exhibit a non-singular
    `laurentMatrix` whose real determinant has absolute value strictly `< 1`. -/
def LaurentSmallDetContradiction : Prop :=
  ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S →
    (2 : ℝ) ^ (30 * (bitLen A) ^ 2) * linearForm23 A S < 1 →
    ∃ (L : ℕ) (rows cols : Fin L → ℕ × ℕ),
      (laurentMatrix A S L rows cols).det ≠ 0 ∧
      |((laurentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)).det| < 1

theorem laurent_small_det_implies_certificate
    (h : LaurentSmallDetContradiction) : LaurentDeterminantCertificate := by
  rw [laurentDeterminantCertificate_iff_linearForm_lower_bound]
  intro A S hA hratio
  by_contra hlt
  push Not at hlt
  obtain ⟨L, rows, cols, hne, hdet_lt⟩ := h A S hA hratio hlt
  have hdet_ge := laurentMatrix_real_det_ge_one_of_ne_zero A S L rows cols hne
  linarith

theorem laurent_small_det_implies_effectiveLaurent23
    (h : LaurentSmallDetContradiction) : EffectiveLaurent23 :=
  laurent_certificate_implies_effectiveLaurent23 (laurent_small_det_implies_certificate h)

theorem laurent_small_det_closes_eighteen_circuit_cycles
    (h : LaurentSmallDetContradiction) :
    ∀ (cs : List (ℕ × ℕ)) (n : ℕ),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  laurent_certificate_closes_eighteen_circuit_cycles (laurent_small_det_implies_certificate h)

/-! ### 3. Confluent Exponential-Polynomial Factorization of `laurentMatrix` -/

theorem pos_S_of_lt_pow {A S : ℕ} (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S) : 1 ≤ S := by
  rcases Nat.eq_zero_or_pos S with rfl | hpos
  · have h3 : 3 ≤ 3 ^ A := by
      have hsp : A = (A - 1) + 1 := by omega
      rw [hsp, Nat.pow_succ]
      have hp : 1 ≤ 3 ^ (A - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    simp at hratio
  · exact hpos

/-- Polynomial node `X_poly = u * A + v * S` used in `laurentMatrix`. -/
def laurentPolyNode (A S : ℕ) (uv : ℕ × ℕ) : ℕ :=
  uv.1 * A + uv.2 * S

/-- Exponential / dual node `Y_exp = u * S + v * A` matching `S * log 2 ≈ A * log 3`. -/
def laurentExpNode (A S : ℕ) (uv : ℕ × ℕ) : ℕ :=
  uv.1 * S + uv.2 * A

/-- Ideal (`Λ`-free) confluent interpolation entry `C(X_poly, r) * exp ((t * Y_exp) * log 3 / S)`. -/
def laurentIdealEntry (S r t X_poly Y_exp : ℕ) : ℝ :=
  (Nat.choose X_poly r : ℝ) * Real.exp (((t * Y_exp : ℕ) : ℝ) * Real.log 3 / (S : ℝ))

/-- Ideal (`Λ`-free) matrix approximating `laurentMatrix A S L rows cols`. -/
def laurentIdealMatrix (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j =>
    laurentIdealEntry S (rows i).1 (rows i).2
      (laurentPolyNode A S (cols j)) (laurentExpNode A S (cols j))

/-- Single-node confluent Laurent interpolation matrix over `ℤ`: both binomial polynomial
    `C(u * S + v * A, r)` and exponential `3^(t * u) * 2^(t * v)` share `Y_exp = u * S + v * A`. -/
def laurentConfluentMatrix (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) : Matrix (Fin L) (Fin L) ℤ :=
  Matrix.of fun i j =>
    let r := (rows i).1
    let t := (rows i).2
    let u := (cols j).1
    let v := (cols j).2
    (Nat.choose (u * S + v * A) r : ℤ) * (3 : ℤ) ^ (t * u) * (2 : ℤ) ^ (t * v)

/-- Ideal (`Λ`-free) single-node confluent matrix approximating `laurentConfluentMatrix`. -/
def laurentConfluentIdealMatrix (A S L : ℕ) (rows cols : Fin L → ℕ × ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j =>
    let Y := laurentExpNode A S (cols j)
    laurentIdealEntry S (rows i).1 (rows i).2 Y Y

/-- Single-node small-determinant contradiction implies `LaurentDeterminantCertificate`. -/
theorem laurent_confluent_small_det_implies_certificate
    (h : ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S →
      (2 : ℝ) ^ (30 * (bitLen A) ^ 2) * linearForm23 A S < 1 →
      ∃ (L : ℕ) (rows cols : Fin L → ℕ × ℕ),
        (laurentConfluentMatrix A S L rows cols).det ≠ 0 ∧
        |((laurentConfluentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)).det| < 1) :
    LaurentDeterminantCertificate := by
  rw [laurentDeterminantCertificate_iff_linearForm_lower_bound]
  intro A S hA hratio
  by_contra hlt
  push Not at hlt
  obtain ⟨L, rows, cols, hne, hdet_lt⟩ := h A S hA hratio hlt
  have hdet_ge := (int_det_abs_ge_one_of_ne_zero (laurentConfluentMatrix A S L rows cols) hne).2
  linarith

/-- Exact logarithmic exponent split:
    `(t * u) * log 3 + (t * v) * log 2 = (t * (u * S + v * A)) * log 3 / S + (t * v) * Λ(A, S) / S`. -/
theorem laurent_node_log_identity {S : ℕ} (hS : 1 ≤ S) (A t u v : ℕ) :
    ((t * u : ℕ) : ℝ) * Real.log 3 + ((t * v : ℕ) : ℝ) * Real.log 2 =
      ((t * (u * S + v * A) : ℕ) : ℝ) * Real.log 3 / (S : ℝ) +
        ((t * v : ℕ) : ℝ) * linearForm23 A S / (S : ℝ) := by
  unfold linearForm23
  have hS0 : (S : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Exact entrywise multiplicative factorization of `laurentMatrix` around `laurentIdealMatrix`:
    `laurentMatrix i j = laurentIdealMatrix i j * exp (t_i * v_j * Λ(A, S) / S)`. -/
theorem laurentMatrix_entry_eq_ideal_mul_exp {S : ℕ} (hS : 1 ≤ S) (A L : ℕ)
    (rows cols : Fin L → ℕ × ℕ) (i j : Fin L) :
    ((laurentMatrix A S L rows cols i j : ℤ) : ℝ) =
      laurentIdealMatrix A S L rows cols i j *
        Real.exp ((((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) := by
  unfold laurentMatrix laurentIdealMatrix laurentIdealEntry laurentPolyNode laurentExpNode
  dsimp only [Matrix.of_apply]
  set r := (rows i).1
  set t := (rows i).2
  set u := (cols j).1
  set v := (cols j).2
  have h3 : (3 : ℝ) ^ (t * u) = Real.exp (((t * u : ℕ) : ℝ) * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h2 : (2 : ℝ) ^ (t * v) = Real.exp (((t * v : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp_eq :
      ((t * u : ℕ) : ℝ) * Real.log 3 + ((t * v : ℕ) : ℝ) * Real.log 2 =
        ((t * (u * S + v * A) : ℕ) : ℝ) * Real.log 3 / (S : ℝ) +
          ((t * v : ℕ) : ℝ) * linearForm23 A S / (S : ℝ) :=
    laurent_node_log_identity hS A t u v
  have hexp_mul :
      Real.exp (((t * u : ℕ) : ℝ) * Real.log 3) * Real.exp (((t * v : ℕ) : ℝ) * Real.log 2) =
        Real.exp (((t * (u * S + v * A) : ℕ) : ℝ) * Real.log 3 / (S : ℝ)) *
          Real.exp (((t * v : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, hexp_eq]
  push_cast
  rw [h3, h2, mul_assoc (Nat.choose (u * A + v * S) r : ℝ), hexp_mul, mul_assoc]
  simp only [Nat.cast_mul, Nat.cast_add]

/-- Exact entrywise multiplicative factorization of `laurentConfluentMatrix` around
    `laurentConfluentIdealMatrix`. -/
theorem laurentConfluentMatrix_entry_eq_ideal_mul_exp {S : ℕ} (hS : 1 ≤ S) (A L : ℕ)
    (rows cols : Fin L → ℕ × ℕ) (i j : Fin L) :
    ((laurentConfluentMatrix A S L rows cols i j : ℤ) : ℝ) =
      laurentConfluentIdealMatrix A S L rows cols i j *
        Real.exp ((((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) := by
  unfold laurentConfluentMatrix laurentConfluentIdealMatrix laurentIdealEntry laurentExpNode
  dsimp only [Matrix.of_apply]
  set r := (rows i).1
  set t := (rows i).2
  set u := (cols j).1
  set v := (cols j).2
  have h3 : (3 : ℝ) ^ (t * u) = Real.exp (((t * u : ℕ) : ℝ) * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h2 : (2 : ℝ) ^ (t * v) = Real.exp (((t * v : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp_eq :
      ((t * u : ℕ) : ℝ) * Real.log 3 + ((t * v : ℕ) : ℝ) * Real.log 2 =
        ((t * (u * S + v * A) : ℕ) : ℝ) * Real.log 3 / (S : ℝ) +
          ((t * v : ℕ) : ℝ) * linearForm23 A S / (S : ℝ) :=
    laurent_node_log_identity hS A t u v
  have hexp_mul :
      Real.exp (((t * u : ℕ) : ℝ) * Real.log 3) * Real.exp (((t * v : ℕ) : ℝ) * Real.log 2) =
        Real.exp (((t * (u * S + v * A) : ℕ) : ℝ) * Real.log 3 / (S : ℝ)) *
          Real.exp (((t * v : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, hexp_eq]
  push_cast
  rw [h3, h2, mul_assoc (Nat.choose (u * S + v * A) r : ℝ), hexp_mul, mul_assoc]
  simp only [Nat.cast_mul, Nat.cast_add]

/-! ### 4. Entrywise Convexity & Leibniz Determinant Perturbation Triangle Bound -/

/-- Quantitative exponential-to-linear gap on `[0, ∞)`: `0 ≤ exp x - 1 ≤ x * exp x`. -/
theorem exp_sub_one_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ x * Real.exp x := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  have hexp_mul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [add_mul, one_mul, hexp_mul] at h1
  linarith

/-- Entrywise comparison between `laurentIdealMatrix` and `laurentMatrix` when `3^A < 2^S`. -/
theorem laurentMatrix_entry_sub_ideal_bounds {A S : ℕ} (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S)
    (L : ℕ) (rows cols : Fin L → ℕ × ℕ) (i j : Fin L) :
    0 ≤ laurentIdealMatrix A S L rows cols i j ∧
    laurentIdealMatrix A S L rows cols i j ≤ ((laurentMatrix A S L rows cols i j : ℤ) : ℝ) ∧
    ((laurentMatrix A S L rows cols i j : ℤ) : ℝ) - laurentIdealMatrix A S L rows cols i j ≤
      ((((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) *
        ((laurentMatrix A S L rows cols i j : ℤ) : ℝ) := by
  have hS : 1 ≤ S := pos_S_of_lt_pow hA hratio
  set x : ℝ := (((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)
  have hlam : 0 < linearForm23 A S := linearForm23_pos hratio
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hQ_nn : 0 ≤ laurentIdealMatrix A S L rows cols i j := by
    unfold laurentIdealMatrix laurentIdealEntry
    dsimp only [Matrix.of_apply]
    positivity
  have hexp := exp_sub_one_bounds hx
  have hfac := laurentMatrix_entry_eq_ideal_mul_exp hS A L rows cols i j
  change ((laurentMatrix A S L rows cols i j : ℤ) : ℝ) =
    laurentIdealMatrix A S L rows cols i j * Real.exp x at hfac
  refine ⟨hQ_nn, ?_, ?_⟩
  · rw [hfac]
    exact le_mul_of_one_le_right hQ_nn (by linarith [hexp.1])
  · rw [hfac]
    have hstep1 :
        laurentIdealMatrix A S L rows cols i j * (Real.exp x - 1) ≤
          laurentIdealMatrix A S L rows cols i j * (x * Real.exp x) :=
      mul_le_mul_of_nonneg_left hexp.2 hQ_nn
    linarith

/-- Entrywise comparison between `laurentConfluentIdealMatrix` and `laurentConfluentMatrix`. -/
theorem laurentConfluentMatrix_entry_sub_ideal_bounds {A S : ℕ} (hA : 1 ≤ A)
    (hratio : 3 ^ A < 2 ^ S) (L : ℕ) (rows cols : Fin L → ℕ × ℕ) (i j : Fin L) :
    0 ≤ laurentConfluentIdealMatrix A S L rows cols i j ∧
    laurentConfluentIdealMatrix A S L rows cols i j ≤
      ((laurentConfluentMatrix A S L rows cols i j : ℤ) : ℝ) ∧
    ((laurentConfluentMatrix A S L rows cols i j : ℤ) : ℝ) -
        laurentConfluentIdealMatrix A S L rows cols i j ≤
      ((((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) *
        ((laurentConfluentMatrix A S L rows cols i j : ℤ) : ℝ) := by
  have hS : 1 ≤ S := pos_S_of_lt_pow hA hratio
  set x : ℝ := (((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)
  have hlam : 0 < linearForm23 A S := linearForm23_pos hratio
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hQ_nn : 0 ≤ laurentConfluentIdealMatrix A S L rows cols i j := by
    unfold laurentConfluentIdealMatrix laurentIdealEntry
    dsimp only [Matrix.of_apply]
    positivity
  have hexp := exp_sub_one_bounds hx
  have hfac := laurentConfluentMatrix_entry_eq_ideal_mul_exp hS A L rows cols i j
  change ((laurentConfluentMatrix A S L rows cols i j : ℤ) : ℝ) =
    laurentConfluentIdealMatrix A S L rows cols i j * Real.exp x at hfac
  refine ⟨hQ_nn, ?_, ?_⟩
  · rw [hfac]
    exact le_mul_of_one_le_right hQ_nn (by linarith [hexp.1])
  · rw [hfac]
    have hstep1 :
        laurentConfluentIdealMatrix A S L rows cols i j * (Real.exp x - 1) ≤
          laurentConfluentIdealMatrix A S L rows cols i j * (x * Real.exp x) :=
      mul_le_mul_of_nonneg_left hexp.2 hQ_nn
    linarith

private theorem finset_prod_le_pow_la {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B) :
    0 ≤ ∏ i ∈ s, f i ∧ (∏ i ∈ s, f i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_nn, ih_le⟩ := ih hfs
    obtain ⟨ha_nn, ha_le⟩ := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact ⟨mul_nonneg ha_nn ih_nn, mul_le_mul ha_le ih_le ih_nn hB⟩

/-- Telescoping finite-product perturbation bound: if `0 ≤ g i ≤ f i ≤ B` and `f i - g i ≤ δ * B`
    for all `i ∈ s`, then `0 ≤ ∏ f - ∏ g ≤ |s| * δ * B^|s|`. -/
theorem finset_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hfg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ B ∧ f i - g i ≤ δ * B) :
    0 ≤ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∧
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ≤ (s.card : ℝ) * δ * B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfg_s : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ B ∧ f i - g i ≤ δ * B :=
      fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_nn, ih_le⟩ := ih hfg_s
    obtain ⟨hga_nn, hga_le, hfa_le, hsub_a⟩ := hfg a (Finset.mem_insert_self a s)
    obtain ⟨hprod_f_nn, hprod_f_le⟩ :=
      finset_prod_le_pow_la s f B hB fun i hi => ⟨le_trans (hfg_s i hi).1 (hfg_s i hi).2.1, (hfg_s i hi).2.2.1⟩
    have hsplit :
        (∏ i ∈ insert a s, f i) - (∏ i ∈ insert a s, g i) =
          (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      ring
    have hterm1_nn : 0 ≤ (f a - g a) * (∏ i ∈ s, f i) :=
      mul_nonneg (by linarith) hprod_f_nn
    have hterm2_nn : 0 ≤ g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) :=
      mul_nonneg hga_nn ih_nn
    have hterm1_le : (f a - g a) * (∏ i ∈ s, f i) ≤ (δ * B) * B ^ s.card :=
      mul_le_mul hsub_a hprod_f_le hprod_f_nn (mul_nonneg hδ hB)
    have hga_le_B : g a ≤ B := le_trans hga_le hfa_le
    have hterm2_le : g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) ≤
        B * ((s.card : ℝ) * δ * B ^ s.card) :=
      mul_le_mul hga_le_B ih_le ih_nn hB
    rw [hsplit]
    refine ⟨add_nonneg hterm1_nn hterm2_nn, ?_⟩
    simp only [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, pow_succ]
    linarith

/-- Leibniz determinant perturbation bound: for two `L × L` matrices satisfying
    `0 ≤ Q i j ≤ P i j ≤ B` and `P i j - Q i j ≤ δ * B`,
    `|P.det - Q.det| ≤ L! * L * δ * B^L`. -/
theorem det_sub_det_le_of_entry_perturbation {L : ℕ} (P Q : Matrix (Fin L) (Fin L) ℝ)
    (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hPQ : ∀ i j, 0 ≤ Q i j ∧ Q i j ≤ P i j ∧ P i j ≤ B ∧ P i j - Q i j ≤ δ * B) :
    |P.det - Q.det| ≤ (Nat.factorial L : ℝ) * (L : ℝ) * δ * B ^ L := by
  have hdet_sub :
      P.det - Q.det =
        ∑ σ : Equiv.Perm (Fin L),
          Equiv.Perm.sign σ • ((∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i)) := by
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_sub]
  rw [hdet_sub]
  have htri :
      |∑ σ : Equiv.Perm (Fin L),
          Equiv.Perm.sign σ • ((∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i))| ≤
        ∑ σ : Equiv.Perm (Fin L),
          |Equiv.Perm.sign σ • ((∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i))| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm :
      ∀ σ : Equiv.Perm (Fin L),
        |Equiv.Perm.sign σ • ((∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i))| ≤
          (L : ℝ) * δ * B ^ L := by
    intro σ
    have hprod := finset_prod_sub_prod_le (Finset.univ : Finset (Fin L))
      (fun i => P (σ i) i) (fun i => Q (σ i) i) B δ hB hδ (fun i _ => hPQ (σ i) i)
    have hsign_abs :
        |Equiv.Perm.sign σ • ((∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i))| =
          |(∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i)| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
      · simp
      · simp only [Units.neg_smul, one_smul, neg_sub]
        exact abs_sub_comm _ _
    rw [hsign_abs, abs_of_nonneg hprod.1]
    simpa [Finset.card_univ, Fintype.card_fin] using hprod.2
  have hsum :
      ∑ _σ : Equiv.Perm (Fin L), ((L : ℝ) * δ * B ^ L) =
        (Nat.factorial L : ℝ) * (L : ℝ) * δ * B ^ L := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc
    |∑ σ : Equiv.Perm (Fin L),
        Equiv.Perm.sign σ • ((∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i))|
        ≤ ∑ σ : Equiv.Perm (Fin L),
            |Equiv.Perm.sign σ • ((∏ i : Fin L, P (σ i) i) - (∏ i : Fin L, Q (σ i) i))| := htri
    _ ≤ ∑ _σ : Equiv.Perm (Fin L), ((L : ℝ) * δ * B ^ L) :=
          Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial L : ℝ) * (L : ℝ) * δ * B ^ L := hsum

/-- Master Stage 6A Triangle Bound on `|det (laurentMatrix)|`:
    splits the exact integer matrix determinant into the `Λ`-free ideal matrix determinant plus
    an explicit `L! * L * (T * V * Λ(A, S) / S) * B^L` perturbation remainder. -/
theorem laurentMatrix_det_triangle_split {A S L T V : ℕ} (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S)
    (rows cols : Fin L → ℕ × ℕ) (B : ℝ) (hB_nn : 0 ≤ B)
    (ht : ∀ i, (rows i).2 ≤ T) (hv : ∀ j, (cols j).2 ≤ V)
    (hB : ∀ i j, ((laurentMatrix A S L rows cols i j : ℤ) : ℝ) ≤ B) :
    |((laurentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)).det| ≤
      |(laurentIdealMatrix A S L rows cols).det| +
        (Nat.factorial L : ℝ) * (L : ℝ) *
          (((T * V : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * B ^ L := by
  have hS : 1 ≤ S := pos_S_of_lt_pow hA hratio
  let P : Matrix (Fin L) (Fin L) ℝ := (laurentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)
  let Q : Matrix (Fin L) (Fin L) ℝ := laurentIdealMatrix A S L rows cols
  let δ : ℝ := ((T * V : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)
  have hlam : 0 < linearForm23 A S := linearForm23_pos hratio
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hPQ : ∀ i j, 0 ≤ Q i j ∧ Q i j ≤ P i j ∧ P i j ≤ B ∧ P i j - Q i j ≤ δ * B := by
    intro i j
    obtain ⟨hQ_nn, hQP, hsub⟩ :=
      laurentMatrix_entry_sub_ideal_bounds hA hratio L rows cols i j
    have hPB : P i j ≤ B := hB i j
    have htv_le : ((rows i).2 * (cols j).2 : ℕ) ≤ T * V :=
      Nat.mul_le_mul (ht i) (hv j)
    have hcoeff_le :
        (((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ) ≤ δ := by
      dsimp [δ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hlam.le
      exact_mod_cast htv_le
    have hP_nn : 0 ≤ P i j := le_trans hQ_nn hQP
    have hsub_δB : P i j - Q i j ≤ δ * B := by
      have h1 :
          ((((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * P i j ≤
            δ * P i j :=
        mul_le_mul_of_nonneg_right hcoeff_le hP_nn
      have h2 : δ * P i j ≤ δ * B := mul_le_mul_of_nonneg_left hPB hδ_nn
      exact le_trans hsub (le_trans h1 h2)
    exact ⟨hQ_nn, hQP, hPB, hsub_δB⟩
  have hpert := det_sub_det_le_of_entry_perturbation P Q B δ hB_nn hδ_nn hPQ
  have htri : |P.det| ≤ |Q.det| + |P.det - Q.det| := by
    have heq : P.det = Q.det + (P.det - Q.det) := by ring
    calc
      |P.det| = |Q.det + (P.det - Q.det)| := congrArg abs heq
      _ ≤ |Q.det| + |P.det - Q.det| := abs_add_le Q.det (P.det - Q.det)
  linarith [htri, hpert]

/-- Companion Stage 6A Triangle Bound on the single-node `|det (laurentConfluentMatrix)|`. -/
theorem laurentConfluentMatrix_det_triangle_split {A S L T V : ℕ} (hA : 1 ≤ A)
    (hratio : 3 ^ A < 2 ^ S) (rows cols : Fin L → ℕ × ℕ) (B : ℝ) (hB_nn : 0 ≤ B)
    (ht : ∀ i, (rows i).2 ≤ T) (hv : ∀ j, (cols j).2 ≤ V)
    (hB : ∀ i j, ((laurentConfluentMatrix A S L rows cols i j : ℤ) : ℝ) ≤ B) :
    |((laurentConfluentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)).det| ≤
      |(laurentConfluentIdealMatrix A S L rows cols).det| +
        (Nat.factorial L : ℝ) * (L : ℝ) *
          (((T * V : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * B ^ L := by
  have hS : 1 ≤ S := pos_S_of_lt_pow hA hratio
  let P : Matrix (Fin L) (Fin L) ℝ :=
    (laurentConfluentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)
  let Q : Matrix (Fin L) (Fin L) ℝ := laurentConfluentIdealMatrix A S L rows cols
  let δ : ℝ := ((T * V : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)
  have hlam : 0 < linearForm23 A S := linearForm23_pos hratio
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hPQ : ∀ i j, 0 ≤ Q i j ∧ Q i j ≤ P i j ∧ P i j ≤ B ∧ P i j - Q i j ≤ δ * B := by
    intro i j
    obtain ⟨hQ_nn, hQP, hsub⟩ :=
      laurentConfluentMatrix_entry_sub_ideal_bounds hA hratio L rows cols i j
    have hPB : P i j ≤ B := hB i j
    have htv_le : ((rows i).2 * (cols j).2 : ℕ) ≤ T * V :=
      Nat.mul_le_mul (ht i) (hv j)
    have hcoeff_le :
        (((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ) ≤ δ := by
      dsimp [δ]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hlam.le
      exact_mod_cast htv_le
    have hP_nn : 0 ≤ P i j := le_trans hQ_nn hQP
    have hsub_δB : P i j - Q i j ≤ δ * B := by
      have h1 :
          ((((rows i).2 * (cols j).2 : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * P i j ≤
            δ * P i j :=
        mul_le_mul_of_nonneg_right hcoeff_le hP_nn
      have h2 : δ * P i j ≤ δ * B := mul_le_mul_of_nonneg_left hPB hδ_nn
      exact le_trans hsub (le_trans h1 h2)
    exact ⟨hQ_nn, hQP, hPB, hsub_δB⟩
  have hpert := det_sub_det_le_of_entry_perturbation P Q B δ hB_nn hδ_nn hPQ
  have htri : |P.det| ≤ |Q.det| + |P.det - Q.det| := by
    have heq : P.det = Q.det + (P.det - Q.det) := by ring
    calc
      |P.det| = |Q.det + (P.det - Q.det)| := congrArg abs heq
      _ ≤ |Q.det| + |P.det - Q.det| := abs_add_le Q.det (P.det - Q.det)
  linarith [htri, hpert]

end

end CollatzSynthesis
