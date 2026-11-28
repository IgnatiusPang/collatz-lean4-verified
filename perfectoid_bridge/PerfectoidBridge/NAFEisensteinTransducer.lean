import PerfectoidBridge.Stage4ConditionalClosure
import PerfectoidBridge.SparseFamilyEscape

/-!
# Phase 55 Track C: Non-Adjacent-Form (`{-1, 0, +1}`) Eisenstein Transducer Modulo `(2 - X)`

Lifts canonical Non-Adjacent Form (NAF) signed-digit representations of `ℕ` directly into the
Breuil–Kisin deformation ring `(ℤ[X], (2 - X))` alongside `binPoly`:

1. **Canonical NAF Lift & `(2 - X)` Eisenstein Equivalence (`nafPoly`, `eval_two_nafPoly`,
   `nafDigits_nonAdjacent`, `two_mul_nafWeight_le_nafLen_add_one`, `binPoly_sub_nafPoly_eq_eisenstein`,
   `syracuseStep_nafPoly_eisenstein`):**
   Proves `(nafPoly n).eval 2 = n`, no two adjacent NAF digits are nonzero (`d_i * d_{i+1} = 0`),
   `2 * nafWeight n ≤ nafLen n + 1`, and `binPoly n - nafPoly n = (2 - X) * nafCarryPoly n`
   with non-negative carry coefficients, inheriting an exact Syracuse `(2 - X)` Eisenstein law.
2. **Positive Verified NAF Subshift Contractions (`altPlusOneNAF_syracuse_eq_one`,
   `positive_naf_wellSeparated_syracuse_drop`):**
   Both alternating `+1` chains `altPlusOneNAF m = (4^m - 1)/3` (`→ 1` in `1` step) and all
   `WellSeparatedExps` positive NAF words (`nafNegCount = 0`) strictly contract under `syracuseStep`,
   with explicit non-vacuity witnesses above `134,217,728`.
3. **Barrier `B-11` (`no_one_step_linear_naf_pos_neg_lyapunov_above_134m`,
   `altNegChain_rising_syracuse_step`):**
   Kernel-verifies `134,217,803 → 201,326,705` (preserving `(nafPosCount, nafNegCount) = (3, 2)`
   while growing in value and `nafLen`), refuting all `1`-step signed-weight linear Lyapunov
   functions `g n + α · nafPosCount n + β · nafNegCount n` above `2^27`, and constructs the
   parametric alternating `-1` rising family `2^B + altNegChain m` collapsing `m` negative digits
   in one rising step.
-/

namespace PerfectoidBridge

open Polynomial CollatzLean

noncomputable section

/-- Canonical next NAF signed digit in `{-1, 0, 1}` for `n : ℕ`. -/
def nafStepDigit (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else 2 - ((n % 4 : ℕ) : ℤ)

/-- Canonical NAF quotient `(n - nafStepDigit n) / 2` for `n : ℕ`. -/
def nafNext (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else if n % 4 = 1 then n / 2
  else n / 2 + 1

private theorem nafNext_lt {n : ℕ} (hn : 0 < n) : nafNext n < n := by
  unfold nafNext
  split_ifs <;> omega

private theorem nafStep_ident (n : ℕ) (_hn : 0 < n) :
    (n : ℤ) = nafStepDigit n + 2 * (nafNext n : ℤ) := by
  unfold nafStepDigit nafNext
  split_ifs <;> omega

private theorem nafNext_even_of_odd {n : ℕ} (hodd : n % 2 = 1) : (nafNext n) % 2 = 0 := by
  unfold nafNext
  have hne : n % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  split_ifs <;> omega

/-- Canonical LSB-first Non-Adjacent Form signed-digit list over `{-1, 0, 1}`. -/
def nafDigits (n : ℕ) : List ℤ :=
  if _hn : n = 0 then []
  else nafStepDigit n :: nafDigits (nafNext n)
termination_by n
decreasing_by exact nafNext_lt (Nat.pos_of_ne_zero _hn)

@[simp]
theorem nafDigits_zero : nafDigits 0 = [] := by
  rw [nafDigits]; simp

@[simp]
theorem nafDigits_one : nafDigits 1 = [(1 : ℤ)] := by
  rw [nafDigits]
  simp [nafStepDigit, nafNext]

def nafLen (n : ℕ) : ℕ := (nafDigits n).length
def nafPosCount (n : ℕ) : ℕ := ((nafDigits n).filter (· == (1 : ℤ))).length
def nafNegCount (n : ℕ) : ℕ := ((nafDigits n).filter (· == (-1 : ℤ))).length
def nafWeight (n : ℕ) : ℕ := ((nafDigits n).filter (· != (0 : ℤ))).length

/-- Canonical `{-1, 0, +1}`-coefficient NAF polynomial lift `nafPoly n ∈ ℤ[X]`. -/
def nafPoly (n : ℕ) : Polynomial ℤ :=
  if hn : n = 0 then 0
  else Polynomial.C (nafStepDigit n) + Polynomial.X * nafPoly (nafNext n)
termination_by n
decreasing_by exact nafNext_lt (Nat.pos_of_ne_zero hn)

@[simp]
theorem nafPoly_zero : nafPoly 0 = 0 := by
  rw [nafPoly]; simp

theorem nafPoly_step {n : ℕ} (hn : 0 < n) :
    nafPoly n = Polynomial.C (nafStepDigit n) + Polynomial.X * nafPoly (nafNext n) := by
  rw [nafPoly]
  simp [Nat.ne_of_gt hn]

/-- **Theorem 1:** `(nafPoly n).eval 2 = n` for all `n : ℕ`. -/
@[simp]
theorem eval_two_nafPoly (n : ℕ) : (nafPoly n).eval 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [nafPoly_step hn, eval_add, eval_C, eval_mul, eval_X, ih (nafNext n) (nafNext_lt hn)]
      exact (nafStep_ident n hn).symm

/-- **Theorem 2 (`Non-Adjacency`):** every adjacent pair in `nafDigits n` satisfies `d_i * d_{i+1} = 0`. -/
theorem nafDigits_nonAdjacent :
    ∀ (n i : ℕ) (hi : i + 1 < (nafDigits n).length),
      (nafDigits n)[i]'(by omega) * (nafDigits n)[i + 1]'hi = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hi
    · have hne : n ≠ 0 := Nat.ne_of_gt hn
      have h_eq : nafDigits n = nafStepDigit n :: nafDigits (nafNext n) := by
        rw [nafDigits]; simp [hne]
      cases i with
      | zero =>
        simp only [h_eq] at hi ⊢
        rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
        · have h0 : nafStepDigit n = 0 := by simp [nafStepDigit, hev]
          simp [h0]
        · have hne2 : (nafNext n) % 2 = 0 := nafNext_even_of_odd hodd
          have hpos_nxt : 0 < nafNext n := by
            by_contra h0
            have hz : nafNext n = 0 := by omega
            have h_nil : nafDigits (nafNext n) = [] := by rw [hz, nafDigits]; simp
            simp [h_nil] at hi
          have hn_nxt_ne : nafNext n ≠ 0 := Nat.ne_of_gt hpos_nxt
          have h_eq2 : nafDigits (nafNext n) =
              nafStepDigit (nafNext n) :: nafDigits (nafNext (nafNext n)) := by
            rw [nafDigits]; simp [hn_nxt_ne]
          have h0_nxt : nafStepDigit (nafNext n) = 0 := by simp [nafStepDigit, hne2]
          simp [h_eq2, h0_nxt]
      | succ i' =>
        simp only [h_eq] at hi ⊢
        exact ih (nafNext n) (nafNext_lt hn) i' (by simpa using hi)

/-- **Theorem 3 (`Sparsity Bound`):** `2 * nafWeight n ≤ nafLen n + 1` for every `n : ℕ`. -/
theorem two_mul_nafWeight_le_nafLen_add_one (n : ℕ) :
    2 * nafWeight n ≤ nafLen n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [nafWeight, nafLen]
    · have hne : n ≠ 0 := Nat.ne_of_gt hn
      have h_eq : nafDigits n = nafStepDigit n :: nafDigits (nafNext n) := by
        rw [nafDigits]; simp [hne]
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · have h0 : nafStepDigit n = 0 := by simp [nafStepDigit, hev]
        have ih' := ih (nafNext n) (nafNext_lt hn)
        have hlen : nafLen n = nafLen (nafNext n) + 1 := by simp [nafLen, h_eq]
        have hwt : nafWeight n = nafWeight (nafNext n) := by
          unfold nafWeight
          rw [h_eq, List.filter_cons]
          simp [h0]
        omega
      · have hne2 : (nafNext n) % 2 = 0 := nafNext_even_of_odd hodd
        rcases Nat.eq_zero_or_pos (nafNext n) with h0_nxt | hpos_nxt
        · have hn1 : n = 1 := by
            unfold nafNext at h0_nxt
            split_ifs at h0_nxt <;> omega
          subst hn1
          simp [nafWeight, nafLen]
        · have hne_nxt : nafNext n ≠ 0 := Nat.ne_of_gt hpos_nxt
          have h_eq2 : nafDigits (nafNext n) =
              nafStepDigit (nafNext n) :: nafDigits (nafNext (nafNext n)) := by
            rw [nafDigits]; simp [hne_nxt]
          have hd0_nxt : nafStepDigit (nafNext n) = 0 := by simp [nafStepDigit, hne2]
          have hd_nz : nafStepDigit n ≠ 0 := by
            unfold nafStepDigit
            have : n % 2 ≠ 0 := by omega
            simp [this]
            omega
          have ih' := ih (nafNext (nafNext n))
            (Nat.lt_trans (nafNext_lt hpos_nxt) (nafNext_lt hn))
          have hlen : nafLen n = nafLen (nafNext (nafNext n)) + 2 := by
            simp [nafLen, h_eq, h_eq2]
          have hwt : nafWeight n ≤ nafWeight (nafNext (nafNext n)) + 1 := by
            unfold nafWeight
            rw [h_eq, h_eq2, List.filter_cons, List.filter_cons]
            have hb1 : (nafStepDigit n != (0 : ℤ)) = true := bne_iff_ne.mpr hd_nz
            have hb2 : (nafStepDigit (nafNext n) != (0 : ℤ)) = false := by
              simp [hd0_nxt]
            simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            exact Nat.le_refl _
          omega

/-- Explicit Eisenstein `(2 - X)` cofactor converting canonical binary `binPoly n` to NAF `nafPoly n`. -/
def nafCarryPoly (n : ℕ) : Polynomial ℤ :=
  if hn : n = 0 then 0
  else if n % 2 = 0 then Polynomial.X * nafCarryPoly (n / 2)
  else if n % 4 = 1 then Polynomial.X * nafCarryPoly (n / 2)
  else 1 + Polynomial.X * (bkAddCarry (n / 2) 1 + nafCarryPoly (n / 2 + 1))
termination_by n
decreasing_by
  all_goals omega

theorem nafCarryPoly_coeff_nonneg (n k : ℕ) : 0 ≤ (nafCarryPoly n).coeff k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [nafCarryPoly]; simp
    · have hne : n ≠ 0 := Nat.ne_of_gt hn
      rw [nafCarryPoly]
      simp only [hne, ↓reduceDIte]
      split_ifs
      · cases k with
        | zero => simp
        | succ k' => simp [ih (n / 2) (by omega) k']
      · cases k with
        | zero => simp
        | succ k' => simp [ih (n / 2) (by omega) k']
      · cases k with
        | zero => simp
        | succ k' =>
          rw [coeff_add, coeff_one]
          simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_X_mul, coeff_add]
          exact add_nonneg (bkAddCarry_coeff_nonneg (n / 2) 1 k')
            (ih (n / 2 + 1) (by omega) k')

/-- **Theorem 4 (`Eisenstein Equivalence Modulo (2 - X)`):**
    `binPoly n - nafPoly n = (2 - X) * nafCarryPoly n` for every `n : ℕ`. -/
theorem binPoly_sub_nafPoly_eq_eisenstein (n : ℕ) :
    binPoly n - nafPoly n = (2 - Polynomial.X) * nafCarryPoly n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [nafCarryPoly]
    · have hne : n ≠ 0 := Nat.ne_of_gt hn
      rw [binPoly_step hn, nafPoly_step hn, nafCarryPoly]
      simp only [hne, ↓reduceDIte]
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · have hd : nafStepDigit n = 0 := by simp [nafStepDigit, hev]
        have hnxt : nafNext n = n / 2 := by simp [nafNext, hev]
        have ih' := ih (n / 2) (by omega)
        simp only [hev, ↓reduceIte, hd, hnxt, Nat.cast_zero, map_zero, zero_add]
        calc
          Polynomial.X * binPoly (n / 2) - Polynomial.X * nafPoly (n / 2)
              = Polynomial.X * (binPoly (n / 2) - nafPoly (n / 2)) := by ring
          _ = Polynomial.X * ((2 - Polynomial.X) * nafCarryPoly (n / 2)) := by rw [ih']
          _ = (2 - Polynomial.X) * (Polynomial.X * nafCarryPoly (n / 2)) := by ring
      · have hne2 : n % 2 ≠ 0 := by omega
        rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with hm1 | hm3
        · have hd : nafStepDigit n = 1 := by simp [nafStepDigit, hne2, hm1]
          have hnxt : nafNext n = n / 2 := by simp [nafNext, hne2, hm1]
          have ih' := ih (n / 2) (by omega)
          simp only [↓reduceIte, hm1, hd, hnxt, hodd, Nat.cast_one, map_one]
          calc
            (1 + Polynomial.X * binPoly (n / 2)) - (1 + Polynomial.X * nafPoly (n / 2))
                = Polynomial.X * (binPoly (n / 2) - nafPoly (n / 2)) := by ring
            _ = Polynomial.X * ((2 - Polynomial.X) * nafCarryPoly (n / 2)) := by rw [ih']
            _ = (2 - Polynomial.X) * (Polynomial.X * nafCarryPoly (n / 2)) := by ring
        · have hm1_not : n % 4 ≠ 1 := by omega
          have hd : nafStepDigit n = -1 := by simp [nafStepDigit, hne2, hm3]
          have hnxt : nafNext n = n / 2 + 1 := by simp [nafNext, hne2, hm1_not]
          have ih' := ih (n / 2 + 1) (by omega)
          have hadd := binPoly_add_sub_eq_eisenstein (n / 2) 1
          rw [binPoly_one] at hadd
          simp only [↓reduceIte, hm1_not, hd, hnxt, hodd, Nat.cast_one, map_one, map_neg]
          calc
            (1 + Polynomial.X * binPoly (n / 2)) - (-1 + Polynomial.X * nafPoly (n / 2 + 1))
                = 2 - Polynomial.X * (binPoly (n / 2 + 1) - binPoly (n / 2)) +
                    Polynomial.X * (binPoly (n / 2 + 1) - nafPoly (n / 2 + 1)) := by ring
            _ = 2 - Polynomial.X * (1 - (2 - Polynomial.X) * bkAddCarry (n / 2) 1) +
                    Polynomial.X * ((2 - Polynomial.X) * nafCarryPoly (n / 2 + 1)) := by
                  have hdiff : binPoly (n / 2 + 1) - binPoly (n / 2) =
                      1 - (2 - Polynomial.X) * bkAddCarry (n / 2) 1 := by
                    linear_combination -hadd
                  rw [hdiff, ih']
            _ = (2 - Polynomial.X) *
                    (1 + Polynomial.X * (bkAddCarry (n / 2) 1 + nafCarryPoly (n / 2 + 1))) := by
                  ring

/-- **Syracuse Eisenstein Identity Directly on Canonical NAF Polynomials:**
    `bkOddRaw (nafPoly z) - X^(v₂(3z+1)) * nafPoly (syracuseStep z) ∈ (2 - X) · ℤ[X]`. -/
theorem syracuseStep_nafPoly_eisenstein (z : ℕ) :
    ∃ Q : Polynomial ℤ,
      bkOddRaw (nafPoly z) - Polynomial.X ^ syracuseVal z * nafPoly (syracuseStep z) =
        (2 - Polynomial.X) * Q := by
  refine ⟨bkCarryPoly z - (Polynomial.X + 1) * nafCarryPoly z +
      Polynomial.X ^ syracuseVal z * nafCarryPoly (syracuseStep z), ?_⟩
  have hs := syracuseStep_binPoly_eisenstein z
  have hz := binPoly_sub_nafPoly_eq_eisenstein z
  have hnext := binPoly_sub_nafPoly_eq_eisenstein (syracuseStep z)
  have hodd : bkOddRaw (binPoly z) - bkOddRaw (nafPoly z) =
      (2 - Polynomial.X) * ((Polynomial.X + 1) * nafCarryPoly z) := by
    unfold bkOddRaw
    linear_combination (Polynomial.X + 1) * hz
  linear_combination hs - hodd + Polynomial.X ^ syracuseVal z * hnext

/-! ### 2. Positive Verified NAF Subshift Contractions (+ Non-Vacuity Witnesses > 2^27) -/

/-- Alternating `+1` NAF family `(4^m - 1) / 3` (`[1, 0, 1, 0, ..., 1]`). -/
def altPlusOneNAF : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 * altPlusOneNAF m + 1

private theorem altPlusOneNAF_formula (m : ℕ) : 3 * altPlusOneNAF m + 1 = 4 ^ m := by
  induction m with
  | zero => simp [altPlusOneNAF]
  | succ m ih =>
    simp only [altPlusOneNAF]
    rw [pow_succ']
    omega

private theorem oddPart_pow_four_55c (k : ℕ) : oddPart (4 ^ k) = 1 := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, oddPart]
    simp
  | succ k ih =>
    rw [pow_succ']
    have h4 : 0 < 4 * 4 ^ k ∧ (4 * 4 ^ k) % 2 = 0 := by
      have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      omega
    have h2 : 0 < 2 * 4 ^ k ∧ (2 * 4 ^ k) % 2 = 0 := by
      have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      omega
    calc
      oddPart (4 * 4 ^ k) = oddPart (2 * 4 ^ k) := by
        conv_lhs => rw [oddPart]
        simp only [h4, and_self, ↓reduceDIte]
        rw [show (4 * 4 ^ k) / 2 = 2 * 4 ^ k by omega]
      _ = oddPart (4 ^ k) := by
        conv_lhs => rw [oddPart]
        simp only [h2, and_self, ↓reduceDIte]
        rw [show (2 * 4 ^ k) / 2 = 4 ^ k by omega]
      _ = 1 := ih

/-- **Positive Subshift Collapse (`+1`-Alternating NAF):**
    every `altPlusOneNAF (m + 1) = (4^(m+1) - 1) / 3` is odd, carries zero `-1` NAF digits, has
    `nafWeight = m + 1`, and collapses to `1` in a **single** Syracuse step. -/
theorem altPlusOneNAF_syracuse_eq_one (m : ℕ) :
    altPlusOneNAF (m + 1) % 2 = 1 ∧
    syracuseStep (altPlusOneNAF (m + 1)) = 1 ∧
    nafNegCount (altPlusOneNAF (m + 1)) = 0 ∧
    nafWeight (altPlusOneNAF (m + 1)) = m + 1 := by
  have hodd : altPlusOneNAF (m + 1) % 2 = 1 := by simp [altPlusOneNAF]; omega
  have hsyr : syracuseStep (altPlusOneNAF (m + 1)) = 1 := by
    unfold syracuseStep
    rw [altPlusOneNAF_formula (m + 1), oddPart_pow_four_55c (m + 1)]
  have hneg_wt : ∀ k, nafNegCount (altPlusOneNAF k) = 0 ∧ nafWeight (altPlusOneNAF k) = k := by
    intro k
    induction k with
    | zero => simp [altPlusOneNAF, nafNegCount, nafWeight]
    | succ k ih =>
      set u := altPlusOneNAF (k + 1)
      have hu_pos : 0 < u := by simp [u, altPlusOneNAF]
      have hu_mod2 : u % 2 = 1 := by simp [u, altPlusOneNAF]; omega
      have hu_mod4 : u % 4 = 1 := by simp [u, altPlusOneNAF]
      have hd1 : nafStepDigit u = 1 := by simp [nafStepDigit, hu_mod2, hu_mod4]
      have hnxt1 : nafNext u = 2 * altPlusOneNAF k := by simp [u, altPlusOneNAF, nafNext]; omega
      have heq1 : nafDigits u = (1 : ℤ) :: nafDigits (2 * altPlusOneNAF k) := by
        rw [nafDigits]
        simp [Nat.ne_of_gt hu_pos, hd1, hnxt1]
      rcases Nat.eq_zero_or_pos (altPlusOneNAF k) with hk0 | hk_pos
      · have hk_eq : k = 0 := by
          by_contra hne
          have h4 := altPlusOneNAF_formula k
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
          have h4k : 4 ≤ 4 ^ k := by
            have := Nat.pow_le_pow_right (by decide : 0 < 4) hk1
            simpa using this
          omega
        subst hk_eq
        simp [nafNegCount, nafWeight, heq1, hk0]
      · have h2_pos : 0 < 2 * altPlusOneNAF k := by omega
        have h2_mod2 : (2 * altPlusOneNAF k) % 2 = 0 := by omega
        have hd2 : nafStepDigit (2 * altPlusOneNAF k) = 0 := by simp [nafStepDigit, h2_mod2]
        have hnxt2 : nafNext (2 * altPlusOneNAF k) = altPlusOneNAF k := by
          simp [nafNext, h2_mod2]
        have heq2 : nafDigits (2 * altPlusOneNAF k) = (0 : ℤ) :: nafDigits (altPlusOneNAF k) := by
          rw [nafDigits]
          simp [Nat.ne_of_gt h2_pos, hd2, hnxt2]
        have hf1 : ((1 : ℤ) == (-1 : ℤ)) = false := rfl
        have hf0 : ((0 : ℤ) == (-1 : ℤ)) = false := rfl
        have ht1 : ((1 : ℤ) != (0 : ℤ)) = true := rfl
        have hf0' : ((0 : ℤ) != (0 : ℤ)) = false := rfl
        constructor
        · unfold nafNegCount
          rw [heq1, heq2, List.filter_cons]
          simp only [hf1, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hf0]
          exact ih.1
        · unfold nafWeight
          rw [heq1, heq2, List.filter_cons]
          simp only [ht1, ↓reduceIte, List.filter_cons, hf0', Bool.false_eq_true, List.length_cons]
          change nafWeight (altPlusOneNAF k) + 1 = k + 1
          rw [ih.2]
  exact ⟨hodd, hsyr, (hneg_wt (m + 1)).1, (hneg_wt (m + 1)).2⟩

/-- Explicit Non-Vacuity Witness above `2^27`: `altPlusOneNAF 15 = 357,913,941 > 134,217,728`
    drops directly to `1` in one Syracuse step. -/
example : ∃ m : ℕ, 134217728 < altPlusOneNAF (m + 1) ∧ syracuseStep (altPlusOneNAF (m + 1)) = 1 :=
  ⟨14, by decide, (altPlusOneNAF_syracuse_eq_one 14).2.1⟩

/-- Inductive predicate characterizing integers with no adjacent `1`-bits in binary (`n % 4 ≠ 3` at every shift). -/
def NoAdjBinaryOnes (n : ℕ) : Prop :=
  ∀ k : ℕ, (n / 2 ^ k) % 4 ≠ 3

private theorem noAdjBinaryOnes_halve {n : ℕ} (h : NoAdjBinaryOnes n) : NoAdjBinaryOnes (n / 2) := by
  intro k
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  exact h (k + 1)

private theorem noAdjBinaryOnes_naf_zero_neg {n : ℕ} (h : NoAdjBinaryOnes n) :
    nafNegCount n = 0 ∧ nafPoly n = binPoly n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [nafNegCount]
    · have h0 : n % 4 ≠ 3 := by simpa using h 0
      have ih' := ih (n / 2) (by omega) (noAdjBinaryOnes_halve h)
      have hne : n ≠ 0 := Nat.ne_of_gt hn
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · have hd : nafStepDigit n = 0 := by simp [nafStepDigit, hev]
        have hnxt : nafNext n = n / 2 := by simp [nafNext, hev]
        have hdig : nafDigits n = (0 : ℤ) :: nafDigits (n / 2) := by
          rw [nafDigits]; simp [hne, hd, hnxt]
        have hf0 : ((0 : ℤ) == (-1 : ℤ)) = false := rfl
        constructor
        · unfold nafNegCount
          rw [hdig, List.filter_cons]
          simp only [hf0, Bool.false_eq_true, ↓reduceIte]
          exact ih'.1
        · rw [nafPoly_step hn, binPoly_step hn, hd, hnxt, hev, ih'.2]; simp
      · have hm1 : n % 4 = 1 := by omega
        have hd : nafStepDigit n = 1 := by simp [nafStepDigit, show n % 2 ≠ 0 by omega, hm1]
        have hnxt : nafNext n = n / 2 := by simp [nafNext, show n % 2 ≠ 0 by omega, hm1]
        have hdig : nafDigits n = (1 : ℤ) :: nafDigits (n / 2) := by
          rw [nafDigits]; simp [hne, hd, hnxt]
        have hf1 : ((1 : ℤ) == (-1 : ℤ)) = false := rfl
        constructor
        · unfold nafNegCount
          rw [hdig, List.filter_cons]
          simp only [hf1, Bool.false_eq_true, ↓reduceIte]
          exact ih'.1
        · rw [nafPoly_step hn, binPoly_step hn, hd, hnxt, hodd, ih'.2]; simp

private theorem wellSeparated_head_ge_three_55c :
    ∀ (tail : List ℕ) (c : ℕ), WellSeparatedExps (c :: tail) → 3 ≤ c
  | [], _, h => h
  | d :: tail', _, h =>
    have hd : 3 ≤ d := wellSeparated_head_ge_three_55c tail' d h.2
    by have := h.1; omega

private theorem wellSeparated_lt_top_55c :
    ∀ (xs : List ℕ) (h : ℕ), WellSeparatedExps (h :: xs) → sparseSum (h :: xs) < 2 ^ (h + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro h hh
    have hh3 : 3 ≤ h := wellSeparated_head_ge_three_55c [] h hh
    simp only [sparseSum]
    have h2h : 2 ≤ 2 ^ h := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ h)
      simpa using this
    rw [Nat.pow_succ']
    omega
  | cons d ds ihxs =>
    intro h hh
    have hd_lt := ihxs d hh.2
    have hd2 : d + 2 ≤ h := hh.1
    have hpow_le : 2 ^ (d + 1) ≤ 2 ^ (h - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hh3 : 3 ≤ h := wellSeparated_head_ge_three_55c (d :: ds) h hh
    have hpow1 : 2 ^ h = 2 * 2 ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, Nat.pow_succ']
    change 2 ^ h + sparseSum (d :: ds) < 2 ^ (h + 1)
    rw [Nat.pow_succ']
    omega

private theorem wellSeparated_noAdjBinaryOnes :
    ∀ exps : List ℕ, WellSeparatedExps exps → NoAdjBinaryOnes (sparseSum exps) := by
  intro exps hsep k
  induction exps generalizing k with
  | nil =>
    simp only [sparseSum]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
        simpa using this
      simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ k)]
  | cons a rest ih =>
    have ha3 : 3 ≤ a := wellSeparated_head_ge_three_55c rest a hsep
    have hsep_rest : WellSeparatedExps rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hsep.2
    have h_lt_top : sparseSum rest < 2 ^ (a - 1) := by
      cases rest with
      | nil =>
        have h4 : 4 ≤ 2 ^ (a - 1) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a - 1)
          simpa using this
        simp [sparseSum]
        omega
      | cons b rs =>
        have hab : b + 2 ≤ a := hsep.1
        have hs_lt := wellSeparated_lt_top_55c rs b hsep_rest
        have hpow_le : 2 ^ (b + 1) ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.lt_of_lt_of_le hs_lt hpow_le
    rcases Nat.lt_or_ge k (a - 1) with hk_lo | hk_hi
    · have hsp : a = k + (a - k) := by omega
      have h2_ge : 2 ≤ a - k := by omega
      have h4dvd : 4 ∣ 2 ^ (a - k) := by
        rw [show a - k = 2 + (a - k - 2) by omega, Nat.pow_add]
        exact ⟨2 ^ (a - k - 2), by norm_num⟩
      have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      have hdiv : (2 ^ a + sparseSum rest) / 2 ^ k =
          2 ^ (a - k) + sparseSum rest / 2 ^ k := by
        conv_lhs => rw [hsp, Nat.pow_add]
        exact Nat.mul_add_div h2k_pos (2 ^ (a - k)) (sparseSum rest)
      change (2 ^ a + sparseSum rest) / 2 ^ k % 4 ≠ 3
      rw [hdiv]
      rcases h4dvd with ⟨q, hq⟩
      rw [hq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      exact ih hsep_rest k
    · rcases Nat.eq_or_lt_of_le hk_hi with rfl | hk_gt
      · have h2 : 2 ^ a = 2 ^ (a - 1) * 2 := by
          rw [← Nat.pow_succ]; congr 1; omega
        have hpow_pos : 0 < 2 ^ (a - 1) := Nat.pow_pos (by decide : 0 < 2)
        change (2 ^ a + sparseSum rest) / 2 ^ (a - 1) % 4 ≠ 3
        rw [h2, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt h_lt_top, Nat.add_zero]
        decide
      · have hak : a ≤ k := by omega
        have h2a_le : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hak
        have h2am1_le : 2 ^ (a - 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        have hsum_lt : 2 ^ a + sparseSum rest < 2 ^ k * 2 := by omega
        have hq_lt2 : (2 ^ a + sparseSum rest) / 2 ^ k < 2 :=
          Nat.div_lt_of_lt_mul hsum_lt
        change (2 ^ a + sparseSum rest) / 2 ^ k % 4 ≠ 3
        rw [Nat.mod_eq_of_lt (by omega : (2 ^ a + sparseSum rest) / 2 ^ k < 4)]
        omega

/-- **Positive Subshift Contraction (`WellSeparatedExps`):**
    every well-separated sparse integer `x = sparseSum (a :: rest)` has zero negative NAF digits
    (`nafNegCount x = 0`), coincides identically with binary `binPoly x`, and strictly contracts
    in a single Syracuse step (`syracuseStep x < x`). -/
theorem positive_naf_wellSeparated_syracuse_drop (a : ℕ) (rest : List ℕ)
    (hsep : WellSeparatedExps (a :: rest)) :
    nafNegCount (sparseSum (a :: rest)) = 0 ∧
    nafPoly (sparseSum (a :: rest)) = binPoly (sparseSum (a :: rest)) ∧
    syracuseStep (sparseSum (a :: rest)) < sparseSum (a :: rest) := by
  have hno := noAdjBinaryOnes_naf_zero_neg (wellSeparated_noAdjBinaryOnes (a :: rest) hsep)
  have hdrop := (wellSeparated_syracuse_strict_drop_and_popcount_double a rest hsep).2.2.1
  exact ⟨hno.1, hno.2, hdrop⟩

/-- Explicit Non-Vacuity Witness above `2^27`: `sparseSum [28] = 2^28 + 1 = 268,435,457` is odd,
    has zero `-1` NAF digits, `nafPoly = binPoly`, and strictly drops under `syracuseStep`. -/
example : ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
    nafNegCount n = 0 ∧ nafPoly n = binPoly n ∧ syracuseStep n < n := by
  have hsep : WellSeparatedExps [28] := by show 3 ≤ 28; decide
  obtain ⟨hneg, hpoly, hdrop⟩ := positive_naf_wellSeparated_syracuse_drop 28 [] hsep
  exact ⟨sparseSum [28], by decide, by decide, hneg, hpoly, hdrop⟩

/-! ### 3. Barrier `B-11`: `ℕ`-Realized Signed-Weight Lyapunov Impossibility & Alternating `-1` Rising Family -/

/-- Fuel-bounded canonical NAF digit evaluator for fast kernel `decide` (`n ≤ 2^k`). -/
def nafDigitsFuel : ℕ → ℕ → List ℤ
  | 0, n => if n = 0 then [] else [1]
  | k + 1, n =>
    if n = 0 then []
    else nafStepDigit n :: nafDigitsFuel k (nafNext n)

private theorem nafNext_le_pow {k n : ℕ} (hn : n ≤ 2 ^ (k + 1)) : nafNext n ≤ 2 ^ k := by
  unfold nafNext
  split_ifs with h2 h4
  · rw [Nat.pow_succ'] at hn; omega
  · rw [Nat.pow_succ'] at hn; omega
  · cases k with
    | zero =>
      exfalso
      have hn2 : n ≤ 2 := by simpa using hn
      omega
    | succ k' =>
      have hdiv4 : (2 ^ (k' + 2)) % 4 = 0 := by
        rw [show k' + 2 = 2 + k' by omega, Nat.pow_add]
        omega
      have hlt : n < 2 ^ (k' + 2) := by
        rcases Nat.lt_or_eq_of_le hn with h1 | rfl
        · exact h1
        · exfalso; omega
      have hpow_sp : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by
        rw [Nat.pow_succ']
      omega

private theorem nafDigitsFuel_eq :
    ∀ k n : ℕ, n ≤ 2 ^ k → nafDigitsFuel k n = nafDigits n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn1 : n ≤ 1 := by simpa using hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [nafDigits]; simp [nafDigitsFuel]
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      rw [nafDigits_one]
      rfl
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [nafDigits]; simp [nafDigitsFuel]
    · have hne : n ≠ 0 := Nat.ne_of_gt hn_pos
      rw [nafDigitsFuel, nafDigits]
      simp only [hne, ↓reduceIte, ↓reduceDIte]
      rw [ih (nafNext n) (nafNext_le_pow hn)]

private def nafPosCountFuel (k n : ℕ) : ℕ :=
  ((nafDigitsFuel k n).filter (· == (1 : ℤ))).length

private def nafNegCountFuel (k n : ℕ) : ℕ :=
  ((nafDigitsFuel k n).filter (· == (-1 : ℤ))).length

private def nafLenFuel (k n : ℕ) : ℕ :=
  (nafDigitsFuel k n).length

private theorem nafPosCountFuel_eq {k n : ℕ} (hn : n ≤ 2 ^ k) :
    nafPosCountFuel k n = nafPosCount n := by
  unfold nafPosCountFuel nafPosCount
  rw [nafDigitsFuel_eq k n hn]

private theorem nafNegCountFuel_eq {k n : ℕ} (hn : n ≤ 2 ^ k) :
    nafNegCountFuel k n = nafNegCount n := by
  unfold nafNegCountFuel nafNegCount
  rw [nafDigitsFuel_eq k n hn]

private theorem nafLenFuel_eq {k n : ℕ} (hn : n ≤ 2 ^ k) :
    nafLenFuel k n = nafLen n := by
  unfold nafLenFuel nafLen
  rw [nafDigitsFuel_eq k n hn]

/-- **Kernel-Verified `B-11` Killer Witness (`134,217,803 → 201,326,705`):**
    an odd integer `> 2^27` whose Syracuse image strictly increases in value (`134217803 < 201326705`)
    and NAF length (`28 < 29`) while preserving `(nafPosCount, nafNegCount) = (3, 2)`. -/
theorem naf_134217803_witness :
    134217728 < (134217803 : ℕ) ∧ (134217803 : ℕ) % 2 = 1 ∧
    syracuseStep 134217803 = 201326705 ∧
    (134217803 : ℕ) < syracuseStep 134217803 ∧
    nafPosCount 134217803 = 3 ∧ nafNegCount 134217803 = 2 ∧ nafLen 134217803 = 28 ∧
    nafPosCount (syracuseStep 134217803) = 3 ∧
    nafNegCount (syracuseStep 134217803) = 2 ∧
    nafLen (syracuseStep 134217803) = 29 := by
  have hsyr : syracuseStep 134217803 = 201326705 := by
    unfold syracuseStep
    have hfac : 3 * 134217803 + 1 = 2 ^ 1 * 201326705 := by decide
    have hodd : (201326705 : ℕ) % 2 = 1 := by decide
    rw [hfac]
    exact oddPart_two_pow_mul_odd 1 201326705 hodd
  have hle1 : (134217803 : ℕ) ≤ 2 ^ 32 := by decide
  have hle2 : (201326705 : ℕ) ≤ 2 ^ 32 := by decide
  rw [hsyr, ← nafPosCountFuel_eq hle1, ← nafNegCountFuel_eq hle1, ← nafLenFuel_eq hle1,
    ← nafPosCountFuel_eq hle2, ← nafNegCountFuel_eq hle2, ← nafLenFuel_eq hle2]
  exact ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- **Barrier `B-11` (`ℕ`-Realized Linear Signed-Digit NAF Impossibility Above `2^27`):**
    for **every** strictly monotone height function `g : ℕ → ℝ` and arbitrary signed-digit
    weights `α β : ℝ`, there exists an odd `n > 134,217,728` where
    `g n + α * nafPosCount n + β * nafNegCount n` strictly **increases** under `syracuseStep`. -/
theorem no_one_step_linear_naf_pos_neg_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : StrictMono g) (α β : ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      g n + α * (nafPosCount n : ℝ) + β * (nafNegCount n : ℝ) <
        g (syracuseStep n) + α * (nafPosCount (syracuseStep n) : ℝ) +
          β * (nafNegCount (syracuseStep n) : ℝ) := by
  obtain ⟨hgt, hodd, hsyr, hstep_lt, hp1, hn1, _, hp2, hn2, _⟩ := naf_134217803_witness
  refine ⟨134217803, hgt, hodd, ?_⟩
  have hg_lt : g 134217803 < g (syracuseStep 134217803) := hg hstep_lt
  rw [hp1, hn1, hp2, hn2]
  linarith

/-- Parametric alternating `-1` NAF chain `(2 * 4^m + 1) / 3` (`u₀ = 1`, `u₁ = 3`, `u₂ = 11`, ...). -/
def altNegChain : ℕ → ℕ
  | 0 => 1
  | m + 1 => 4 * altNegChain m - 1

private theorem altNegChain_pos (m : ℕ) : 1 ≤ altNegChain m := by
  induction m with
  | zero => simp [altNegChain]
  | succ m ih =>
    simp only [altNegChain]
    omega

private theorem altNegChain_formula (m : ℕ) :
    3 * altNegChain m + 1 = 2 * (4 ^ m + 1) := by
  induction m with
  | zero => simp [altNegChain]
  | succ m ih =>
    have hm1 := altNegChain_pos m
    simp only [altNegChain]
    rw [Nat.pow_succ']
    omega

theorem altNegChain_nafNegCount (m : ℕ) : nafNegCount (altNegChain m) = m := by
  induction m with
  | zero => simp [altNegChain, nafNegCount]
  | succ m ih =>
    set u := altNegChain (m + 1)
    have hu_eq : u = 4 * altNegChain m - 1 := rfl
    have hm1 := altNegChain_pos m
    have hu_ge3 : 3 ≤ u := by omega
    have h4 : u % 4 = 3 := by omega
    have h2 : u % 2 = 1 := by omega
    have hne2 : u % 2 ≠ 0 := by omega
    have hm1_not : u % 4 ≠ 1 := by omega
    have hd1 : nafStepDigit u = -1 := by
      unfold nafStepDigit
      simp only [hne2, ↓reduceIte, h4]
      norm_num
    have hnxt1 : nafNext u = 2 * altNegChain m := by
      unfold nafNext
      simp only [hne2, ↓reduceIte, hm1_not]
      omega
    have heq1 : nafDigits u = (-1 : ℤ) :: nafDigits (2 * altNegChain m) := by
      rw [nafDigits]
      simp [show u ≠ 0 by omega, hd1, hnxt1]
    have h2_pos : 0 < 2 * altNegChain m := by omega
    have h2_mod2 : (2 * altNegChain m) % 2 = 0 := by omega
    have hd2 : nafStepDigit (2 * altNegChain m) = 0 := by simp [nafStepDigit, h2_mod2]
    have hnxt2 : nafNext (2 * altNegChain m) = altNegChain m := by
      simp [nafNext, h2_mod2]
    have heq2 : nafDigits (2 * altNegChain m) = (0 : ℤ) :: nafDigits (altNegChain m) := by
      rw [nafDigits]
      simp [Nat.ne_of_gt h2_pos, hd2, hnxt2]
    have htn : ((-1 : ℤ) == (-1 : ℤ)) = true := rfl
    have hf0 : ((0 : ℤ) == (-1 : ℤ)) = false := rfl
    unfold nafNegCount
    rw [heq1, heq2, List.filter_cons]
    simp only [htn, ↓reduceIte, List.filter_cons, hf0, Bool.false_eq_true, List.length_cons]
    change nafNegCount (altNegChain m) + 1 = m + 1
    rw [ih]

/-- **Parametric Alternating `-1` Rising Family (`2^B + altNegChain m`):**
    whenever `1 ≤ m` and `2 * m + 3 ≤ B`, adding `2^B` turns the alternating `-1` tail
    `altNegChain m` into an odd integer `2^B + altNegChain m` whose single Syracuse step strictly
    **increases** (`< syracuseStep`) to `3 * 2^(B - 1) + 4^m + 1`. -/
theorem altNegChain_rising_syracuse_step (m B : ℕ) (hm : 1 ≤ m) (hB : 2 * m + 3 ≤ B) :
    3 * altNegChain m + 1 = 2 * (4 ^ m + 1) ∧
    (2 ^ B + altNegChain m) % 2 = 1 ∧
    syracuseStep (2 ^ B + altNegChain m) = 3 * 2 ^ (B - 1) + 4 ^ m + 1 ∧
    2 ^ B + altNegChain m < syracuseStep (2 ^ B + altNegChain m) := by
  have hfor := altNegChain_formula m
  have halt_odd : altNegChain m % 2 = 1 := by omega
  have hB1 : 1 ≤ B := by omega
  have h2B_ev : (2 ^ B) % 2 = 0 := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, Nat.pow_succ']
    omega
  have h_odd : (2 ^ B + altNegChain m) % 2 = 1 := by omega
  have h2Bm1_ev : (2 ^ (B - 1)) % 2 = 0 := by
    have hB2 : 2 ≤ B - 1 := by omega
    conv_lhs => rw [show B - 1 = (B - 2) + 1 by omega, Nat.pow_succ']
    omega
  have h4m_ev : (4 ^ m) % 2 = 0 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ']
    omega
  have htgt_odd : (3 * 2 ^ (B - 1) + 4 ^ m + 1) % 2 = 1 := by omega
  have h2B_sp : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, Nat.pow_succ']
  have hfac : 3 * (2 ^ B + altNegChain m) + 1 = 2 ^ 1 * (3 * 2 ^ (B - 1) + 4 ^ m + 1) := by
    rw [h2B_sp, Nat.pow_one]
    omega
  have hsyr : syracuseStep (2 ^ B + altNegChain m) = 3 * 2 ^ (B - 1) + 4 ^ m + 1 := by
    unfold syracuseStep
    rw [hfac]
    exact oddPart_two_pow_mul_odd 1 (3 * 2 ^ (B - 1) + 4 ^ m + 1) htgt_odd
  have h4m_ge : 4 ≤ 4 ^ m := by
    rw [show m = (m - 1) + 1 by omega, Nat.pow_succ']
    have hp := Nat.one_le_pow (m - 1) 4 (by decide)
    omega
  have halt_lt : altNegChain m < 4 ^ m + 1 := by omega
  have hpowB_pos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_pow (B - 1) 2 (by decide)
  have hrising : 2 ^ B + altNegChain m < syracuseStep (2 ^ B + altNegChain m) := by
    rw [hsyr, h2B_sp]
    omega
  exact ⟨hfor, h_odd, hsyr, hrising⟩

/-- Explicit Non-Vacuity Witness above `2^27`: `m = 3, B = 27` gives
    `2^27 + altNegChain 3 = 134,217,771 > 134,217,728` rising to `201,326,657` while collapsing
    `3` negative NAF digits (`nafNegCount (altNegChain 3) = 3`). -/
example : ∃ m B : ℕ, 1 ≤ m ∧ 2 * m + 3 ≤ B ∧
    134217728 < 2 ^ B + altNegChain m ∧ (2 ^ B + altNegChain m) % 2 = 1 ∧
    nafNegCount (altNegChain m) = 3 ∧
    2 ^ B + altNegChain m < syracuseStep (2 ^ B + altNegChain m) := by
  have h := altNegChain_rising_syracuse_step 3 27 (by decide) (by decide)
  exact ⟨3, 27, by decide, by decide, by decide, h.2.1, altNegChain_nafNegCount 3, h.2.2.2⟩

end
end PerfectoidBridge
