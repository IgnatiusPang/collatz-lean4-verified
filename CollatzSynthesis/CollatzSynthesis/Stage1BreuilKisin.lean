import CollatzLean.FunctionField
import CollatzLean.CarryDynamics
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace CollatzSynthesis

open Polynomial CollatzLean

noncomputable section

/-!
# Stage 1: Breuil–Kisin `(ℤ[X], (X - 2))` Deformation of Collatz

Lifts natural numbers to canonical `{0, 1}`-coefficient polynomials `binPoly n ∈ ℤ[X]` inside the
Breuil–Kisin deformation ring `ℤ[X]` bridging:
- **Modulo `(X - 2)` (`eval 2`):** ordinary integer arithmetic and `collatzStep` over `ℤ`;
- **Modulo `(2)` (`map (Int.castRingHom (ZMod 2))`):** carry-free arithmetic in `𝔽₂[X]` and
  `polyCollatzStep` (`FunctionField.lean`, where `poly_collatz_conjecture` holds globally);
- **Eisenstein carry polynomial `bkCarryPoly n`:** satisfies
  `bkOddRaw (binPoly n) - binPoly (3 * n + 1) = (2 - X) * bkCarryPoly n`
  and evaluates at `X = 1` to `(syracuseCarries n : ℤ)`, recovering `syracuse_popcount_balance`.
-/

/-- Canonical `{0, 1}`-coefficient Breuil–Kisin lift `binPoly n ∈ ℤ[X]` of `n : ℕ`. -/
def binPoly (n : ℕ) : Polynomial ℤ :=
  if _hn : n = 0 then 0
  else Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2)
termination_by n
decreasing_by omega

@[simp]
theorem binPoly_zero : binPoly 0 = 0 := by
  rw [binPoly]; simp

theorem binPoly_step {n : ℕ} (hn : 0 < n) :
    binPoly n = Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2) := by
  rw [binPoly]
  simp [Nat.ne_of_gt hn]

@[simp]
theorem binPoly_one : binPoly 1 = 1 := by
  rw [binPoly_step (by omega)]
  simp

theorem binPoly_two_mul (n : ℕ) : binPoly (2 * n) = Polynomial.X * binPoly n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [binPoly_step (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]

theorem binPoly_two_mul_add_one (n : ℕ) :
    binPoly (2 * n + 1) = 1 + Polynomial.X * binPoly n := by
  rw [binPoly_step (by omega)]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [hm, hd]

/-- Every coefficient of `binPoly n` lies in `{0, 1}`. -/
theorem binPoly_coeff_zero_or_one (n k : ℕ) :
    (binPoly n).coeff k = 0 ∨ (binPoly n).coeff k = 1 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [binPoly_step hn]
      cases k with
      | zero =>
        simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · left; simp [h0]
        · right; simp [h1]
      | succ k =>
        simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
        exact ih (n / 2) (by omega) k

/-- Specialization modulo `(X - 2)`: evaluating `binPoly n` at `X = 2` recovers `(n : ℤ)`. -/
@[simp]
theorem eval_two_binPoly (n : ℕ) : (binPoly n).eval 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [binPoly_step hn, eval_add, eval_C, eval_mul, eval_X, ih (n / 2) (by omega)]
      have hdm := Nat.div_add_mod n 2
      omega

/-- Specialization at `X = 1` recovers binary Hamming weight `(popcount n : ℤ)`. -/
@[simp]
theorem eval_one_binPoly (n : ℕ) : (binPoly n).eval 1 = (popcount n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [popcount_zero]
    · rw [binPoly_step hn, eval_add, eval_C, eval_mul, eval_X, ih (n / 2) (by omega),
        popcount_step n hn]
      omega

/-- Raw odd Breuil–Kisin lift `(X + 1) * P + 1` in `ℤ[X]`. -/
def bkOddRaw (P : Polynomial ℤ) : Polynomial ℤ :=
  (Polynomial.X + 1) * P + 1

/-- At `X = 2`, `bkOddRaw (binPoly n)` specializes to `3n + 1`. -/
theorem eval_two_bkOddRaw (n : ℕ) : (bkOddRaw (binPoly n)).eval 2 = (3 * n + 1 : ℤ) := by
  simp only [bkOddRaw, eval_add, eval_mul, eval_X, eval_one, eval_two_binPoly]
  ring

/-- Simultaneous `ℤ[X]` Collatz step on canonical lifts: `P / X` on even `n`, `bkOddRaw P` on odd `n`. -/
def bkCollatzStep (n : ℕ) : Polynomial ℤ :=
  if n % 2 = 0 then binPoly (n / 2) else bkOddRaw (binPoly n)

/-- Specialization of `bkCollatzStep n` at `X = 2` is the integer `collatzStep n`. -/
theorem eval_two_bkCollatzStep (n : ℕ) :
    (bkCollatzStep n).eval 2 = (collatzStep n : ℤ) := by
  unfold bkCollatzStep collatzStep
  split_ifs
  · simp
  · simp [eval_two_bkOddRaw]

/-- Reduction map `ℤ[X] →+* (ZMod 2)[X]` modulo `(2)`. -/
def modTwoPoly : Polynomial ℤ →+* Polynomial (ZMod 2) :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

@[simp]
theorem modTwoPoly_X : modTwoPoly Polynomial.X = Polynomial.X := by
  simp [modTwoPoly]

theorem modTwoPoly_binPoly_step {n : ℕ} (hn : 0 < n) :
    modTwoPoly (binPoly n) =
      Polynomial.C ((n % 2 : ℕ) : ZMod 2) + Polynomial.X * modTwoPoly (binPoly (n / 2)) := by
  rw [binPoly_step hn, map_add, map_mul, modTwoPoly_X]
  simp only [map_natCast]

/-- Binary addition in `𝔽₂[X]` matches carry-free polynomial addition `f2Add` (`FunctionField.lean`). -/
theorem modTwoPoly_binPoly_add (a b : ℕ) :
    modTwoPoly (binPoly a) + modTwoPoly (binPoly b) = modTwoPoly (binPoly (f2Add a b)) := by
  have main : ∀ S a b : ℕ, a + b = S →
      modTwoPoly (binPoly a) + modTwoPoly (binPoly b) = modTwoPoly (binPoly (f2Add a b)) := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro a b hS
      by_cases hab : a = b
      · subst hab
        rw [f2Add_self, binPoly_zero, map_zero]
        exact CharTwo.add_self_eq_zero (modTwoPoly (binPoly a))
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp [f2Add_zero_left]
        · rcases Nat.eq_zero_or_pos b with rfl | hb
          · simp [f2Add_zero_right]
          · have hf_ne : f2Add a b ≠ 0 := fun hz => hab ((f2Add_eq_zero_iff a b).mp hz)
            have hf_pos : 0 < f2Add a b := Nat.pos_of_ne_zero hf_ne
            rw [modTwoPoly_binPoly_step ha, modTwoPoly_binPoly_step hb,
              modTwoPoly_binPoly_step hf_pos, f2Add_mod_two, f2Add_div_two]
            have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
            have hc : (Polynomial.C ((a % 2 : ℕ) : ZMod 2) +
                Polynomial.C ((b % 2 : ℕ) : ZMod 2)) =
                Polynomial.C (((a + b) % 2 : ℕ) : ZMod 2) := by
              rw [← map_add]
              congr 1
              norm_cast
              exact (ZMod.natCast_eq_natCast_iff (a % 2 + b % 2) ((a + b) % 2) 2).mpr
                (by simp [Nat.ModEq])
            calc
              (Polynomial.C ((a % 2 : ℕ) : ZMod 2) + Polynomial.X * modTwoPoly (binPoly (a / 2))) +
                  (Polynomial.C ((b % 2 : ℕ) : ZMod 2) + Polynomial.X * modTwoPoly (binPoly (b / 2)))
                  = (Polynomial.C ((a % 2 : ℕ) : ZMod 2) + Polynomial.C ((b % 2 : ℕ) : ZMod 2)) +
                    Polynomial.X * (modTwoPoly (binPoly (a / 2)) + modTwoPoly (binPoly (b / 2))) := by
                      ring
              _ = Polynomial.C (((a + b) % 2 : ℕ) : ZMod 2) +
                    Polynomial.X * modTwoPoly (binPoly (f2Add (a / 2) (b / 2))) := by
                      rw [hc, hih]
  exact main (a + b) a b rfl

/-- Simultaneous specialization modulo `(2)`: `modTwoPoly (bkCollatzStep n)` equals the
    canonical `𝔽₂[X]` lift of `polyCollatzStep n` (`FunctionField.lean`). -/
theorem modTwoPoly_bkCollatzStep (n : ℕ) :
    modTwoPoly (bkCollatzStep n) = modTwoPoly (binPoly (polyCollatzStep n)) := by
  unfold bkCollatzStep polyCollatzStep
  split_ifs
  · rfl
  · unfold bkOddRaw
    have h1 : modTwoPoly ((Polynomial.X + 1) * binPoly n + 1) =
        (modTwoPoly (binPoly (2 * n)) + modTwoPoly (binPoly n)) + modTwoPoly (binPoly 1) := by
      rw [binPoly_two_mul, binPoly_one]
      simp only [map_add, map_mul, modTwoPoly_X, map_one]
      ring
    rw [h1, modTwoPoly_binPoly_add (2 * n) n, modTwoPoly_binPoly_add (f2Add (2 * n) n) 1]

/-- Recursive binary carry polynomial in `ℤ[X]`: accumulates the `(2 - X)` quotient generated
    when re-normalizing `binPoly a + binPoly b` back to `{0, 1}` coefficients. -/
def bkAddCarry (a b : ℕ) : Polynomial ℤ :=
  if _h : a = 0 ∨ b = 0 then 0
  else
    let q := (a % 2 + b % 2) / 2
    Polynomial.C (q : ℤ) +
      Polynomial.X * (bkAddCarry (a / 2) (b / 2) + bkAddCarry (a / 2 + b / 2) q)
termination_by a + b
decreasing_by
  all_goals omega

@[simp]
theorem bkAddCarry_zero_left (b : ℕ) : bkAddCarry 0 b = 0 := by
  rw [bkAddCarry]; simp

@[simp]
theorem bkAddCarry_zero_right (a : ℕ) : bkAddCarry a 0 = 0 := by
  rw [bkAddCarry]; simp

theorem bkAddCarry_step {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    bkAddCarry a b =
      Polynomial.C (((a % 2 + b % 2) / 2 : ℕ) : ℤ) +
        Polynomial.X *
          (bkAddCarry (a / 2) (b / 2) + bkAddCarry (a / 2 + b / 2) ((a % 2 + b % 2) / 2)) := by
  rw [bkAddCarry]
  simp [Nat.ne_of_gt ha, Nat.ne_of_gt hb]

/-- Breuil–Kisin Eisenstein `(2 - X)`-Carry Identity for Binary Addition:
    `binPoly a + binPoly b - binPoly (a + b) = (2 - X) * bkAddCarry a b`. -/
theorem binPoly_add_sub_eq_eisenstein (a b : ℕ) :
    binPoly a + binPoly b - binPoly (a + b) = (2 - Polynomial.X) * bkAddCarry a b := by
  have main : ∀ S a b : ℕ, a + b = S →
      binPoly a + binPoly b - binPoly (a + b) = (2 - Polynomial.X) * bkAddCarry a b := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro a b hS
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp
        · have hab : 0 < a + b := by omega
          set q := (a % 2 + b % 2) / 2 with hq_def
          have ih1 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
          have ih2 := ih ((a / 2 + b / 2) + q) (by omega) (a / 2 + b / 2) q rfl
          have hq_poly : binPoly q = Polynomial.C (q : ℤ) := by
            have hq_le : q = 0 ∨ q = 1 := by omega
            rcases hq_le with h0 | h1
            · simp [h0]
            · simp [h1]
          have hdiv : (a + b) / 2 = a / 2 + b / 2 + q := by omega
          have hc_mod : Polynomial.C ((a % 2 : ℕ) : ℤ) + Polynomial.C ((b % 2 : ℕ) : ℤ) -
              Polynomial.C (((a + b) % 2 : ℕ) : ℤ) = 2 * Polynomial.C (q : ℤ) := by
            rw [← map_add, ← map_sub]
            have h2C : (2 : Polynomial ℤ) * Polynomial.C (q : ℤ) = Polynomial.C (2 * (q : ℤ)) := by
              simp [map_mul]
            rw [h2C]
            congr 1
            omega
          rw [binPoly_step ha, binPoly_step hb, binPoly_step hab, hdiv, bkAddCarry_step ha hb]
          have hsub1 : binPoly (a / 2) + binPoly (b / 2) =
              binPoly (a / 2 + b / 2) + (2 - Polynomial.X) * bkAddCarry (a / 2) (b / 2) := by
            linear_combination ih1
          have hsub2 : binPoly (a / 2 + b / 2 + q) =
              binPoly (a / 2 + b / 2) + Polynomial.C (q : ℤ) -
                (2 - Polynomial.X) * bkAddCarry (a / 2 + b / 2) q := by
            rw [← hq_poly]
            linear_combination -ih2
          calc
            (Polynomial.C ((a % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (a / 2)) +
                (Polynomial.C ((b % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (b / 2)) -
                (Polynomial.C (((a + b) % 2 : ℕ) : ℤ) +
                  Polynomial.X * binPoly (a / 2 + b / 2 + q))
                = (Polynomial.C ((a % 2 : ℕ) : ℤ) + Polynomial.C ((b % 2 : ℕ) : ℤ) -
                    Polynomial.C (((a + b) % 2 : ℕ) : ℤ)) +
                    Polynomial.X * (binPoly (a / 2) + binPoly (b / 2)) -
                    Polynomial.X * binPoly (a / 2 + b / 2 + q) := by ring
            _ = 2 * Polynomial.C (q : ℤ) +
                  Polynomial.X * (binPoly (a / 2 + b / 2) +
                    (2 - Polynomial.X) * bkAddCarry (a / 2) (b / 2)) -
                  Polynomial.X * (binPoly (a / 2 + b / 2) + Polynomial.C (q : ℤ) -
                    (2 - Polynomial.X) * bkAddCarry (a / 2 + b / 2) q) := by
                      rw [hc_mod, hsub1, hsub2]
            _ = (2 - Polynomial.X) * (Polynomial.C (q : ℤ) +
                  Polynomial.X * (bkAddCarry (a / 2) (b / 2) +
                    bkAddCarry (a / 2 + b / 2) q)) := by ring
  exact main (a + b) a b rfl

/-- Evaluating `bkAddCarry a b` at `X = 1` recovers exact carry count `addCarries a b`. -/
@[simp]
theorem eval_one_bkAddCarry (a b : ℕ) : (bkAddCarry a b).eval 1 = (addCarries a b : ℤ) := by
  have main : ∀ S a b : ℕ, a + b = S → (bkAddCarry a b).eval 1 = (addCarries a b : ℤ) := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro a b hS
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [addCarries_zero_left]
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp [addCarries_zero_right]
        · rw [bkAddCarry_step ha hb, addCarries_step a b ha hb]
          have ih1 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
          have ih2 := ih (a / 2 + b / 2 + (a % 2 + b % 2) / 2) (by omega)
            (a / 2 + b / 2) ((a % 2 + b % 2) / 2) rfl
          simp only [eval_add, eval_C, eval_mul, eval_X, one_mul, ih1, ih2]
          push_cast
          ring
  exact main (a + b) a b rfl

/-- Every coefficient of `bkAddCarry a b` is non-negative. -/
theorem bkAddCarry_coeff_nonneg (a b k : ℕ) : 0 ≤ (bkAddCarry a b).coeff k := by
  have main : ∀ S a b : ℕ, a + b = S → ∀ k, 0 ≤ (bkAddCarry a b).coeff k := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro a b hS k
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp
        · rw [bkAddCarry_step ha hb]
          cases k with
          | zero =>
            simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
            positivity
          | succ k =>
            simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
            have h1 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl k
            have h2 := ih (a / 2 + b / 2 + (a % 2 + b % 2) / 2) (by omega)
              (a / 2 + b / 2) ((a % 2 + b % 2) / 2) rfl k
            omega
  exact main (a + b) a b rfl k

/-- Total Eisenstein `(2 - X)`-carry polynomial for the odd Collatz step `3n + 1`. -/
def bkCarryPoly (n : ℕ) : Polynomial ℤ :=
  bkAddCarry (2 * n) n + bkAddCarry (3 * n) 1

/-- Breuil–Kisin Eisenstein Decomposition of an Odd Collatz Step:
    `bkOddRaw (binPoly n) - binPoly (3 * n + 1) = (2 - X) * bkCarryPoly n`. -/
theorem bkOddRaw_sub_binPoly_eq_eisenstein (n : ℕ) :
    bkOddRaw (binPoly n) - binPoly (3 * n + 1) = (2 - Polynomial.X) * bkCarryPoly n := by
  have h1 := binPoly_add_sub_eq_eisenstein (2 * n) n
  have h2 := binPoly_add_sub_eq_eisenstein (3 * n) 1
  have h23 : 2 * n + n = 3 * n := by omega
  rw [h23] at h1
  have hraw : bkOddRaw (binPoly n) = binPoly (2 * n) + binPoly n + binPoly 1 := by
    unfold bkOddRaw
    rw [binPoly_two_mul, binPoly_one]
    ring
  unfold bkCarryPoly
  rw [hraw]
  linear_combination h1 + h2

/-- At `X = 1`, `bkCarryPoly n` specializes to `syracuseCarries n` (`CarryDynamics.lean`). -/
@[simp]
theorem eval_one_bkCarryPoly (n : ℕ) :
    (bkCarryPoly n).eval 1 = (syracuseCarries n : ℤ) := by
  unfold bkCarryPoly syracuseCarries
  simp only [eval_add, eval_one_bkAddCarry]
  push_cast
  ring

/-- Evaluating the Eisenstein carry identity at `X = 1` recovers Kummer's Syracuse Hamming-weight
    conservation law (`syracuse_popcount_balance`). -/
theorem bk_eisenstein_at_one_eq_kummer (n : ℕ) :
    2 * (popcount n : ℤ) + 1 - (popcount (3 * n + 1) : ℤ) = (syracuseCarries n : ℤ) := by
  have h := congrArg (Polynomial.eval 1) (bkOddRaw_sub_binPoly_eq_eisenstein n)
  simp only [bkOddRaw, eval_sub, eval_add, eval_mul, eval_X, eval_one, eval_ofNat,
    eval_one_binPoly, eval_one_bkCarryPoly] at h
  linarith

/-- Degree of `binPoly n` is bounded below `d` whenever `n < 2 ^ d` (`1 ≤ d`). -/
theorem natDegree_binPoly_lt {d n : ℕ} (hd : 1 ≤ d) (hn : n < 2 ^ d) :
    (binPoly n).natDegree < d := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [binPoly_step hn_pos]
      have hdiv : n / 2 < 2 ^ d := by
        rw [Nat.pow_succ] at hn
        omega
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have hn1 : n = 1 := by omega
        subst hn1
        simp
      · have ih' := ih hd_pos hdiv
        have hdeg_C : (Polynomial.C ((n % 2 : ℕ) : ℤ)).natDegree ≤ d := by simp
        have hdeg_X : (Polynomial.X * binPoly (n / 2)).natDegree ≤ d := by
          by_cases hz : binPoly (n / 2) = 0
          · simp [hz]
          · rw [Polynomial.natDegree_X_mul hz]
            omega
        have hadd_le := Polynomial.natDegree_add_le
          (Polynomial.C ((n % 2 : ℕ) : ℤ)) (Polynomial.X * binPoly (n / 2))
        omega

/-- Degree of `binPoly n` is exact: `2 ^ natDegree (binPoly n) ≤ n` for `1 ≤ n`. -/
theorem two_pow_natDegree_binPoly_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (binPoly n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [binPoly_step hn]
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
    · have hhalf_pos : 1 ≤ n / 2 := by omega
      have hne : binPoly (n / 2) ≠ 0 := by
        intro hz
        have hev := congrArg (Polynomial.eval 2) hz
        simp only [eval_two_binPoly, eval_zero] at hev
        omega
      have hdeg_eq :
          (Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2)).natDegree =
            (binPoly (n / 2)).natDegree + 1 := by
        have hlt : (Polynomial.C ((n % 2 : ℕ) : ℤ)).natDegree <
            (Polynomial.X * binPoly (n / 2)).natDegree := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_mul hne]
          omega
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_mul hne]
      rw [hdeg_eq, Nat.pow_succ]
      have ih' := ih (n / 2) (by omega) hhalf_pos
      omega

/-- Carry-driven degree growth bound on an odd Collatz step:
    `(binPoly (3 * n + 1)).natDegree ≤ (binPoly n).natDegree + 2`. -/
theorem natDegree_binPoly_three_mul_add_one_le (n : ℕ) :
    (binPoly (3 * n + 1)).natDegree ≤ (binPoly n).natDegree + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hlt : n < 2 ^ ((binPoly n).natDegree + 1) := by
      have h_upper : ∀ m, 1 ≤ m → m < 2 ^ ((binPoly m).natDegree + 1) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hm
          rcases Nat.lt_or_ge m 2 with hm2 | hm2
          · have hm1 : m = 1 := by omega
            subst hm1; simp
          · have hm_half : 1 ≤ m / 2 := by omega
            have hne_m : binPoly (m / 2) ≠ 0 := by
              intro hz
              have hev := congrArg (Polynomial.eval 2) hz
              simp only [eval_two_binPoly, eval_zero] at hev
              omega
            have hdeg_eq : (binPoly m).natDegree = (binPoly (m / 2)).natDegree + 1 := by
              rw [binPoly_step hm]
              have hlt_c : (Polynomial.C ((m % 2 : ℕ) : ℤ)).natDegree <
                  (Polynomial.X * binPoly (m / 2)).natDegree := by
                rw [Polynomial.natDegree_C, Polynomial.natDegree_X_mul hne_m]
                omega
              rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_c,
                Polynomial.natDegree_X_mul hne_m]
            rw [hdeg_eq, Nat.pow_succ]
            have := ihm (m / 2) (by omega) hm_half
            omega
      exact h_upper n hn
    have h3n : 3 * n + 1 < 2 ^ ((binPoly n).natDegree + 3) := by
      have hpow : 2 ^ ((binPoly n).natDegree + 3) = 4 * 2 ^ ((binPoly n).natDegree + 1) := by
        rw [Nat.pow_add]; ring
      omega
    have hlt_deg := natDegree_binPoly_lt (by omega) h3n
    omega

end

end CollatzSynthesis
