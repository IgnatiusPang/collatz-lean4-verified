import PerfectoidBridge.LogarithmicDensity
import CollatzLean.ProfiniteTowerMod3Pow
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.ZMod.Basic

namespace PerfectoidBridge

open scoped BigOperators
open CollatzLean

noncomputable section

/-!
# Track 2 (Part 2): `(ℤ/3^kℤ)ˣ` Complex Fourier Character & Mixing Bridge

Bridges the algebraic `3`-adic Syracuse Markov tower in `UniversalMod3PowMixing.lean` and
`UniversalHaarShift.lean` to Mathlib's additive complex characters `AddChar (ZMod (3 ^ k)) ℂ`:

1. **Unit-Circle Character Bounds & Orthogonality (`addChar_zmod_norm_eq_one`,
   `addChar_zmod_orthogonality`):**
   Every `ψ : AddChar (ZMod m) ℂ` takes values on `S¹ ⊂ ℂ` and satisfies discrete Fourier
   orthogonality `∑ x : ZMod m, ψ x = m` if `ψ = 0`, else `0`.
2. **`ℓ¹`–`L^∞` Fourier Character Duality (`norm_charPairingMod3Pow_le_l1NormInt`):**
   Pairs any signed distribution `d` indexed by `unitsMod3Pow k` against `ZMod (3 ^ k) → ℂ`
   and bounds `‖charPairingMod3Pow k ψ d‖ ≤ l1NormInt d`.
3. **Universal Exponential Fourier Character Decay (`universal_mod3pow_character_decay`,
   `universal_mod3pow_normalized_character_decay`):**
   For every `3`-adic level `k ≥ 2`, every character `ψ : AddChar (ZMod (3 ^ k)) ℂ`, and every
   zero-sum signed measure `d`, `t` Syracuse steps contract `‖⟨ψ, W_k^t d⟩‖ / R^t` geometrically
   by `(C / (2 * R)) ^ t` with `0 ≤ C / (2 * R) < 1`.
4. **Complex `8 : 1` Uniform Haar Non-Stationarity (`universal_mod3pow_complex_eight_to_one_skew`):**
   Lifts the `8 : 1` skew (`y = 2` vs `y = 7`) across all `3^k` (`k ≥ 2`) to `ℂ`, proving the
   dipole cancellation identity and strict non-vanishing on balanced `±1` observables.
-/

theorem addChar_nsmul_eq_pow {A : Type*} [AddMonoid A] (ψ : AddChar A ℂ) (n : ℕ) (x : A) :
    ψ (n • x) = (ψ x) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [succ_nsmul, AddChar.map_add_eq_mul, ih, pow_succ]

theorem addChar_zmod_pow_eq_one {m : ℕ} (ψ : AddChar (ZMod m) ℂ) (x : ZMod m) :
    (ψ x) ^ m = 1 := by
  rw [← addChar_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- Every complex additive character on `ZMod m` (`m ≥ 1`) takes values on the unit circle `‖ψ x‖ = 1`. -/
theorem addChar_zmod_norm_eq_one {m : ℕ} (hm : 1 ≤ m) (ψ : AddChar (ZMod m) ℂ) (x : ZMod m) :
    ‖ψ x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (addChar_zmod_pow_eq_one ψ x) (by omega)

/-- Discrete Fourier character orthogonality over `ZMod m`. -/
theorem addChar_zmod_orthogonality {m : ℕ} [NeZero m] (ψ : AddChar (ZMod m) ℂ)
    [Decidable (ψ = 0)] :
    (∑ x : ZMod m, ψ x) = if ψ = 0 then (m : ℂ) else 0 := by
  rw [AddChar.sum_eq_ite, ZMod.card]

/-- Complex pairing of an observable `g : ZMod m → ℂ` against a residue-list / signed-weight pair. -/
def pairingList {m : ℕ} (g : ZMod m → ℂ) : List ℕ → List Int → ℂ
  | [], _ => 0
  | _, [] => 0
  | u :: us, c :: cs => (c : ℂ) * g (u : ZMod m) + pairingList g us cs

/-- Observable pairing on `(ℤ/3^kℤ)ˣ` indexed by `unitsMod3Pow k`. -/
def pairingMod3Pow (k : ℕ) (g : ZMod (3 ^ k) → ℂ) (d : List Int) : ℂ :=
  pairingList g (unitsMod3Pow k) d

/-- Complex additive-character Fourier pairing `⟨ψ, d⟩` on `(ℤ/3^kℤ)ˣ`. -/
def charPairingMod3Pow (k : ℕ) (ψ : AddChar (ZMod (3 ^ k)) ℂ) (d : List Int) : ℂ :=
  pairingMod3Pow k (fun z => ψ z) d

theorem pairingList_const_one {m : ℕ} (us : List ℕ) (d : List Int) (hlen : d.length ≤ us.length) :
    pairingList (m := m) (fun _ => 1) us d = (sumInt d : ℂ) := by
  induction d generalizing us with
  | nil =>
    cases us <;> simp [pairingList, sumInt]
  | cons c cs ih =>
    cases us with
    | nil =>
      simp at hlen
    | cons u us' =>
      simp only [List.length_cons] at hlen
      simp only [pairingList, sumInt, Int.cast_add, mul_one]
      rw [ih us' (by omega)]

private theorem abs_intCast_eq_natAbs_real (c : ℤ) : |(c : ℝ)| = (c.natAbs : ℝ) := by
  cases c with
  | ofNat n =>
    simpa using abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  | negSucc n =>
    have h1 : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    have h2 : (Int.negSucc n).natAbs = n + 1 := rfl
    rw [h1, h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]

/-- `ℓ¹`–`L^∞` duality bound for any bounded observable `‖g z‖ ≤ 1` on `ZMod m`. -/
theorem norm_pairingList_le_l1NormInt {m : ℕ} (g : ZMod m → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1)
    (us : List ℕ) (d : List Int) :
    ‖pairingList g us d‖ ≤ (l1NormInt d : ℝ) := by
  induction us generalizing d with
  | nil =>
    simp [pairingList]
  | cons u us' ih =>
    cases d with
    | nil =>
      simp [pairingList, l1NormInt]
    | cons c cs =>
      simp only [pairingList, l1NormInt, Nat.cast_add]
      have hc_norm : ‖(c : ℂ) * g (u : ZMod m)‖ ≤ (c.natAbs : ℝ) := by
        rw [norm_mul, Complex.norm_intCast, abs_intCast_eq_natAbs_real]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _)
      exact le_trans (norm_add_le _ _) (add_le_add hc_norm (ih cs))

/-- Every Fourier coefficient `⟨ψ, d⟩` of a signed measure `d` on `(ℤ/3^kℤ)ˣ` satisfies
    `‖charPairingMod3Pow k ψ d‖ ≤ l1NormInt d`. -/
theorem norm_charPairingMod3Pow_le_l1NormInt (k : ℕ) (ψ : AddChar (ZMod (3 ^ k)) ℂ)
    (d : List Int) :
    ‖charPairingMod3Pow k ψ d‖ ≤ (l1NormInt d : ℝ) := by
  unfold charPairingMod3Pow pairingMod3Pow
  refine norm_pairingList_le_l1NormInt (fun z => ψ z) (fun z => ?_) (unitsMod3Pow k) d
  exact le_of_eq (addChar_zmod_norm_eq_one (Nat.one_le_pow k 3 (by decide)) ψ z)

/-- Universal `(ℤ/3^kℤ)ˣ` Exponential Fourier Character Decay (`∀ k ≥ 2`):
    across every `3`-adic level `k ≥ 2`, every character `ψ : AddChar (ZMod (3 ^ k)) ℂ`, and every
    zero-sum signed measure `d`, `2^t * ‖⟨ψ, W_k^t d⟩‖ ≤ C^t * l1NormInt d`. -/
theorem universal_mod3pow_character_decay (k t : ℕ) (hk : 2 ≤ k)
    (ψ : AddChar (ZMod (3 ^ k)) ℂ) (d : List Int)
    (hd_len : d.length = 2 * 3 ^ (k - 1)) (hzero : sumInt d = 0) :
    let R : ℕ := 2 ^ (2 * 3 ^ (k - 1)) - 1
    let C : ℕ := 2 * R - 4 * 3 ^ (k - 1)
    C < 2 * R ∧
    (2 : ℝ) ^ t * ‖charPairingMod3Pow k ψ (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d)‖ ≤
      (C : ℝ) ^ t * (l1NormInt d : ℝ) := by
  have htv := universal_mod3pow_exponential_tv_decay k t hk d hd_len hzero
  dsimp only at htv ⊢
  refine ⟨htv.1, ?_⟩
  have hpair := norm_charPairingMod3Pow_le_l1NormInt k ψ
    (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d)
  have h2t_nn : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
  have hleft :
      (2 : ℝ) ^ t *
          ‖charPairingMod3Pow k ψ (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d)‖ ≤
        (2 : ℝ) ^ t * (l1NormInt (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d) : ℝ) :=
    mul_le_mul_of_nonneg_left hpair h2t_nn
  have hright :
      (2 : ℝ) ^ t * (l1NormInt (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d) : ℝ) ≤
        ((2 * (2 ^ (2 * 3 ^ (k - 1)) - 1) - 4 * 3 ^ (k - 1) : ℕ) : ℝ) ^ t * (l1NormInt d : ℝ) := by
    exact_mod_cast htv.2
  exact le_trans hleft hright

/-- Normalized Geometric Character Decay (`∀ k ≥ 2`):
    dividing by the constant row-sum `R^t` gives explicit contraction ratio `0 ≤ C / (2R) < 1`
    and `‖⟨ψ, W_k^t d⟩‖ / R^t ≤ (C / (2R))^t * l1NormInt d`. -/
theorem universal_mod3pow_normalized_character_decay (k t : ℕ) (hk : 2 ≤ k)
    (ψ : AddChar (ZMod (3 ^ k)) ℂ) (d : List Int)
    (hd_len : d.length = 2 * 3 ^ (k - 1)) (hzero : sumInt d = 0) :
    let R : ℕ := 2 ^ (2 * 3 ^ (k - 1)) - 1
    let C : ℕ := 2 * R - 4 * 3 ^ (k - 1)
    0 ≤ (C : ℝ) / (2 * (R : ℝ)) ∧
    (C : ℝ) / (2 * (R : ℝ)) < 1 ∧
    ‖charPairingMod3Pow k ψ (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d)‖ / (R : ℝ) ^ t ≤
      ((C : ℝ) / (2 * (R : ℝ))) ^ t * (l1NormInt d : ℝ) := by
  have hdec := universal_mod3pow_character_decay k t hk ψ d hd_len hzero
  dsimp only at hdec ⊢
  set R : ℕ := 2 ^ (2 * 3 ^ (k - 1)) - 1
  set C : ℕ := 2 * R - 4 * 3 ^ (k - 1)
  have h3_ge : 3 ≤ 3 ^ (k - 1) := by
    have h1 : 1 ≤ k - 1 := by omega
    calc
      3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) h1
  have h2_ge : 64 ≤ 2 ^ (2 * 3 ^ (k - 1)) := by
    have hphi : 6 ≤ 2 * 3 ^ (k - 1) := by omega
    have h64 : (2 : ℕ) ^ 6 = 64 := rfl
    rw [← h64]
    exact Nat.pow_le_pow_right (by decide) hphi
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 1 ≤ R := by dsimp [R]; omega
    exact_mod_cast this
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by linarith
  have hratio_nn : 0 ≤ (C : ℝ) / (2 * (R : ℝ)) := div_nonneg (Nat.cast_nonneg C) (le_of_lt h2R_pos)
  have hratio_lt : (C : ℝ) / (2 * (R : ℝ)) < 1 := by
    rw [div_lt_one h2R_pos]
    exact_mod_cast hdec.1
  have h2Rt_pos : (0 : ℝ) < (2 : ℝ) ^ t * (R : ℝ) ^ t := by positivity
  have hbound :
      ‖charPairingMod3Pow k ψ (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d)‖ /
          (R : ℝ) ^ t ≤
        ((C : ℝ) / (2 * (R : ℝ))) ^ t * (l1NormInt d : ℝ) := by
    have hmul := div_le_div_of_nonneg_right hdec.2 (le_of_lt h2Rt_pos)
    have hleft :
        ((2 : ℝ) ^ t *
            ‖charPairingMod3Pow k ψ
              (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d)‖) /
            ((2 : ℝ) ^ t * (R : ℝ) ^ t) =
          ‖charPairingMod3Pow k ψ
              (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d)‖ /
            (R : ℝ) ^ t := by
      have h2t_ne : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
      have hRt_ne : (R : ℝ) ^ t ≠ 0 := pow_ne_zero t (ne_of_gt hR_pos)
      field_simp
    have hright :
        ((C : ℝ) ^ t * (l1NormInt d : ℝ)) / ((2 : ℝ) ^ t * (R : ℝ) ^ t) =
          ((C : ℝ) / (2 * (R : ℝ))) ^ t * (l1NormInt d : ℝ) := by
      rw [div_pow, mul_pow]
      have h2t_ne : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
      have hRt_ne : (R : ℝ) ^ t ≠ 0 := pow_ne_zero t (ne_of_gt hR_pos)
      field_simp
    rw [hleft, hright] at hmul
    exact hmul
  exact ⟨hratio_nn, hratio_lt, hbound⟩

/-- Universal Complex `8 : 1` Uniform Haar Non-Stationarity Identity (`∀ k ≥ 2`):
    uniform Haar pushforward satisfies the exact `8 : 1` complex identity on `(2, 7)`
    and strictly non-vanishing balanced amplitude `7 * push(k, 7) ≠ 0`. -/
theorem universal_mod3pow_complex_eight_to_one_skew (k : ℕ) (hk : 2 ≤ k) :
    (syracUniformPushMod3Pow k 2 : ℂ) = 8 * (syracUniformPushMod3Pow k 7 : ℂ) ∧
    (syracUniformPushMod3Pow k 2 : ℂ) - (syracUniformPushMod3Pow k 7 : ℂ) =
      7 * (syracUniformPushMod3Pow k 7 : ℂ) ∧
    (syracUniformPushMod3Pow k 2 : ℂ) - (syracUniformPushMod3Pow k 7 : ℂ) ≠ 0 := by
  have hskew := universal_mod3pow_eight_to_one_skew k hk
  have hskewC : (syracUniformPushMod3Pow k 2 : ℂ) = 8 * (syracUniformPushMod3Pow k 7 : ℂ) := by
    exact_mod_cast hskew
  have h7pos : 1 ≤ syracUniformPushMod3Pow k 7 := by
    have hcol := universal_mod3pow_colsum_formula k 7 hk
    have hv7 : syracUniformPushMod3Pow 2 (7 % 9) = 15 := by decide
    rw [hv7] at hcol
    have hphi : 6 ≤ 2 * 3 ^ (k - 1) := by
      have h3 : 3 ≤ 3 ^ (k - 1) := by
        have h1 : 1 ≤ k - 1 := by omega
        calc
          3 = 3 ^ 1 := rfl
          _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) h1
      omega
    have h2_ge : 64 ≤ 2 ^ (2 * 3 ^ (k - 1)) := by
      have h64 : (2 : ℕ) ^ 6 = 64 := rfl
      rw [← h64]
      exact Nat.pow_le_pow_right (by decide) hphi
    omega
  have h7ne : (syracUniformPushMod3Pow k 7 : ℂ) ≠ 0 := by exact_mod_cast (by omega : syracUniformPushMod3Pow k 7 ≠ 0)
  have hdiff :
      (syracUniformPushMod3Pow k 2 : ℂ) - (syracUniformPushMod3Pow k 7 : ℂ) =
        7 * (syracUniformPushMod3Pow k 7 : ℂ) := by
    rw [hskewC]
    ring
  refine ⟨hskewC, hdiff, ?_⟩
  rw [hdiff]
  exact mul_ne_zero (by norm_num) h7ne

end

end PerfectoidBridge
