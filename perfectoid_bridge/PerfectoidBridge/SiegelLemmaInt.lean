import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Thue–Siegel Integer Pigeonhole Lemma and Determinant Lower Bound

This module formalizes the pigeonhole foundation for Track 1 (effective linear forms in
two logarithms toward `EffectiveLaurent23`):

1. **Positive/negative entry shift trick (`shiftedRow`)**: avoids the naive factor of `2`
   in the image box width for a homogeneous integer linear system `M *ᵥ x = 0`.
2. **General, fractional-exponent, standard, and half-rank Siegel's lemmas**
   (`siegel_pigeonhole_general`, `siegel_lemma_fractional_exponent`,
   `siegel_lemma_int`, `siegel_lemma_half_rank_linear`).
3. **Liouville determinant non-vanishing lower bound**
   (`int_det_abs_ge_one_of_ne_zero`).
-/

namespace PerfectoidBridge

private def posEntry (z : ℤ) : ℕ := z.toNat

private def negEntry (z : ℤ) : ℕ := (-z).toNat

private lemma posEntry_sub_negEntry (z : ℤ) :
    (posEntry z : ℤ) - (negEntry z : ℤ) = z := by
  unfold posEntry negEntry
  omega

private lemma posEntry_add_negEntry (z : ℤ) :
    posEntry z + negEntry z = z.natAbs := by
  unfold posEntry negEntry
  omega

private def shiftedRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (B : ℕ)
    (u : Fin n → Fin (B + 1)) (i : Fin m) : ℤ :=
  ∑ j : Fin n, (M i j * ((u j : ℕ) : ℤ) + (B : ℤ) * (negEntry (M i j) : ℤ))

private lemma shiftedRow_term_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (B : ℕ)
    (u : Fin n → Fin (B + 1)) (i : Fin m) (j : Fin n) :
    M i j * ((u j : ℕ) : ℤ) + (B : ℤ) * (negEntry (M i j) : ℤ) =
      (posEntry (M i j) : ℤ) * ((u j : ℕ) : ℤ) +
        (negEntry (M i j) : ℤ) * ((B : ℤ) - ((u j : ℕ) : ℤ)) := by
  have hsplit := posEntry_sub_negEntry (M i j)
  calc
    M i j * ((u j : ℕ) : ℤ) + (B : ℤ) * (negEntry (M i j) : ℤ)
        = ((posEntry (M i j) : ℤ) - (negEntry (M i j) : ℤ)) * ((u j : ℕ) : ℤ) +
            (B : ℤ) * (negEntry (M i j) : ℤ) := by rw [hsplit]
    _ = (posEntry (M i j) : ℤ) * ((u j : ℕ) : ℤ) +
          (negEntry (M i j) : ℤ) * ((B : ℤ) - ((u j : ℕ) : ℤ)) := by ring

private lemma shiftedRow_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (B : ℕ)
    (u : Fin n → Fin (B + 1)) (i : Fin m) : 0 ≤ shiftedRow M B u i := by
  unfold shiftedRow
  apply Finset.sum_nonneg
  intro j _
  rw [shiftedRow_term_eq]
  have hu : ((u j : ℕ) : ℤ) ≤ (B : ℤ) := by
    exact_mod_cast Nat.lt_succ_iff.mp (u j).isLt
  have h1 : (0 : ℤ) ≤ (posEntry (M i j) : ℤ) * ((u j : ℕ) : ℤ) := by positivity
  have h2 : (0 : ℤ) ≤ (negEntry (M i j) : ℤ) * ((B : ℤ) - ((u j : ℕ) : ℤ)) := by
    apply mul_nonneg (Int.natCast_nonneg _)
    linarith
  linarith

private lemma shiftedRow_le {m n A B : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (hM : ∀ i j, |M i j| ≤ (A : ℤ)) (u : Fin n → Fin (B + 1)) (i : Fin m) :
    shiftedRow M B u i ≤ ((n * A * B : ℕ) : ℤ) := by
  unfold shiftedRow
  have hterm : ∀ j : Fin n,
      M i j * ((u j : ℕ) : ℤ) + (B : ℤ) * (negEntry (M i j) : ℤ) ≤
        (A : ℤ) * (B : ℤ) := by
    intro j
    rw [shiftedRow_term_eq]
    have hu_nonneg : (0 : ℤ) ≤ ((u j : ℕ) : ℤ) := Int.natCast_nonneg _
    have hu_le : ((u j : ℕ) : ℤ) ≤ (B : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (u j).isLt
    have hpos_le : (posEntry (M i j) : ℤ) * ((u j : ℕ) : ℤ) ≤
        (posEntry (M i j) : ℤ) * (B : ℤ) :=
      mul_le_mul_of_nonneg_left hu_le (Int.natCast_nonneg _)
    have hneg_le : (negEntry (M i j) : ℤ) * ((B : ℤ) - ((u j : ℕ) : ℤ)) ≤
        (negEntry (M i j) : ℤ) * (B : ℤ) := by
      apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
      linarith
    have hsum_abs : (posEntry (M i j) : ℤ) + (negEntry (M i j) : ℤ) ≤ (A : ℤ) := by
      unfold posEntry negEntry
      have h2 := hM i j
      rw [abs_le] at h2
      omega
    calc
      (posEntry (M i j) : ℤ) * ((u j : ℕ) : ℤ) +
          (negEntry (M i j) : ℤ) * ((B : ℤ) - ((u j : ℕ) : ℤ))
          ≤ (posEntry (M i j) : ℤ) * (B : ℤ) + (negEntry (M i j) : ℤ) * (B : ℤ) := by
            linarith
      _ = ((posEntry (M i j) : ℤ) + (negEntry (M i j) : ℤ)) * (B : ℤ) := by ring
      _ ≤ (A : ℤ) * (B : ℤ) :=
            mul_le_mul_of_nonneg_right hsum_abs (Int.natCast_nonneg _)
  calc
    ∑ j : Fin n, (M i j * ((u j : ℕ) : ℤ) + (B : ℤ) * (negEntry (M i j) : ℤ))
        ≤ ∑ _j : Fin n, (A : ℤ) * (B : ℤ) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = ((n * A * B : ℕ) : ℤ) := by
        simp [Finset.sum_const]
        ring

/-- General Thue–Siegel pigeonhole lemma for homogeneous integer linear systems `M *ᵥ x = 0`,
using the positive/negative entry shift so each row sum lands in `[0, n * A * B]`. -/
theorem siegel_pigeonhole_general {m n A B : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (_hB : 1 ≤ B) (hM : ∀ i j, |M i j| ≤ (A : ℤ))
    (hcard : (n * A * B + 1) ^ m < (B + 1) ^ n) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ M.mulVec x = 0 ∧ ∀ j, |x j| ≤ (B : ℤ) := by
  let f : (Fin n → Fin (B + 1)) → (Fin m → Fin (n * A * B + 1)) := fun u i =>
    ⟨(shiftedRow M B u i).toNat, by
      have h0 := shiftedRow_nonneg M B u i
      have h1 := shiftedRow_le M hM u i
      omega⟩
  have hlt : Fintype.card (Fin m → Fin (n * A * B + 1)) <
      Fintype.card (Fin n → Fin (B + 1)) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  obtain ⟨u, v, huv, hfu⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun j => ((u j : ℕ) : ℤ) - ((v j : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro hx
    apply huv
    funext j
    have hxj : ((u j : ℕ) : ℤ) - ((v j : ℕ) : ℤ) = 0 := congrFun hx j
    apply Fin.ext
    omega
  · funext i
    have hfi : f u i = f v i := congrFun hfu i
    have hval : (shiftedRow M B u i).toNat = (shiftedRow M B v i).toNat :=
      congrArg Fin.val hfi
    have hu0 := shiftedRow_nonneg M B u i
    have hv0 := shiftedRow_nonneg M B v i
    have hrow : shiftedRow M B u i = shiftedRow M B v i := by omega
    have hdiff : shiftedRow M B u i - shiftedRow M B v i = 0 := sub_eq_zero.mpr hrow
    change (∑ j : Fin n, M i j * (((u j : ℕ) : ℤ) - ((v j : ℕ) : ℤ))) = 0
    calc
      ∑ j : Fin n, M i j * (((u j : ℕ) : ℤ) - ((v j : ℕ) : ℤ))
          = ∑ j : Fin n,
              ((M i j * ((u j : ℕ) : ℤ) + (B : ℤ) * (negEntry (M i j) : ℤ)) -
                (M i j * ((v j : ℕ) : ℤ) + (B : ℤ) * (negEntry (M i j) : ℤ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = shiftedRow M B u i - shiftedRow M B v i := by
            unfold shiftedRow
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 0 := hdiff
  · intro j
    have hu_le : ((u j : ℕ) : ℤ) ≤ (B : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (u j).isLt
    have hv_le : ((v j : ℕ) : ℤ) ≤ (B : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (v j).isLt
    have hu0 : (0 : ℤ) ≤ ((u j : ℕ) : ℤ) := Int.natCast_nonneg _
    have hv0 : (0 : ℤ) ≤ ((v j : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- Fractional-exponent Siegel's lemma: whenever `m ≤ e * (n - m)` with `1 ≤ m < n` and
`1 ≤ e`, there exists a nontrivial integer kernel vector of `M` bounded by `(n * A + 1) ^ e`. -/
theorem siegel_lemma_fractional_exponent {m n A e : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (_he_pos : 1 ≤ e) (he : m ≤ e * (n - m)) (M : Matrix (Fin m) (Fin n) ℤ)
    (hM : ∀ i j, |M i j| ≤ (A : ℤ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ M.mulVec x = 0 ∧ ∀ j, |x j| ≤ ((n * A + 1) ^ e : ℤ) := by
  let B : ℕ := (n * A + 1) ^ e
  have hB : 1 ≤ B := Nat.one_le_pow e (n * A + 1) (Nat.succ_pos _)
  have hstep1 : n * A * B + 1 ≤ (n * A + 1) * B := by
    calc
      n * A * B + 1 ≤ n * A * B + B := Nat.add_le_add_left hB _
      _ = (n * A + 1) * B := by ring
  have hpow1 : (n * A * B + 1) ^ m ≤ ((n * A + 1) * B) ^ m :=
    Nat.pow_le_pow_left hstep1 m
  have hpow2 : (n * A + 1) ^ m ≤ (n * A + 1) ^ (e * (n - m)) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  have hpow_B : (n * A + 1) ^ (e * (n - m)) = B ^ (n - m) := by
    dsimp [B]
    rw [Nat.pow_mul]
  have hmul : (n * A + 1) ^ m * B ^ m ≤ B ^ (n - m) * B ^ m := by
    rw [← hpow_B]
    exact Nat.mul_le_mul_right _ hpow2
  have hexp : B ^ (n - m) * B ^ m = B ^ n := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hmn)]
  have hn_pos : 0 < n := by omega
  have hstrict : B ^ n < (B + 1) ^ n :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self B) (Nat.ne_of_gt hn_pos)
  have hcard : (n * A * B + 1) ^ m < (B + 1) ^ n := by
    calc
      (n * A * B + 1) ^ m ≤ ((n * A + 1) * B) ^ m := hpow1
      _ = (n * A + 1) ^ m * B ^ m := Nat.mul_pow (n * A + 1) B m
      _ ≤ B ^ (n - m) * B ^ m := hmul
      _ = B ^ n := hexp
      _ < (B + 1) ^ n := hstrict
  obtain ⟨x, hx0, hMx, hxb⟩ := siegel_pigeonhole_general M hB hM hcard
  refine ⟨x, hx0, hMx, fun j => ?_⟩
  simpa [B] using hxb j

/-- Classical Thue–Siegel lemma (`e = m`): for `1 ≤ m < n`, there exists a nontrivial
integer kernel vector of `M` with entries bounded by `(n * A + 1) ^ m`. -/
theorem siegel_lemma_int {m n A : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (M : Matrix (Fin m) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (A : ℤ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ M.mulVec x = 0 ∧ ∀ j, |x j| ≤ ((n * A + 1) ^ m : ℤ) := by
  have hsub : 1 ≤ n - m := Nat.sub_pos_of_lt hmn
  have he : m ≤ m * (n - m) := by
    calc
      m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * (n - m) := Nat.mul_le_mul_left m hsub
  exact siegel_lemma_fractional_exponent hm hmn hm he M hM

/-- Half-rank linear-height Siegel lemma (`2 * m ≤ n`, `e = 1`): gives a nontrivial integer
kernel vector with entries linearly bounded by `n * A + 1`. -/
theorem siegel_lemma_half_rank_linear {m n A : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (M : Matrix (Fin m) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (A : ℤ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ M.mulVec x = 0 ∧ ∀ j, |x j| ≤ (n * A + 1 : ℤ) := by
  have hmn : m < n := by omega
  have he : m ≤ 1 * (n - m) := by omega
  simpa using siegel_lemma_fractional_exponent hm hmn (by decide) he M hM

/-- Liouville fundamental integrality gap: any integer square matrix with nonzero
determinant satisfies `1 ≤ |D.det|` both in `ℤ` and after casting entries to `ℝ`. -/
theorem int_det_abs_ge_one_of_ne_zero {L : ℕ} (D : Matrix (Fin L) (Fin L) ℤ)
    (hdet : D.det ≠ 0) :
    (1 : ℤ) ≤ |D.det| ∧ (1 : ℝ) ≤ |((D.map (Int.cast : ℤ → ℝ)).det)| := by
  have hz : (1 : ℤ) ≤ |D.det| := Int.one_le_abs hdet
  refine ⟨hz, ?_⟩
  have hmap : (Int.castRingHom ℝ).mapMatrix D = D.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rfl
  have hdet_cast : ((D.map (Int.cast : ℤ → ℝ)).det) = (D.det : ℝ) := by
    rw [← hmap, ← RingHom.map_det]
    rfl
  rw [hdet_cast, ← Int.cast_abs]
  exact_mod_cast hz

end PerfectoidBridge
