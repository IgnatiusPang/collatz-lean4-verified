import CollatzAnalytic.KoopmanMomentBarrier
import Mathlib.Tactic

/-!
# Phase 58 (Frontier 3): Dedekind–Euclidean Remainder Reciprocity & `c[19]` Coarse Quasi-Cycle Wall (`B-21`)

Formalizes two complementary results linking `wordC` Euclidean division to coarse/approximate
Collatz quasi-orbits (Ulam–Hyers stability vs. exact integer integrality):

1. **Stepwise Quotient Jitter Bounds & Dedekind–Euclidean Remainder Reciprocity
   (`wordQuot_step_even_bounds`, `wordQuot_step_odd_bounds`, `wordRem_odd_sub_even_reciprocity`,
   `ghostWord57_rem_sum_pos`):**
   Writing `wordC S (rotateWord k w) = D * q_k + r_k` with `D = 2^S - 3^A > 0` and `0 ≤ r_k < D`:
   - `w k = false ⇒ 0 ≤ q_k - 2 * q_{k+1} ≤ 1` (`1`-bit truncation noise),
   - `w k = true  ⇒ 0 ≤ 2 * q_{k+1} - 3 * q_k ≤ 3` (bounded `+3` Hyers–Ulam odd jitter),
   - `∑_{O} r_k - ∑_{E} r_k = D * (∑_{E} q_k - ∑_{O} (q_k + 1))`, strictly separating true
     integer cycles (`∑ r_k = 0`) from `ghostWord57` (`∑ r_k = 18`).
2. **Barrier `B-21` — `c[19]` Coarse Integer Quasi-Cycle Wall (`c19FloorOrbit`,
   `c19_coarse_integer_quasi_cycle_barrier`):**
   Taking the floor `n_k := Int.toNat ⌊c19GhostOrbit k⌋` of the positive `c[19]` rational ghost
   orbit yields an explicit `S₁₉`-periodic sequence of integers `n_k > 2^27 = 134,217,728`
   obeying exact halving (`n_{k+1} = n_k / 2`) on all `S₁₉ - A₁₉` even steps and bounded-jitter
   Collatz transitions (`3 n_k ≤ 2 n_{k+1} ≤ 3 n_k + 3`) on all `A₁₉` odd steps, failing exact
   Collatz yet trapping every state potential `V : ℕ → ℝ` (`∑ (V(n_{k+1}) - V(n_k)) = 0`).
-/

namespace CollatzAnalytic.CoarseQuasiOrbitBarrier

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.KoopmanMomentBarrier

/-! ### 1. Euclidean Quotient–Remainder Decomposition & Dedekind Reciprocity -/

/-- Integer Euclidean quotient `q_k = C_k / D` along cyclic shifts of `(S, w)`. -/
def wordQuot (S : ℕ) (w : ℕ → Bool) (k : ℕ) : ℤ :=
  (wordC S (rotateWord k w) : ℤ) / ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)

/-- Integer Euclidean remainder `r_k = C_k % D` along cyclic shifts of `(S, w)`. -/
def wordRem (S : ℕ) (w : ℕ → Bool) (k : ℕ) : ℤ :=
  (wordC S (rotateWord k w) : ℤ) % ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)

private lemma wordC_rotate_periodic {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (k : ℕ) :
    wordC S (rotateWord (k + S) w) = wordC S (rotateWord k w) := by
  have hfn : rotateWord (k + S) w = rotateWord k w := by
    funext j
    dsimp [rotateWord]
    rw [show j + (k + S) = (j + k) + S by omega, h_per (j + k)]
  rw [hfn]

/-- Bounded Ulam–Hyers truncation error (`0 ≤ q_k - 2*q_{k+1} ≤ 1`) on `w k = false` steps. -/
theorem wordQuot_step_even_bounds {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (hD : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)
    (k : ℕ) (he : w k = false) :
    0 ≤ wordQuot S w k - 2 * wordQuot S w (k + 1) ∧
      wordQuot S w k - 2 * wordQuot S w (k + 1) ≤ 1 := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hst := wordC_rotate_step w h_per k
  simp only [he, Bool.false_eq_true, ↓reduceIte] at hst
  have hd0 := Int.mul_ediv_add_emod (wordC S (rotateWord k w) : ℤ) D
  have hd1 := Int.mul_ediv_add_emod (wordC S (rotateWord (k + 1) w) : ℤ) D
  change D * wordQuot S w k + wordRem S w k = (wordC S (rotateWord k w) : ℤ) at hd0
  change D * wordQuot S w (k + 1) + wordRem S w (k + 1) = (wordC S (rotateWord (k + 1) w) : ℤ) at hd1
  have hr0_nn : 0 ≤ wordRem S w k := Int.emod_nonneg _ hD.ne'
  have hr0_lt : wordRem S w k < D := Int.emod_lt_of_pos _ hD
  have hr1_nn : 0 ≤ wordRem S w (k + 1) := Int.emod_nonneg _ hD.ne'
  have hr1_lt : wordRem S w (k + 1) < D := Int.emod_lt_of_pos _ hD
  have hrel : D * (wordQuot S w k - 2 * wordQuot S w (k + 1)) = 2 * wordRem S w (k + 1) - wordRem S w k := by
    linarith
  have hlb : -D < D * (wordQuot S w k - 2 * wordQuot S w (k + 1)) := by linarith
  have hub : D * (wordQuot S w k - 2 * wordQuot S w (k + 1)) < 2 * D := by linarith
  constructor <;> nlinarith

/-- Bounded Ulam–Hyers `+3` jitter (`0 ≤ 2*q_{k+1} - 3*q_k ≤ 3`) on `w k = true` steps. -/
theorem wordQuot_step_odd_bounds {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (hD : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)
    (k : ℕ) (ho : w k = true) :
    0 ≤ 2 * wordQuot S w (k + 1) - 3 * wordQuot S w k ∧
      2 * wordQuot S w (k + 1) - 3 * wordQuot S w k ≤ 3 := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hst := wordC_rotate_step w h_per k
  simp only [ho, ↓reduceIte] at hst
  have hd0 := Int.mul_ediv_add_emod (wordC S (rotateWord k w) : ℤ) D
  have hd1 := Int.mul_ediv_add_emod (wordC S (rotateWord (k + 1) w) : ℤ) D
  change D * wordQuot S w k + wordRem S w k = (wordC S (rotateWord k w) : ℤ) at hd0
  change D * wordQuot S w (k + 1) + wordRem S w (k + 1) = (wordC S (rotateWord (k + 1) w) : ℤ) at hd1
  have hr0_nn : 0 ≤ wordRem S w k := Int.emod_nonneg _ hD.ne'
  have hr0_lt : wordRem S w k < D := Int.emod_lt_of_pos _ hD
  have hr1_nn : 0 ≤ wordRem S w (k + 1) := Int.emod_nonneg _ hD.ne'
  have hr1_lt : wordRem S w (k + 1) < D := Int.emod_lt_of_pos _ hD
  have hrel : D * (2 * wordQuot S w (k + 1) - 3 * wordQuot S w k - 1) =
      3 * wordRem S w k - 2 * wordRem S w (k + 1) := by
    linarith
  have hlb : -2 * D < D * (2 * wordQuot S w (k + 1) - 3 * wordQuot S w k - 1) := by linarith
  have hub : D * (2 * wordQuot S w (k + 1) - 3 * wordQuot S w k - 1) < 3 * D := by linarith
  constructor <;> nlinarith

/-- **Dedekind–Euclidean Remainder Reciprocity Law:**
    for every `S`-periodic parity word `w`,
    `∑_{w_k=true} r_k - ∑_{w_k=false} r_k = D * (∑_{w_k=false} q_k - ∑_{w_k=true} (q_k + 1))`. -/
theorem wordRem_odd_sub_even_reciprocity {S : ℕ} (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) :
    (∑ k ∈ (Finset.range S).filter (fun k => w k = true), wordRem S w k) -
        (∑ k ∈ (Finset.range S).filter (fun k => w k = false), wordRem S w k) =
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) *
        ((∑ k ∈ (Finset.range S).filter (fun k => w k = false), wordQuot S w k) -
          ∑ k ∈ (Finset.range S).filter (fun k => w k = true), (wordQuot S w k + 1)) := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have htel :
      ∑ k ∈ Finset.range S,
          (2 * (wordC S (rotateWord (k + 1) w) : ℤ) - 2 * (wordC S (rotateWord k w) : ℤ)) = 0 := by
    rw [Finset.sum_range_sub (fun k => 2 * (wordC S (rotateWord k w) : ℤ)) S]
    have hS_eq : wordC S (rotateWord S w) = wordC S (rotateWord 0 w) := by
      simpa using wordC_rotate_periodic w h_per 0
    rw [hS_eq, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range S)
    (p := fun k => w k = false)
    (f := fun k => 2 * (wordC S (rotateWord (k + 1) w) : ℤ) - 2 * (wordC S (rotateWord k w) : ℤ))
  rw [htel] at hsplit
  have h_even :
      ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
          (2 * (wordC S (rotateWord (k + 1) w) : ℤ) - 2 * (wordC S (rotateWord k w) : ℤ)) =
        - ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
            (D * wordQuot S w k + wordRem S w k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    have hst := wordC_rotate_step w h_per k
    simp only [hk.2, Bool.false_eq_true, ↓reduceIte] at hst
    have hd := Int.mul_ediv_add_emod (wordC S (rotateWord k w) : ℤ) D
    change D * wordQuot S w k + wordRem S w k = (wordC S (rotateWord k w) : ℤ) at hd
    linarith
  have hf_eq :
      (Finset.range S).filter (fun k => ¬ w k = false) =
        (Finset.range S).filter (fun k => w k = true) := by
    ext k; simp [Bool.not_eq_false]
  have h_odd :
      ∑ k ∈ (Finset.range S).filter (fun k => ¬ w k = false),
          (2 * (wordC S (rotateWord (k + 1) w) : ℤ) - 2 * (wordC S (rotateWord k w) : ℤ)) =
        ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
          (D * (wordQuot S w k + 1) + wordRem S w k) := by
    rw [hf_eq]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    have hst := wordC_rotate_step w h_per k
    simp only [hk.2, ↓reduceIte] at hst
    have hd := Int.mul_ediv_add_emod (wordC S (rotateWord k w) : ℤ) D
    change D * wordQuot S w k + wordRem S w k = (wordC S (rotateWord k w) : ℤ) at hd
    dsimp [D] at hd ⊢
    linarith
  rw [h_even, h_odd] at hsplit
  have he_expand :
      ∑ k ∈ (Finset.range S).filter (fun k => w k = false), (D * wordQuot S w k + wordRem S w k) =
        D * (∑ k ∈ (Finset.range S).filter (fun k => w k = false), wordQuot S w k) +
          ∑ k ∈ (Finset.range S).filter (fun k => w k = false), wordRem S w k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have ho_expand :
      ∑ k ∈ (Finset.range S).filter (fun k => w k = true), (D * (wordQuot S w k + 1) + wordRem S w k) =
        D * (∑ k ∈ (Finset.range S).filter (fun k => w k = true), (wordQuot S w k + 1)) +
          ∑ k ∈ (Finset.range S).filter (fun k => w k = true), wordRem S w k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [he_expand, ho_expand] at hsplit
  linarith

/-- Explicit 4-foil separation on `ghostWord57` (`5/7`):
    Euclidean remainder sum is `18 > 0`, whereas any integer cycle has remainder sum `0`. -/
theorem ghostWord57_rem_sum_pos :
    ∑ k ∈ Finset.range 4, wordRem 4 ghostWord57 k = 18 ∧
      (0 : ℤ) < ∑ k ∈ Finset.range 4, wordRem 4 ghostWord57 k := by
  decide

/-! ### 2. Barrier `B-21`: `c[19]` Coarse Integer Quasi-Cycle Wall Above `2^27` -/

private theorem nat_hpow_eq_core_q (b e : ℕ) :
    b ^ e = @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ, ih]

private theorem conv_lt_of_core_q (b1 e1 b2 e2 : ℕ)
    (h : @LT.lt ℕ instLTNat
      (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b1 e1)
      (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b2 e2)) :
    b1 ^ e1 < b2 ^ e2 := by
  rw [nat_hpow_eq_core_q b1 e1, nat_hpow_eq_core_q b2 e2]
  exact h

private lemma real_exp_sub_one_le_scale_q {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    Real.exp t - 1 ≤ (100 / 99 : ℝ) * t := by
  have h1 := Real.add_one_le_exp (-t)
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hprod : Real.exp t * (1 - t) ≤ 1 := by
    calc
      Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private lemma oneCircuitGhost_gt_134217729_of_bracket {p0 q0 A S : ℕ}
    (hA : 2 ≤ A) (hAS : A < S) (hp0 : 200000000 ≤ p0)
    (hbez : p0 * S = A * q0 + 1) (hlow : 2 ^ q0 < 3 ^ p0) (hhigh : 3 ^ A < 2 ^ S) (k : ℕ) :
    (134217729 : ℚ) < oneCircuitGhost A S k := by
  have hS_ge : 1 ≤ S := by omega
  have hA_ge : 1 ≤ A := by omega
  have hD_int : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
    have hz : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hhigh
    omega
  have hgap_lt : (134217729 : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) < (3 : ℤ) ^ A - (2 : ℤ) ^ A := by
    have hlow_r : (2 : ℝ) ^ q0 < (3 : ℝ) ^ p0 := by exact_mod_cast hlow
    have hhigh_r : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hhigh
    have hlog_low : (q0 : ℝ) * Real.log 2 < (p0 : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log (by positivity) hlow_r
      simpa [Real.log_pow] using hl
    set gap : ℝ := (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3
    have hgap_pos : 0 < gap := by
      have hl := Real.log_lt_log (by positivity) hhigh_r
      simp only [Real.log_pow] at hl
      linarith
    have hbez_r : (p0 : ℝ) * (S : ℝ) - (A : ℝ) * (q0 : ℝ) = 1 := by
      have hb : ((p0 * S : ℕ) : ℝ) = ((A * q0 + 1 : ℕ) : ℝ) := by exact_mod_cast hbez
      push_cast at hb
      linarith
    have hgap_ub : (p0 : ℝ) * gap < Real.log 2 := by
      have hlin : (p0 : ℝ) * gap =
          ((p0 : ℝ) * (S : ℝ) - (A : ℝ) * (q0 : ℝ)) * Real.log 2 -
            (A : ℝ) * ((p0 : ℝ) * Real.log 3 - (q0 : ℝ) * Real.log 2) := by ring
      rw [hbez_r, one_mul] at hlin
      have hA_pos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
      have hdiff : 0 < (p0 : ℝ) * Real.log 3 - (q0 : ℝ) * Real.log 2 := by linarith
      have hprod : 0 < (A : ℝ) * ((p0 : ℝ) * Real.log 3 - (q0 : ℝ) * Real.log 2) :=
        mul_pos hA_pos_r hdiff
      linarith
    have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
    have hp0_r : (200000000 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0
    have hgap_ub2 : gap < (7 / 10 : ℝ) / (200000000 : ℝ) := by nlinarith
    have hexp_gap : Real.exp gap = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      dsimp [gap]
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have hexp_b := real_exp_sub_one_le_scale_q hgap_pos.le (by linarith)
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
    have hdiv : ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A = Real.exp gap - 1 := by
      rw [hexp_gap, sub_div, div_self h3pos.ne']
    have hD_real : (2 : ℝ) ^ S - (3 : ℝ) ^ A ≤ (70 / 99 : ℝ) / 200000000 * (3 : ℝ) ^ A := by
      have hlt2 : Real.exp gap - 1 ≤ (100 / 99 : ℝ) * ((7 / 10 : ℝ) / 200000000) := by linarith
      rw [← hdiv] at hlt2
      have hmul := (div_le_iff₀ h3pos).mp hlt2
      linarith
    have h3_large : (2 : ℝ) ^ A * 9 ≤ (3 : ℝ) ^ A * 4 := by
      have hpow : (2 : ℝ) ^ A * (3 / 2 : ℝ) ^ A = (3 : ℝ) ^ A := by
        rw [← mul_pow]; norm_num
      have h15 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ A := by
        have h15_2 : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
        rw [h15_2]
        exact pow_le_pow_right₀ (by norm_num) hA
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
      nlinarith
    have hreal_ineq :
        (134217729 : ℝ) * ((2 : ℝ) ^ S - (3 : ℝ) ^ A) < (3 : ℝ) ^ A - (2 : ℝ) ^ A := by
      nlinarith
    exact_mod_cast hreal_ineq
  have hnum_ge := oneCircuitNum_ge_zero A S k hA_ge hAS (by exact_mod_cast hhigh)
  rw [oneCircuitNum_zero A S hAS.le hS_ge] at hnum_ge
  have hlt_num : (134217729 : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) < oneCircuitNum A S k := by
    linarith
  have hlt_q : (134217729 : ℚ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℤ) < (oneCircuitNum A S k : ℚ) := by
    exact_mod_cast hlt_num
  have hD_q_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ A := by exact_mod_cast hD_int
  push_cast at hlt_q
  unfold oneCircuitGhost
  exact (lt_div_iff₀ hD_q_pos).mpr hlt_q

private lemma c19GhostOrbit_gt_134217729 (k : ℕ) :
    (134217729 : ℚ) < c19GhostOrbit k :=
  oneCircuitGhost_gt_134217729_of_bracket (p0 := 225644606) (q0 := 357638239)
    (A := 397573379) (S := 630138897)
    (by decide) (by decide) (by decide) (by decide)
    (conv_lt_of_core_q 2 357638239 3 225644606 CollatzLean.conv_225644606_357638239)
    (conv_lt_of_core_q 3 397573379 2 630138897 CollatzLean.conv_397573379_630138897) k

/-- Canonical coarse integer floor projection `⌊c19GhostOrbit k⌋` into `ℕ`. -/
def c19FloorOrbit (k : ℕ) : ℕ :=
  Int.toNat ⌊c19GhostOrbit k⌋

private lemma c19FloorOrbit_cast_bounds (k : ℕ) :
    (134217728 : ℕ) < c19FloorOrbit k ∧
      (c19FloorOrbit k : ℚ) ≤ c19GhostOrbit k ∧
      c19GhostOrbit k < (c19FloorOrbit k : ℚ) + 1 := by
  have hq : (134217729 : ℚ) < c19GhostOrbit k := c19GhostOrbit_gt_134217729 k
  have hfl_ge : (134217729 : ℤ) ≤ ⌊c19GhostOrbit k⌋ := Int.le_floor.mpr (by exact_mod_cast hq.le)
  have hcast : (c19FloorOrbit k : ℤ) = ⌊c19GhostOrbit k⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hnat_gt : 134217728 < c19FloorOrbit k := by omega
  have hlo : (c19FloorOrbit k : ℚ) ≤ c19GhostOrbit k := by
    have h1 : (⌊c19GhostOrbit k⌋ : ℚ) ≤ c19GhostOrbit k := Int.floor_le _
    have h2 : (c19FloorOrbit k : ℚ) = (⌊c19GhostOrbit k⌋ : ℚ) := by exact_mod_cast hcast
    linarith
  have hhi : c19GhostOrbit k < (c19FloorOrbit k : ℚ) + 1 := by
    have h1 : c19GhostOrbit k < (⌊c19GhostOrbit k⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    have h2 : (c19FloorOrbit k : ℚ) = (⌊c19GhostOrbit k⌋ : ℚ) := by exact_mod_cast hcast
    linarith
  exact ⟨hnat_gt, hlo, hhi⟩

private lemma allOddSteps_and_iter_of_eq_q (a y n : ℕ)
    (h : 2 ^ a * (y + 1) = 3 ^ a * (n + 1)) :
    AllOddSteps a n ∧ iterShortcut a n = y := by
  induction a generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, iterShortcut] at h ⊢
    exact ⟨trivial, by omega⟩
  | succ a ih =>
    have h3odd : (3 ^ (a + 1)) % 2 = 1 := by
      have aux : ∀ m, (3 ^ m) % 2 = 1 := by
        intro m
        induction m with
        | zero => decide
        | succ m ihm => rw [Nat.pow_succ]; omega
      exact aux (a + 1)
    have h2dvd : 2 ∣ 3 ^ (a + 1) * (n + 1) := by
      refine ⟨2 ^ a * (y + 1), ?_⟩
      rw [Nat.pow_succ'] at h
      linarith
    have hn_odd : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exfalso
        have hm := Nat.mul_mod (3 ^ (a + 1)) (n + 1) 2
        have hrem : (n + 1) % 2 = 1 := by omega
        rw [h3odd, hrem] at hm
        omega
      · exact h1
    have hstep := odd_shortcut_step_identity n hn_odd
    have h2eq : 2 * (2 ^ a * (y + 1)) = 2 * (3 ^ a * (shortcutStep n + 1)) := by
      rw [Nat.pow_succ', Nat.pow_succ'] at h
      calc
        2 * (2 ^ a * (y + 1)) = 2 * 2 ^ a * (y + 1) := by ring
        _ = 3 * 3 ^ a * (n + 1) := h
        _ = 3 ^ a * (3 * (n + 1)) := by ring
        _ = 3 ^ a * (2 * (shortcutStep n + 1)) := by rw [hstep]
        _ = 2 * (3 ^ a * (shortcutStep n + 1)) := by ring
    have hnext : 2 ^ a * (y + 1) = 3 ^ a * (shortcutStep n + 1) :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
    obtain ⟨hodd_rest, hit_rest⟩ := ih (shortcutStep n) hnext
    exact ⟨⟨hn_odd, hodd_rest⟩, by simpa [iterShortcut] using hit_rest⟩

private lemma allEvenSteps_two_pow_mul_q (b n : ℕ) :
    AllEvenSteps b (2 ^ b * n) ∧ iterShortcut b (2 ^ b * n) = n := by
  induction b with
  | zero => exact ⟨trivial, by simp [iterShortcut]⟩
  | succ b ih =>
    have hmul : 2 ^ (b + 1) * n = 2 * (2 ^ b * n) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    have hev : (2 ^ (b + 1) * n) % 2 = 0 := by
      rw [hmul, Nat.mul_mod_right]
    have hs : shortcutStep (2 ^ (b + 1) * n) = 2 ^ b * n := by
      unfold shortcutStep
      simp only [hev, ↓reduceIte]
      rw [hmul, Nat.mul_div_right _ (by decide)]
    obtain ⟨h1, h2⟩ := ih
    exact ⟨⟨hev, by rw [hs]; exact h1⟩, by simpa [iterShortcut, hs] using h2⟩

private lemma not_exact_one_circuit_orbit {A S : ℕ} (hA : 1 ≤ A) (hAS : A < S)
    (f : ℕ → ℕ) (hper0 : f S = f 0) (hgt : 4 < f 0) :
    ¬ ((∀ k < A, f k % 2 = 1 ∧ 2 * f (k + 1) = 3 * f k + 1) ∧
       (∀ k, A ≤ k → k < S → f k % 2 = 0 ∧ 2 * f (k + 1) = f k)) := by
  rintro ⟨hodd_step, heven_step⟩
  have hrec_odd : ∀ t ≤ A, 2 ^ t * (f t + 1) = 3 ^ t * (f 0 + 1) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := hodd_step t (by omega)
      have ih' := ih (by omega)
      rw [pow_succ, pow_succ]
      calc
        2 ^ t * 2 * (f (t + 1) + 1) = 2 ^ t * (2 * f (t + 1) + 2) := by ring
        _ = 2 ^ t * (3 * f t + 3) := by rw [hst.2]
        _ = 3 * (2 ^ t * (f t + 1)) := by ring
        _ = 3 * (3 ^ t * (f 0 + 1)) := by rw [ih']
        _ = 3 ^ t * 3 * (f 0 + 1) := by ring
  have hrec_even : ∀ t ≤ S - A, f A = 2 ^ t * f (A + t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := heven_step (A + t) (by omega) (by omega)
      have ih' := ih (by omega)
      calc
        f A = 2 ^ t * f (A + t) := ih'
        _ = 2 ^ t * (2 * f ((A + t) + 1)) := by rw [← hst.2]
        _ = 2 ^ (t + 1) * f (A + (t + 1)) := by rw [← Nat.add_assoc, pow_succ]; ring
  have hodd_blk := hrec_odd A (le_refl _)
  have heven_blk := hrec_even (S - A) (le_refl _)
  rw [Nat.add_sub_cancel' hAS.le, hper0] at heven_blk
  obtain ⟨hA_odd, hitA⟩ := allOddSteps_and_iter_of_eq_q A (f A) (f 0) hodd_blk
  obtain ⟨hB_even, hitB⟩ := allEvenSteps_two_pow_mul_q (S - A) (f 0)
  rw [← heven_blk, ← hitA] at hB_even hitB
  have hcyc : iterShortcut (A + (S - A)) (f 0) = f 0 := by
    rw [iterShortcut_add, hitB]
  have htriv := CollatzAnalytic.no_nontrivial_one_circuit_cycles A (S - A) (f 0)
    hA (by omega) (by omega) hA_odd hB_even hcyc
  omega

/-- **Barrier `B-21` (`c[19]` Coarse Integer Quasi-Cycle & Bounded-Jitter Telescoping Wall):**
    `c19FloorOrbit : ℕ → ℕ` is an explicit `S₁₉`-periodic sequence of integers strictly above
    `2^27 = 134,217,728` that obeys exact integer halving (`n_{k+1} = n_k / 2`) on all
    `S₁₉ - A₁₉` even steps and bounded `+3` jitter (`3 n_k ≤ 2 n_{k+1} ≤ 3 n_k + 3`) on all
    `A₁₉` odd steps, fails exact Collatz yet forces every `V : ℕ → ℝ` to telescope to zero. -/
theorem c19_coarse_integer_quasi_cycle_barrier :
    (∀ k : ℕ, c19FloorOrbit (k + c19S) = c19FloorOrbit k) ∧
    (∀ k : ℕ, 134217728 < c19FloorOrbit k) ∧
    (∀ k : ℕ, k % c19S < c19A →
      3 * c19FloorOrbit k ≤ 2 * c19FloorOrbit (k + 1) ∧
        2 * c19FloorOrbit (k + 1) ≤ 3 * c19FloorOrbit k + 3) ∧
    (∀ k : ℕ, c19A ≤ k % c19S →
      c19FloorOrbit (k + 1) = c19FloorOrbit k / 2) ∧
    (¬ ((∀ k < c19A, c19FloorOrbit k % 2 = 1 ∧ 2 * c19FloorOrbit (k + 1) = 3 * c19FloorOrbit k + 1) ∧
        (∀ k, c19A ≤ k → k < c19S →
          c19FloorOrbit k % 2 = 0 ∧ 2 * c19FloorOrbit (k + 1) = c19FloorOrbit k))) ∧
    (∀ V : ℕ → ℝ,
      ∑ k ∈ Finset.range c19S, (V (c19FloorOrbit (k + 1)) - V (c19FloorOrbit k)) = 0) := by
  have hc := c19_rational_koopman_ghost_barrier
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    unfold c19FloorOrbit
    rw [hc.1 k]
  · intro k
    exact (c19FloorOrbit_cast_bounds k).1
  · intro k hk
    have hstep := hc.2.1 k hk
    have hb0 := c19FloorOrbit_cast_bounds k
    have hb1 := c19FloorOrbit_cast_bounds (k + 1)
    have hq_lo : (3 : ℚ) * (c19FloorOrbit k : ℚ) < 2 * (c19FloorOrbit (k + 1) : ℚ) + 1 := by
      linarith [hb0.2.1, hb1.2.2, hstep]
    have hq_hi : (2 : ℚ) * (c19FloorOrbit (k + 1) : ℚ) < 3 * (c19FloorOrbit k : ℚ) + 4 := by
      linarith [hb0.2.2, hb1.2.1, hstep]
    have hlo_n : 3 * c19FloorOrbit k < 2 * c19FloorOrbit (k + 1) + 1 := by exact_mod_cast hq_lo
    have hhi_n : 2 * c19FloorOrbit (k + 1) < 3 * c19FloorOrbit k + 4 := by exact_mod_cast hq_hi
    omega
  · intro k hk
    have hstep := hc.2.2.1 k hk
    have hb0 := c19FloorOrbit_cast_bounds k
    have hb1 := c19FloorOrbit_cast_bounds (k + 1)
    have hq_lo : (c19FloorOrbit k : ℚ) < 2 * (c19FloorOrbit (k + 1) : ℚ) + 2 := by
      linarith [hb0.2.1, hb1.2.2, hstep]
    have hq_hi : (2 : ℚ) * (c19FloorOrbit (k + 1) : ℚ) < (c19FloorOrbit k : ℚ) + 1 := by
      linarith [hb0.2.2, hb1.2.1, hstep]
    have hlo_n : c19FloorOrbit k < 2 * c19FloorOrbit (k + 1) + 2 := by exact_mod_cast hq_lo
    have hhi_n : 2 * c19FloorOrbit (k + 1) < c19FloorOrbit k + 1 := by exact_mod_cast hq_hi
    omega
  · have hper0 : c19FloorOrbit c19S = c19FloorOrbit 0 := by
      simpa using (show c19FloorOrbit (0 + c19S) = c19FloorOrbit 0 by
        unfold c19FloorOrbit; rw [hc.1 0])
    have hgt : 4 < c19FloorOrbit 0 := by
      have h0 := (c19FloorOrbit_cast_bounds 0).1
      omega
    exact not_exact_one_circuit_orbit (by decide : 1 ≤ c19A) (by decide : c19A < c19S)
      c19FloorOrbit hper0 hgt
  · intro V
    rw [Finset.sum_range_sub (fun k => V (c19FloorOrbit k)) c19S]
    have hper0 : c19FloorOrbit c19S = c19FloorOrbit 0 := by
      simpa using (show c19FloorOrbit (0 + c19S) = c19FloorOrbit 0 by
        unfold c19FloorOrbit; rw [hc.1 0])
    rw [hper0, sub_self]

end CollatzAnalytic.CoarseQuasiOrbitBarrier
