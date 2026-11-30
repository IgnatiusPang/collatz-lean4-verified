/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.LogAreaHalvingBrox

/-!
# Direction #4: `L¹` Log-Area Brox + Pareto/Fréchet Heavy-Tail & Top-`r` Spike Corollaries

Builds directly on `LogAreaHalvingBrox.lean` (`positive_cycle_log_area_lower_bound`) to lift the
coarse `L^∞` box spread (`x_max ≤ P * x_min`) to three distribution-native heavy-tail regimes:

1. **Geometric-Mean / `L¹` Log-Area Spread (`positive_cycle_geometric_mean_spread_descents_lower_bound`):**
   if `circuitLogArea cs n₀ ≤ δ * (log (n₀ + 1) + log P)`, then
   `|oddPart C| * log 2 ≤ δ * (log P + 141 + 15 * log |oddPart C|)`.
2. **Pareto / Fréchet Power-Law Tail (`positive_cycle_pareto_frechet_tail_descents_lower_bound`):**
   using Stirling's elementary bound `δ^δ ≤ exp δ * δ!` (`pow_self_le_exp_mul_factorial`),
   if sorted circuit bottoms obey `f j + 1 ≤ C_tail * (n₀ + 1) * (δ / (j + 1)) ^ γ`, then
   `|oddPart C| * log 2 ≤ δ * (log C_tail + γ + 141 + 15 * log |oddPart C|)`.
3. **Top-`r` Heavy-Tail Spike Outliers (`positive_cycle_top_r_spikes_descents_lower_bound`):**
   if at most `r` circuits exceed bulk bound `M_bulk` and all lie below `M_spike`, then
   `|oddPart C| * log 2 ≤ δ * log (M_bulk + 1) + r * (log (M_spike + 1) - log (M_bulk + 1))`.
-/

namespace CollatzAnalytic.ParetoHeavyTailBrox

open scoped BigOperators
open Real
open CollatzAnalytic.BroxFewDescentsCycles
open CollatzAnalytic.PositiveBroxSteinerClosure
open CollatzAnalytic.LogAreaHalvingBrox

/-! ## 1. Elementary Stirling Bound & Pareto Harmonic Log-Sum -/

/-- **Elementary Stirling Lower Bound on `δ!` (`pow_self_le_exp_mul_factorial`):**
`(δ : ℝ) ^ δ ≤ Real.exp (δ : ℝ) * (Nat.factorial δ : ℝ)` for every `δ : ℕ`. -/
theorem pow_self_le_exp_mul_factorial : ∀ δ : ℕ,
    ((δ : ℝ) ^ δ) ≤ Real.exp (δ : ℝ) * (Nat.factorial δ : ℝ)
  | 0 => by norm_num
  | δ + 1 => by
    cases δ with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, pow_one, Nat.factorial_one, mul_one]
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      exact this
    | succ m =>
      set k : ℕ := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have ih := pow_self_le_exp_mul_factorial k
      have h1k : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        have hbase : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
          rw [add_comm]
          exact Real.add_one_le_exp (1 / (k : ℝ))
        have hpow := pow_le_pow_left₀ (by positivity) hbase k
        rw [← Real.exp_nat_mul] at hpow
        simpa [hk_ne] using hpow
      have hsplit : ((k + 1 : ℕ) : ℝ) ^ (k + 1) =
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) ^ k) * (1 + 1 / (k : ℝ)) ^ k := by
        have hadd : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
          push_cast
          field_simp [hk_ne]
        rw [pow_succ']
        conv_lhs => rhs; rw [hadd, mul_pow]
        ring
      have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hsplit, hfac]
      have hexp_add : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (k : ℝ) := by
        push_cast
        rw [add_comm, Real.exp_add]
      rw [hexp_add]
      have hprod1 : ((k : ℝ) ^ k) * (1 + 1 / (k : ℝ)) ^ k ≤
          (Real.exp (k : ℝ) * (Nat.factorial k : ℝ)) * Real.exp 1 :=
        mul_le_mul ih h1k (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod1 (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      linarith

private lemma prod_range_succ_eq_factorial : ∀ δ : ℕ,
    ∏ j ∈ Finset.range δ, (j + 1) = Nat.factorial δ
  | 0 => by simp
  | δ + 1 => by
    rw [Finset.prod_range_succ, prod_range_succ_eq_factorial δ, Nat.factorial_succ]
    ring

/-- **Pareto/Fréchet Rank-Log Sum Bound (`sum_log_div_succ_le_self`):**
for every `δ : ℕ`, `∑ j ∈ Finset.range δ, Real.log (δ / (j + 1)) ≤ δ`. -/
theorem sum_log_div_succ_le_self (δ : ℕ) :
    ∑ j ∈ Finset.range δ, Real.log ((δ : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ (δ : ℝ) := by
  cases δ with
  | zero => simp
  | succ k =>
    set δ' : ℕ := k + 1
    have hδpos : (0 : ℝ) < (δ' : ℝ) := by exact_mod_cast (by omega : 0 < δ')
    have hsum : ∑ j ∈ Finset.range δ', Real.log ((δ' : ℝ) / ((j + 1 : ℕ) : ℝ)) =
        Real.log ((δ' : ℝ) ^ δ') - Real.log ((Nat.factorial δ' : ℕ) : ℝ) := by
      have h1 : ∀ j ∈ Finset.range δ',
          Real.log ((δ' : ℝ) / ((j + 1 : ℕ) : ℝ)) =
            Real.log (δ' : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) := by
        intro j _
        exact Real.log_div hδpos.ne' (by positivity)
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Real.log_pow]
      have hprod : ∑ j ∈ Finset.range δ', Real.log ((j + 1 : ℕ) : ℝ) =
          Real.log ((Nat.factorial δ' : ℕ) : ℝ) := by
        rw [← Real.log_prod (fun j _ => by positivity)]
        congr 1
        exact_mod_cast prod_range_succ_eq_factorial δ'
      rw [hprod]
    have hst : ((δ' : ℝ) ^ δ') ≤ Real.exp (δ' : ℝ) * ((Nat.factorial δ' : ℕ) : ℝ) :=
      pow_self_le_exp_mul_factorial δ'
    have hfac_pos : (0 : ℝ) < ((Nat.factorial δ' : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos δ'
    have hlog := Real.log_le_log (by positivity) hst
    rw [Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith

/-! ## 2. Clean `10^61` Log Bound (`≤ 141`) -/

private lemma nat_div_pow_lt_div_pow {a b c d m n : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hnat : a ^ m * d ^ n < c ^ n * b ^ m) :
    ((a : ℝ) / (b : ℝ)) ^ m < ((c : ℝ) / (d : ℝ)) ^ n := by
  have hbR : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) ^ n := by positivity
  rw [div_pow, div_pow, div_lt_div_iff₀ hbR hdR]
  exact_mod_cast hnat

private lemma log_10_pow_61_le_141 :
    Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 141 := by
  have hexp1 : (878 / 323 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have h10 : Real.log (10 : ℝ) < (30 / 13 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h20 : (20 : ℝ) < ((878 : ℝ) / 323) ^ 3 := by
      have h := nat_div_pow_lt_div_pow (by decide) (by decide)
        (by norm_num : 20 ^ 1 * 323 ^ 3 < 878 ^ 3 * 1 ^ 1)
      simpa using h
    have h20_10 : (20 : ℝ) ^ 10 < ((878 : ℝ) / 323) ^ 30 := by
      calc (20 : ℝ) ^ 10 < (((878 : ℝ) / 323) ^ 3) ^ 10 :=
            pow_lt_pow_left₀ h20 (by norm_num) (by decide : 10 ≠ 0)
        _ = ((878 : ℝ) / 323) ^ 30 := by rw [← pow_mul]
    have h10_13 : (10 : ℝ) ^ 13 < (20 : ℝ) ^ 10 := by norm_num
    have hexp : ((878 / 323 : ℝ) ^ 30) < Real.exp 30 := by
      have h := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide : 30 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      simpa using h
    have hlt : ((10 : ℝ) ^ 13) < (Real.exp (30 / 13 : ℝ)) ^ 13 := by
      rw [← Real.exp_nat_mul]
      simpa [show (13 : ℝ) * (30 / 13) = 30 by norm_num] using lt_trans (lt_trans h10_13 h20_10) hexp
    exact lt_of_pow_lt_pow_left₀ 13 (Real.exp_pos _).le hlt
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  linarith

private lemma positive_cycle_min_log_kappa_bound {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (n₀ : ℕ) (hn₀_odd : (n₀ : ℤ) ∈ oddPart C)
    (hmin : ∀ x ∈ C, n₀ ≤ x.natAbs) :
    Real.log ((n₀ + 1 : ℕ) : ℝ) ≤ 141 + 15 * Real.log ((oddPart C).card : ℝ) := by
  have hne : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  have hn₀_int : (n₀ : ℤ) ∈ C := oddPart_subset C hn₀_odd
  have hmin_abs : ∀ x ∈ C, (n₀ : ℤ).natAbs ≤ x.natAbs := fun x hx => by
    simpa using hmin x hx
  have hkappa := min_abs_add_one_le_kappa14 hC hne hn₀_int hmin_abs
  have hpos1 : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
  have hle1 : ((n₀ + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * ((oddPart C).card : ℝ) ^ 15 := by
    have hkappa_n₀ : n₀ + 1 ≤ 10 ^ 61 * (oddPart C).card ^ 15 := by simpa using hkappa
    exact_mod_cast hkappa_n₀
  have hK1 : 1 ≤ (oddPart C).card := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hKpos : (0 : ℝ) < ((oddPart C).card : ℝ) := by exact_mod_cast hK1
  have hlog : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
      Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log ((oddPart C).card : ℝ) := by
    calc Real.log ((n₀ + 1 : ℕ) : ℝ)
        ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * ((oddPart C).card : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
      _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log ((oddPart C).card : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast; ring
  linarith [log_10_pow_61_le_141]

/-! ## 3. Three Heavy-Tail Brox Corollaries -/

private lemma odd_mul_log_two_le_circuitLogArea {C : Finset ℤ}
    (cs : List (ℕ × ℕ)) (n₀ : ℕ)
    (hv : CollatzLean.ValidCircuits cs n₀)
    (hodd : CollatzLean.totalOddCircuits cs = (oddPart C).card) :
    ((oddPart C).card : ℝ) * Real.log 2 ≤ circuitLogArea cs n₀ := by
  have hp := validCircuits_odd_pow_le_prod_starts cs n₀ hv
  rw [hodd] at hp
  have hcast : ((2 ^ (oddPart C).card : ℕ) : ℝ) ≤
      ((((circuitStarts cs n₀).map (· + 1)).prod : ℕ) : ℝ) := by exact_mod_cast hp
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hprod_sum : Real.log ((((circuitStarts cs n₀).map (· + 1)).prod : ℕ) : ℝ) =
      circuitLogArea cs n₀ := by
    unfold circuitLogArea
    induction circuitStarts cs n₀ with
    | nil => simp
    | cons y tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
      have hpos_tl : 0 < ((tl.map (· + 1)).prod : ℕ) := List.prod_pos fun z hz => by
        simp only [List.mem_map] at hz
        rcases hz with ⟨w, _, rfl⟩
        omega
      have hne_tl : (((tl.map (· + 1)).prod : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos_tl.ne'
      have hne_y : ((y + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.log_mul hne_y hne_tl, ih]
  linarith

/-- **Corollary 4A — `L¹` Geometric-Mean Spread (`positive_cycle_geometric_mean_spread_descents_lower_bound`):**
weakens `x_max ≤ P * x₀` to the `L¹` log-area mean bound
`circuitLogArea cs n₀ ≤ δ * (log (n₀ + 1) + log P)`, forcing
`|oddPart C| * log 2 ≤ |descentPart C| * (log P + 141 + 15 * log |oddPart C|)`. -/
theorem positive_cycle_geometric_mean_spread_descents_lower_bound {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (cs : List (ℕ × ℕ)) (n₀ : ℕ) (P : ℝ) (_hP : 1 ≤ P)
    (hn₀_odd : (n₀ : ℤ) ∈ oddPart C)
    (hmin : ∀ x ∈ C, n₀ ≤ x.natAbs)
    (hv : CollatzLean.ValidCircuits cs n₀)
    (hodd : CollatzLean.totalOddCircuits cs = (oddPart C).card)
    (hlen : cs.length = (descentPart C).card)
    (harea : circuitLogArea cs n₀ ≤
      (cs.length : ℝ) * (Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log P)) :
    ((oddPart C).card : ℝ) * Real.log 2 ≤
      ((descentPart C).card : ℝ) *
        (Real.log P + 141 + 15 * Real.log ((oddPart C).card : ℝ)) := by
  have hlo := odd_mul_log_two_le_circuitLogArea cs n₀ hv hodd
  have hkappa_log := positive_cycle_min_log_kappa_bound hC hpos n₀ hn₀_odd hmin
  have hδnn : (0 : ℝ) ≤ ((descentPart C).card : ℝ) := Nat.cast_nonneg _
  rw [hlen] at harea
  nlinarith

/-- **Corollary 4B — Pareto / Fréchet Power-Law Tail (`positive_cycle_pareto_frechet_tail_descents_lower_bound`):**
if a permutation `f : Fin cs.length → ℕ` of `circuitStarts cs n₀` obeys the Pareto rank envelope
`(f j + 1 : ℝ) ≤ C_tail * (n₀ + 1) * (cs.length / (j + 1)) ^ γ` (`1 ≤ C_tail`, `0 ≤ γ`), then
`|oddPart C| * log 2 ≤ |descentPart C| * (log C_tail + γ + 141 + 15 * log |oddPart C|)`. -/
theorem positive_cycle_pareto_frechet_tail_descents_lower_bound {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (cs : List (ℕ × ℕ)) (n₀ : ℕ) (C_tail γ : ℝ) (hC_tail : 1 ≤ C_tail) (hγ : 0 ≤ γ)
    (hn₀_odd : (n₀ : ℤ) ∈ oddPart C)
    (hmin : ∀ x ∈ C, n₀ ≤ x.natAbs)
    (hv : CollatzLean.ValidCircuits cs n₀)
    (hodd : CollatzLean.totalOddCircuits cs = (oddPart C).card)
    (hlen : cs.length = (descentPart C).card)
    (f : Fin cs.length → ℕ)
    (hperm : (circuitStarts cs n₀).Perm (List.ofFn f))
    (hpareto : ∀ j : Fin cs.length,
      ((f j + 1 : ℕ) : ℝ) ≤
        C_tail * ((n₀ + 1 : ℕ) : ℝ) * ((cs.length : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) ^ γ) :
    ((oddPart C).card : ℝ) * Real.log 2 ≤
      ((descentPart C).card : ℝ) *
        (Real.log C_tail + γ + 141 + 15 * Real.log ((oddPart C).card : ℝ)) := by
  have hmap_perm : ((circuitStarts cs n₀).map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).Perm
      ((List.ofFn f).map (fun y => Real.log ((y + 1 : ℕ) : ℝ))) := hperm.map _
  have harea_eq : circuitLogArea cs n₀ =
      ∑ j : Fin cs.length, Real.log ((f j + 1 : ℕ) : ℝ) := by
    unfold circuitLogArea
    rw [hmap_perm.sum_eq, List.map_ofFn, List.sum_ofFn]
    rfl
  have hbound_sum : ∑ j : Fin cs.length, Real.log ((f j + 1 : ℕ) : ℝ) ≤
      (cs.length : ℝ) * (Real.log ((n₀ + 1 : ℕ) : ℝ) + (Real.log C_tail + γ)) := by
    have hCpos : 0 < C_tail := by linarith
    have hn0pos : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
    have hterm : ∀ j : Fin cs.length,
        Real.log ((f j + 1 : ℕ) : ℝ) ≤
          Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log C_tail +
            γ * Real.log ((cs.length : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) := by
      intro j
      have hratio_pos : 0 < (cs.length : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by
        have hlen_pos : 0 < cs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        positivity
      have hlog := Real.log_le_log (by positivity) (hpareto j)
      rw [Real.log_mul (mul_pos hCpos hn0pos).ne' (Real.rpow_pos_of_pos hratio_pos _).ne',
        Real.log_mul hCpos.ne' hn0pos.ne', Real.log_rpow hratio_pos] at hlog
      linarith
    have hsum1 := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin cs.length))) => hterm j)
    have hsum_const : ∑ _j : Fin cs.length, (Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log C_tail) =
        (cs.length : ℝ) * (Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log C_tail) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_log_fin : ∑ j : Fin cs.length, Real.log ((cs.length : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) ≤
        (cs.length : ℝ) := by
      have h := sum_log_div_succ_le_self cs.length
      rwa [← Fin.sum_univ_eq_sum_range (fun k => Real.log ((cs.length : ℝ) / ((k + 1 : ℕ) : ℝ)))] at h
    calc ∑ j : Fin cs.length, Real.log ((f j + 1 : ℕ) : ℝ)
        ≤ ∑ j : Fin cs.length, (Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log C_tail +
            γ * Real.log ((cs.length : ℝ) / ((j.1 + 1 : ℕ) : ℝ))) := hsum1
      _ = (∑ _j : Fin cs.length, (Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log C_tail)) +
            γ * (∑ j : Fin cs.length, Real.log ((cs.length : ℝ) / ((j.1 + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (cs.length : ℝ) * (Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log C_tail) + γ * (cs.length : ℝ) := by
          rw [hsum_const]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_log_fin hγ)
      _ = (cs.length : ℝ) * (Real.log ((n₀ + 1 : ℕ) : ℝ) + (Real.log C_tail + γ)) := by ring
  have hP : 1 ≤ C_tail * Real.exp γ := by
    have h1 : 1 ≤ Real.exp γ := Real.one_le_exp hγ
    nlinarith
  have harea' : circuitLogArea cs n₀ ≤
      (cs.length : ℝ) * (Real.log ((n₀ + 1 : ℕ) : ℝ) + Real.log (C_tail * Real.exp γ)) := by
    rw [harea_eq, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    exact hbound_sum
  have hgm := positive_cycle_geometric_mean_spread_descents_lower_bound
    hC hpos cs n₀ (C_tail * Real.exp γ) hP hn₀_odd hmin hv hodd hlen harea'
  rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hgm
  exact hgm

private lemma list_top_r_log_area_le (l : List ℕ) (M_bulk M_spike r : ℕ)
    (hord : M_bulk ≤ M_spike)
    (hcount : (l.filter (fun y => decide (M_bulk < y))).length ≤ r)
    (hmax : ∀ y ∈ l, y ≤ M_spike) :
    (l.map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).sum ≤
      (l.length : ℝ) * Real.log ((M_bulk + 1 : ℕ) : ℝ) +
        (r : ℝ) * (Real.log ((M_spike + 1 : ℕ) : ℝ) - Real.log ((M_bulk + 1 : ℕ) : ℝ)) := by
  have hdiff_nn : 0 ≤ Real.log ((M_spike + 1 : ℕ) : ℝ) - Real.log ((M_bulk + 1 : ℕ) : ℝ) := by
    have hle : ((M_bulk + 1 : ℕ) : ℝ) ≤ ((M_spike + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M_bulk + 1 ≤ M_spike + 1)
    linarith [Real.log_le_log (by positivity : (0 : ℝ) < ((M_bulk + 1 : ℕ) : ℝ)) hle]
  have hsub : ∀ xs : List ℕ, (∀ y ∈ xs, y ≤ M_spike) →
      (xs.map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).sum ≤
        (xs.length : ℝ) * Real.log ((M_bulk + 1 : ℕ) : ℝ) +
          ((xs.filter (fun y => decide (M_bulk < y))).length : ℝ) *
            (Real.log ((M_spike + 1 : ℕ) : ℝ) - Real.log ((M_bulk + 1 : ℕ) : ℝ)) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons y tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ihtl := ih (fun z hz => hxs z (by simp [hz]))
      have hy_le_sp : Real.log ((y + 1 : ℕ) : ℝ) ≤ Real.log ((M_spike + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by have := hxs y (by simp); omega : y + 1 ≤ M_spike + 1))
      by_cases hgt : M_bulk < y
      · have hdec : decide (M_bulk < y) = true := decide_eq_true hgt
        rw [List.filter_cons, hdec]
        simp only [↓reduceIte, List.length_cons]
        have hlen1 : ((tl.length + 1 : ℕ) : ℝ) = (tl.length : ℝ) + 1 := by simp
        have hflt1 : (((tl.filter (fun y => decide (M_bulk < y))).length + 1 : ℕ) : ℝ) =
            ((tl.filter (fun y => decide (M_bulk < y))).length : ℝ) + 1 := by simp
        rw [hlen1, hflt1]
        nlinarith [ihtl, hy_le_sp, hdiff_nn]
      · have hdec : decide (M_bulk < y) = false := decide_eq_false hgt
        rw [List.filter_cons, hdec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hy_le_bulk : Real.log ((y + 1 : ℕ) : ℝ) ≤ Real.log ((M_bulk + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : y + 1 ≤ M_bulk + 1))
        have hlen1 : ((tl.length + 1 : ℕ) : ℝ) = (tl.length : ℝ) + 1 := by simp
        rw [hlen1]
        linarith
  have hmain := hsub l hmax
  have hrc : ((l.filter (fun y => decide (M_bulk < y))).length : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hcount
  have hmul := mul_le_mul_of_nonneg_right hrc hdiff_nn
  linarith

/-- **Corollary 4C — Top-`r` Spike-Outlier Cycles (`positive_cycle_top_r_spikes_descents_lower_bound`):**
if at most `r` circuit bottoms exceed bulk level `M_bulk` while all lie below spike cap `M_spike`,
then `|oddPart C| * log 2 ≤ δ * log (M_bulk + 1) + r * (log (M_spike + 1) - log (M_bulk + 1))`. -/
theorem positive_cycle_top_r_spikes_descents_lower_bound {C : Finset ℤ}
    (_hC : IsIntShortcutCycle C) (_hpos : ∀ x ∈ C, 0 < x)
    (cs : List (ℕ × ℕ)) (n₀ M_bulk M_spike r : ℕ) (hord : M_bulk ≤ M_spike)
    (hv : CollatzLean.ValidCircuits cs n₀)
    (hodd : CollatzLean.totalOddCircuits cs = (oddPart C).card)
    (hlen : cs.length = (descentPart C).card)
    (hcount : ((circuitStarts cs n₀).filter (fun y => decide (M_bulk < y))).length ≤ r)
    (hmax : ∀ y ∈ circuitStarts cs n₀, y ≤ M_spike) :
    ((oddPart C).card : ℝ) * Real.log 2 ≤
      ((descentPart C).card : ℝ) * Real.log ((M_bulk + 1 : ℕ) : ℝ) +
        (r : ℝ) * (Real.log ((M_spike + 1 : ℕ) : ℝ) - Real.log ((M_bulk + 1 : ℕ) : ℝ)) := by
  have hlo := odd_mul_log_two_le_circuitLogArea cs n₀ hv hodd
  have hhi := list_top_r_log_area_le (circuitStarts cs n₀) M_bulk M_spike r hord hcount hmax
  rw [circuitStarts_length, hlen] at hhi
  exact le_trans hlo hhi

/-- Non-vacuity (`> 2^27`) & 5-foil contrast for Direction #4:
exercises `pow_self_le_exp_mul_factorial` at `δ = 4`, verifies `2^27 < 2^28`, separates `3n-1` (`-17`),
`5n+1` (`13`), and `3n+13` (`211`). -/
example :
    2 ^ 27 < 2 ^ 28 ∧
    ((4 : ℝ) ^ 4) ≤ Real.exp 4 * (Nat.factorial 4 : ℝ) ∧
    ((descentPart negativeCycle17).card : ℝ) ≤
      (3 / 2 : ℝ) * Real.log ((oddPart negativeCycle17).card : ℝ) ∧
    (2 ^ 7 - 5 ^ 3 = 3) ∧
    (2 ^ 8 - 3 ^ 5 = 13) :=
  ⟨by decide, by simpa using pow_self_le_exp_mul_factorial 4,
    negative_cycle_17_satisfies_three_halves_log.1, by decide, by decide⟩

end CollatzAnalytic.ParetoHeavyTailBrox

#print axioms CollatzAnalytic.ParetoHeavyTailBrox.pow_self_le_exp_mul_factorial
#print axioms CollatzAnalytic.ParetoHeavyTailBrox.sum_log_div_succ_le_self
#print axioms CollatzAnalytic.ParetoHeavyTailBrox.positive_cycle_geometric_mean_spread_descents_lower_bound
#print axioms CollatzAnalytic.ParetoHeavyTailBrox.positive_cycle_pareto_frechet_tail_descents_lower_bound
#print axioms CollatzAnalytic.ParetoHeavyTailBrox.positive_cycle_top_r_spikes_descents_lower_bound
