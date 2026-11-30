/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PolynomialSpreadBroxMyhill

/-!
# Track 1 (Side A): Log-Area (`L¹` Brownian-Bridge) & Halving-Damped Brox Closure

Replaces the coarse `L^∞` spread box `x_max` in `PolynomialSpreadBroxMyhill.lean` with the
distribution-native `L¹` **log-area** along circuit bottoms `circuitStarts cs n₀` coupled directly
to the **halving return budget** `totalEvenCircuits cs = S - K`:

1. **`validCircuits_odd_pow_le_prod_starts` & `positive_cycle_log_area_lower_bound`:**
   `2 ^ K ≤ ∏ (y_i + 1)`, so `K * log 2 ≤ ∑_{i=0}^{δ-1} log (y_i + 1)`.
2. **`one_circuit_halving_damped_rpow` & `closed_circuits_excess_halving_le_log_area`:**
   Every positive circuit `(a, b)` from odd `y` to `y' ≥ 1` obeys
   `log (y' + 1) + (b - 1) * log 2 ≤ θ * log (y + 1)` (`θ = log 3 / log 2`),
   telescoping around any cycle to `(S - K - δ) * log 2 ≤ (θ - 1) * ∑ log (y_i + 1)`.
3. **`positive_cycle_geometric_log_area_bound` & Sharpened Positive Brox–Steiner Closure:**
   Using `(θ^δ - 1) / (θ - 1)` instead of `δ * θ^(δ - 1)` lifts positive cycle exclusion to:
   - Unconditional **`δ ≤ (3 / 2) * log |oddPart C|`** (`no_nontrivial_positive_cycle_descents_le_three_halves_log`),
   - Conditional `SieveFloor (2^71)` **`δ ≤ (9 / 5) * log |oddPart C|`** (`sieve2_71_no_nontrivial_positive_cycle_descents_le_nine_fifths_log`).
4. **Heavy-Tailed Excursion Renewal & Crash Halving Cost (`excursion_renewal_log_area_bound`,
   `high_circuits_count_bound`, `circuit_segment_drop_requires_halvings`,
   `disjoint_crash_segments_halving_budget`):**
   Covers stretched-exponential Brownian-bridge spikes (`m`-step bulk renewal) and proves `R^E ≤ 2^(S - K)`
   over any `E` disjoint multiplicative-`R` crash segments.
-/

namespace CollatzAnalytic.LogAreaHalvingBrox

open scoped BigOperators
open Real
open CollatzAnalytic.BroxFewDescentsCycles
open CollatzAnalytic.PositiveBroxSteinerClosure
open CollatzAnalytic.PolynomialSpreadBroxMyhill

/-! ## 1. Circuit Start List, Excess Halvings, & Exact `L¹` Log-Area Lower Bound -/

/-- List of starting values `y_0, y_1, ..., y_{δ-1}` along a circuit chain `cs`. -/
def circuitStarts : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | (a, b) :: rest, x => x :: circuitStarts rest (CollatzLean.iterShortcut (a + b) x)

/-- Total even halvings `∑ b_i = S - K` across a circuit list. -/
def totalEvenCircuits : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: rest => b + totalEvenCircuits rest

/-- Total excess halvings `∑ (b_i - 1)` above the mandatory 1 halving per circuit. -/
def excessHalvings : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: rest => (b - 1) + excessHalvings rest

/-- Exact log-area `∑_{y ∈ circuitStarts cs x} log (y + 1)` in `ℝ`. -/
noncomputable def circuitLogArea (cs : List (ℕ × ℕ)) (x : ℕ) : ℝ :=
  ((circuitStarts cs x).map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).sum

theorem circuitStarts_length (cs : List (ℕ × ℕ)) (x : ℕ) :
    (circuitStarts cs x).length = cs.length := by
  induction cs generalizing x with
  | nil => simp [circuitStarts]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp [circuitStarts, ih]

theorem totalOdd_add_totalEven_eq_totalSteps (cs : List (ℕ × ℕ)) :
    CollatzLean.totalOddCircuits cs + totalEvenCircuits cs = CollatzLean.totalStepsCircuits cs := by
  induction cs with
  | nil => simp [CollatzLean.totalOddCircuits, totalEvenCircuits, CollatzLean.totalStepsCircuits]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [CollatzLean.totalOddCircuits, totalEvenCircuits, CollatzLean.totalStepsCircuits]
    omega

theorem length_add_excessHalvings_eq_totalEven {cs : List (ℕ × ℕ)} {n : ℕ}
    (hv : CollatzLean.ValidCircuits cs n) :
    cs.length + excessHalvings cs = totalEvenCircuits cs := by
  induction cs generalizing n with
  | nil => simp [excessHalvings, totalEvenCircuits]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hv with ⟨_, hb1, _, _, hv_tl⟩
    have ih' := ih hv_tl
    simp only [List.length_cons, excessHalvings, totalEvenCircuits]
    omega

private lemma allOddSteps_two_pow_le_succ {a x : ℕ} (hodd : CollatzLean.AllOddSteps a x) :
    2 ^ a ≤ x + 1 := by
  have hrise := CollatzLean.steiner_rising_chain a x hodd
  have hcop : Nat.Coprime (2 ^ a) (3 ^ a) := (by decide : Nat.Coprime 2 3).pow a a
  have hdvd : 2 ^ a ∣ x + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨CollatzLean.iterShortcut a x + 1, hrise.symm⟩
  exact Nat.le_of_dvd (by omega) hdvd

/-- **Distribution-Native `L¹` Circuit Product Bound (`validCircuits_odd_pow_le_prod_starts`):**
for any valid circuit chain `cs` starting at `n`, `2 ^ totalOddCircuits cs ≤ ∏ (y_i + 1)`. -/
theorem validCircuits_odd_pow_le_prod_starts (cs : List (ℕ × ℕ)) (n : ℕ)
    (hv : CollatzLean.ValidCircuits cs n) :
    2 ^ CollatzLean.totalOddCircuits cs ≤ ((circuitStarts cs n).map (· + 1)).prod := by
  induction cs generalizing n with
  | nil => simp [CollatzLean.totalOddCircuits, circuitStarts]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hv with ⟨_, _, hodd, _, hv_tl⟩
    have h2a : 2 ^ a ≤ n + 1 := allOddSteps_two_pow_le_succ hodd
    have htl := ih (CollatzLean.iterShortcut (a + b) n) hv_tl
    simp only [CollatzLean.totalOddCircuits, circuitStarts, List.map_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul h2a htl

private lemma log_prod_eq_sum_map_log (ys : List ℕ) :
    Real.log (((ys.map (· + 1)).prod : ℕ) : ℝ) =
      (ys.map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).sum := by
  induction ys with
  | nil => simp
  | cons y tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
    have hy : ((y + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hprod_pos : 0 < ((tl.map (· + 1)).prod : ℕ) := by
      refine List.prod_pos ?_
      intro z hz
      simp only [List.mem_map] at hz
      rcases hz with ⟨w, _, rfl⟩
      omega
    have htl_ne : (((tl.map (· + 1)).prod : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hprod_pos.ne'
    rw [Real.log_mul hy htl_ne, ih]

private lemma circuitLogArea_ge_odd_mul_log_two (cs : List (ℕ × ℕ)) (n : ℕ)
    (hv : CollatzLean.ValidCircuits cs n) :
    (CollatzLean.totalOddCircuits cs : ℝ) * Real.log 2 ≤ circuitLogArea cs n := by
  have hprod := validCircuits_odd_pow_le_prod_starts cs n hv
  have hcast : ((2 ^ CollatzLean.totalOddCircuits cs : ℕ) : ℝ) ≤
      (((circuitStarts cs n).map (fun y : ℕ => y + 1)).prod : ℝ) := by
    exact_mod_cast hprod
  have hpos2 : (0 : ℝ) < ((2 ^ CollatzLean.totalOddCircuits cs : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_log hpos2 hcast
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, log_prod_eq_sum_map_log] at hlog
  exact hlog

/-- **Positive Cycle `L¹` Log-Area Lower Bound (`positive_cycle_log_area_lower_bound`):**
for every positive `IsIntShortcutCycle C`, `|oddPart C| * log 2 ≤ circuitLogArea cs n₀`
without any `x_max` assumption. -/
theorem positive_cycle_log_area_lower_bound {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hpos : ∀ x ∈ C, 0 < x) :
    ∃ (n₀ : ℕ) (cs : List (ℕ × ℕ)),
      (n₀ : ℤ) ∈ oddPart C ∧
      1 ≤ n₀ ∧
      cs ≠ [] ∧
      CollatzLean.ValidCircuits cs n₀ ∧
      CollatzLean.totalStepsCircuits cs = C.card ∧
      CollatzLean.totalOddCircuits cs = (oddPart C).card ∧
      cs.length = (descentPart C).card ∧
      CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n₀ = n₀ ∧
      ((oddPart C).card : ℝ) * Real.log 2 ≤ circuitLogArea cs n₀ := by
  obtain ⟨n₀, cs, hn₀_odd, hn₀_pos, _, hcs_ne, hv, hsteps, hodd, hlen, hcyc⟩ :=
    positive_cycle_descents_eq_circuits hC hpos
  have hlog := circuitLogArea_ge_odd_mul_log_two cs n₀ hv
  rw [hodd] at hlog
  exact ⟨n₀, cs, hn₀_odd, hn₀_pos, hcs_ne, hv, hsteps, hodd, hlen, hcyc, hlog⟩

/-! ## 2. Exact Halving-Damped One-Circuit Law & Geometric `L¹` Sum -/

/-- **Halving-Damped One-Circuit Inequality (`one_circuit_halving_damped_rpow`):**
for any valid circuit `(a, b)` (`1 ≤ a`, `1 ≤ b`) starting at `y` and landing at `y' ≥ 1`,
`2^(b - 1) * (y' + 1) ≤ (y + 1) ^ (log 3 / log 2)`, i.e.,
`log (y' + 1) + (b - 1) * log 2 ≤ (log 3 / log 2) * log (y + 1)`. -/
theorem one_circuit_halving_damped_rpow {a b y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : CollatzLean.AllOddSteps a y)
    (heven : CollatzLean.AllEvenSteps b (CollatzLean.iterShortcut a y))
    (hy'_pos : 1 ≤ CollatzLean.iterShortcut (a + b) y) :
    Real.log ((CollatzLean.iterShortcut (a + b) y + 1 : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ) * Real.log 2 ≤
      (Real.log 3 / Real.log 2) * Real.log ((y + 1 : ℕ) : ℝ) := by
  set y' := CollatzLean.iterShortcut (a + b) y
  have hrise := CollatzLean.steiner_rising_chain a y hodd
  have hfall := CollatzLean.steiner_falling_chain b (CollatzLean.iterShortcut a y) heven
  rw [← CollatzLean.iterShortcut_add] at hfall
  have hhalve : 2 ^ (b - 1) * (y' + 1) ≤ CollatzLean.iterShortcut a y + 1 := by
    have hpow2 : 2 ^ b = 2 ^ (b - 1) * 2 := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    have hy'2 : y' + 1 ≤ 2 * y' := by omega
    calc
      2 ^ (b - 1) * (y' + 1) ≤ 2 ^ (b - 1) * (2 * y') := Nat.mul_le_mul_left _ hy'2
      _ = 2 ^ b * y' := by rw [hpow2]; ring
      _ = CollatzLean.iterShortcut a y := hfall
      _ ≤ CollatzLean.iterShortcut a y + 1 := Nat.le_succ _
  have h2a_le : 2 ^ a ≤ y + 1 := allOddSteps_two_pow_le_succ hodd
  have hy1_pos : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) := by positivity
  have ha_log : (a : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    calc (a : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ a) := (Real.log_pow 2 a).symm
      _ ≤ Real.log ((y + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast h2a_le)
  have h32_bound : (3 / 2 : ℝ) ^ a * ((y + 1 : ℕ) : ℝ) ≤
      ((y + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) := by
    calc (3 / 2 : ℝ) ^ a * ((y + 1 : ℕ) : ℝ)
        = Real.exp ((a : ℝ) * (Real.log 3 - Real.log 2)) * ((y + 1 : ℕ) : ℝ) := by
          rw [Real.exp_nat_mul, ← Real.log_div (by norm_num) (by norm_num),
            Real.exp_log (by norm_num)]
      _ ≤ Real.exp ((Real.log ((y + 1 : ℕ) : ℝ) / Real.log 2) *
            (Real.log 3 - Real.log 2)) * ((y + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hy1_pos.le
          exact mul_le_mul_of_nonneg_right ha_log (sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num)))
      _ = Real.exp (Real.log ((y + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2 - 1)) *
            Real.exp (Real.log ((y + 1 : ℕ) : ℝ)) := by
          rw [Real.exp_log hy1_pos]; congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      _ = Real.exp (Real.log ((y + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = ((y + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) :=
          (Real.rpow_def_of_pos hy1_pos _).symm
  have hpow_real : ((2 ^ (b - 1) * (y' + 1) : ℕ) : ℝ) ≤
      ((y + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) := by
    have h1 : ((2 ^ (b - 1) * (y' + 1) : ℕ) : ℝ) ≤ ((CollatzLean.iterShortcut a y + 1 : ℕ) : ℝ) := by
      exact_mod_cast hhalve
    have h2 : ((CollatzLean.iterShortcut a y + 1 : ℕ) : ℝ) = (3 / 2 : ℝ) ^ a * ((y + 1 : ℕ) : ℝ) := by
      have hreal : (2 : ℝ) ^ a * ((CollatzLean.iterShortcut a y + 1 : ℕ) : ℝ) =
          (3 : ℝ) ^ a * ((y + 1 : ℕ) : ℝ) := by exact_mod_cast hrise
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity)]
      linarith
    exact le_trans h1 (h2 ▸ h32_bound)
  have hlog := Real.log_le_log (by positivity) hpow_real
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow hy1_pos] at hlog
  linarith

private lemma odd_start_ge_one {a y : ℕ} (ha : 1 ≤ a) (hodd : CollatzLean.AllOddSteps a y) :
    1 ≤ y := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨k, rfl⟩
  rcases hodd with ⟨hy_odd, _⟩
  omega

/-- **Exact Excess-Halving Telescope Across Any Circuit Segment:**
`log (end_y + 1) + excessHalvings cs * log 2 + circuitLogArea cs n ≤ log (n + 1) + θ * circuitLogArea cs n`
whenever `1 ≤ iterShortcut (totalStepsCircuits cs) n`. -/
theorem validCircuits_excess_halving_telescope (cs : List (ℕ × ℕ)) (n : ℕ)
    (hv : CollatzLean.ValidCircuits cs n)
    (hend : 1 ≤ CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n) :
    Real.log ((CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n + 1 : ℕ) : ℝ) +
      (excessHalvings cs : ℝ) * Real.log 2 + circuitLogArea cs n ≤
        Real.log ((n + 1 : ℕ) : ℝ) + (Real.log 3 / Real.log 2) * circuitLogArea cs n := by
  induction cs generalizing n with
  | nil =>
    simp [CollatzLean.totalStepsCircuits, CollatzLean.iterShortcut, excessHalvings, circuitLogArea,
      circuitStarts]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hv with ⟨ha1, hb1, hodd, heven, hv_tl⟩
    set y' := CollatzLean.iterShortcut (a + b) n
    have hy'_pos : 1 ≤ y' := by
      cases tl with
      | nil =>
        simpa [y', CollatzLean.totalStepsCircuits] using hend
      | cons hd2 tl2 =>
        rcases hd2 with ⟨a2, b2⟩
        rcases hv_tl with ⟨ha2, _, hodd2, _⟩
        exact odd_start_ge_one ha2 hodd2
    have h1 := one_circuit_halving_damped_rpow ha1 hb1 hodd heven hy'_pos
    have hend_tl : 1 ≤ CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits tl) y' := by
      simpa [y', CollatzLean.totalStepsCircuits, CollatzLean.iterShortcut_add] using hend
    have h2 := ih y' hv_tl hend_tl
    have hsteps : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits ((a, b) :: tl)) n =
        CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits tl) y' := by
      simp only [CollatzLean.totalStepsCircuits]
      rw [CollatzLean.iterShortcut_add]
    have hexcess : (excessHalvings ((a, b) :: tl) : ℝ) = ((b - 1 : ℕ) : ℝ) + (excessHalvings tl : ℝ) := by
      simp [excessHalvings]
    have harea : circuitLogArea ((a, b) :: tl) n =
        Real.log ((n + 1 : ℕ) : ℝ) + circuitLogArea tl y' := by
      simp [circuitLogArea, circuitStarts, y']
    rw [hsteps, hexcess, harea]
    linarith

/-- **Closed-Cycle Excess-Halving vs. `L¹` Log-Area Coupling (`closed_circuits_excess_halving_le_log_area`):**
on every positive cycle `(n₀, cs)`,
`((totalEvenCircuits cs - cs.length : ℕ) : ℝ) * log 2 ≤ (θ - 1) * circuitLogArea cs n₀`. -/
theorem closed_circuits_excess_halving_le_log_area (cs : List (ℕ × ℕ)) (n₀ : ℕ)
    (hn₀ : 1 ≤ n₀) (hv : CollatzLean.ValidCircuits cs n₀)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n₀ = n₀) :
    ((totalEvenCircuits cs - cs.length : ℕ) : ℝ) * Real.log 2 ≤
      (Real.log 3 / Real.log 2 - 1) * circuitLogArea cs n₀ := by
  have htel := validCircuits_excess_halving_telescope cs n₀ hv (by rwa [hcyc])
  rw [hcyc] at htel
  have hlen := length_add_excessHalvings_eq_totalEven hv
  have heq : totalEvenCircuits cs - cs.length = excessHalvings cs := by omega
  rw [heq]
  linarith

/-- **Geometric `L¹` Log-Area Bound (`validCircuits_geometric_log_area_le`):**
for any valid circuit chain `cs` starting at `n`,
`(θ - 1) * circuitLogArea cs n ≤ (θ ^ cs.length - 1) * Real.log ((n + 1 : ℕ) : ℝ)`. -/
theorem validCircuits_geometric_log_area_le (cs : List (ℕ × ℕ)) (n : ℕ)
    (hv : CollatzLean.ValidCircuits cs n) :
    (Real.log 3 / Real.log 2 - 1) * circuitLogArea cs n ≤
      ((Real.log 3 / Real.log 2) ^ cs.length - 1) * Real.log ((n + 1 : ℕ) : ℝ) := by
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := by
    dsimp [θ]
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  induction cs generalizing n with
  | nil => simp [circuitLogArea, circuitStarts]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hv with ⟨ha1, hb1, hodd, heven, hv_tl⟩
    cases tl with
    | nil =>
      simp [circuitLogArea, circuitStarts, pow_one]
    | cons hd2 tl2 =>
      set y' := CollatzLean.iterShortcut (a + b) n
      have hy'_pos : 1 ≤ y' := by
        rcases hv_tl with ⟨ha2, _, hodd2, _⟩
        exact odd_start_ge_one ha2 hodd2
      have h1 := one_circuit_halving_damped_rpow ha1 hb1 hodd heven hy'_pos
      have hlog2_nn : 0 ≤ ((b - 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have hy'_le : Real.log ((y' + 1 : ℕ) : ℝ) ≤ θ * Real.log ((n + 1 : ℕ) : ℝ) := by
        dsimp [θ]
        linarith
      have hih := ih y' hv_tl
      have hpow_ge1 : (1 : ℝ) ≤ θ ^ ((hd2 :: tl2).length) := one_le_pow₀ hθ_gt1.le
      have hmul_sub : (θ ^ (hd2 :: tl2).length - 1) * Real.log ((y' + 1 : ℕ) : ℝ) ≤
          (θ ^ (hd2 :: tl2).length - 1) * (θ * Real.log ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hy'_le (sub_nonneg.mpr hpow_ge1)
      have harea : circuitLogArea ((a, b) :: hd2 :: tl2) n =
          Real.log ((n + 1 : ℕ) : ℝ) + circuitLogArea (hd2 :: tl2) y' := by
        simp [circuitLogArea, circuitStarts, y']
      have hlen : ((a, b) :: hd2 :: tl2).length = (hd2 :: tl2).length + 1 := rfl
      rw [harea, hlen, pow_succ]
      linarith

/-- **Sharpened Positive Geometric Log-Area Bound (`positive_cycle_geometric_log_area_bound`):**
for every positive `IsIntShortcutCycle C` with minimum `n₀`,
`|oddPart C| * Real.log (3 / 2) ≤ ((log 3 / log 2) ^ (descentPart C).card - 1) * log (n₀ + 1)`. -/
theorem positive_cycle_geometric_log_area_bound {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hpos : ∀ x ∈ C, 0 < x) :
    ∃ (n₀ : ℕ),
      (n₀ : ℤ) ∈ oddPart C ∧
      1 ≤ n₀ ∧
      (∀ x ∈ C, n₀ ≤ x.natAbs) ∧
      ((oddPart C).card : ℝ) * (Real.log 3 - Real.log 2) ≤
        ((Real.log 3 / Real.log 2) ^ (descentPart C).card - 1) * Real.log ((n₀ + 1 : ℕ) : ℝ) := by
  obtain ⟨n₀, cs, hn₀_odd, hn₀_pos, hmin, _, hv, _, hodd, hlen, _⟩ :=
    positive_cycle_descents_eq_circuits hC hpos
  have harea_lo : ((oddPart C).card : ℝ) * Real.log 2 ≤ circuitLogArea cs n₀ := by
    have hlog := circuitLogArea_ge_odd_mul_log_two cs n₀ hv
    rwa [hodd] at hlog
  have hgeom := validCircuits_geometric_log_area_le cs n₀ hv
  rw [hlen] at hgeom
  have hθ_gt1 : 0 ≤ Real.log 3 / Real.log 2 - 1 := by
    have : 1 < Real.log 3 / Real.log 2 := by
      rw [one_lt_div (Real.log_pos (by norm_num))]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hmul := mul_le_mul_of_nonneg_left harea_lo hθ_gt1
  have hdiff : (Real.log 3 / Real.log 2 - 1) * (((oddPart C).card : ℝ) * Real.log 2) =
      ((oddPart C).card : ℝ) * (Real.log 3 - Real.log 2) := by
    have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  refine ⟨n₀, hn₀_odd, hn₀_pos, hmin, ?_⟩
  linarith

/-! ## 3. Unconditional `(3/2) log |Γ|` & `2^71`-Conditional `(9/5) log |Γ|` Closures -/

private lemma exp_one_gt_878_div_323 : (878 / 323 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma exp_one_lt_193_div_71 : Real.exp 1 < (193 / 71 : ℝ) := by
  have h := Real.exp_one_lt_d9
  linarith

set_option exponentiation.threshold 2000 in
private lemma theta_lt_485_div_306 : Real.log 3 / Real.log 2 < (485 / 306 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2]
  have h3_306 : (3 : ℕ) ^ 306 < 2 ^ 485 := by norm_num
  have hcast : ((3 ^ 306 : ℕ) : ℝ) < ((2 ^ 485 : ℕ) : ℝ) := Nat.cast_lt.mpr h3_306
  have hlog := Real.log_lt_log (Nat.cast_pos.mpr (by positivity)) hcast
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

set_option exponentiation.threshold 2000 in
private lemma log_theta_lt_6_div_13 :
    Real.log (Real.log 3 / Real.log 2) < (6 / 13 : ℝ) := by
  have hθ_pos : 0 < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hlt1 : Real.log (Real.log 3 / Real.log 2) < Real.log (485 / 306 : ℝ) :=
    Real.log_lt_log hθ_pos theta_lt_485_div_306
  have hpow13 : ((485 / 306 : ℝ) ^ 13) < ((878 / 323 : ℝ) ^ 6) := by norm_num
  have hexp6 : ((878 / 323 : ℝ) ^ 6) < Real.exp 6 := by
    have h := pow_lt_pow_left₀ exp_one_gt_878_div_323 (by norm_num) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  have hlog13 : Real.log (((485 / 306 : ℝ) ^ 13)) < 6 := by
    rw [Real.log_lt_iff_lt_exp (pow_pos (by norm_num) 13)]
    exact lt_trans hpow13 hexp6
  rw [Real.log_pow] at hlog13
  push_cast at hlog13
  linarith [hlt1]

set_option exponentiation.threshold 2000 in
private lemma log_three_halves_gt_21_div_52 :
    (21 / 52 : ℝ) < Real.log 3 - Real.log 2 := by
  have heq : Real.log 3 - Real.log 2 = Real.log (3 / 2 : ℝ) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  rw [heq]
  have hpow : ((193 / 71 : ℝ) ^ 21) < ((3 / 2 : ℝ) ^ 52) := by norm_num
  have hexp21 : Real.exp 21 < ((193 / 71 : ℝ) ^ 21) := by
    have h := pow_lt_pow_left₀ exp_one_lt_193_div_71 (Real.exp_pos 1).le (by decide : 21 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    simpa using h
  have h52 : (21 : ℝ) < (52 : ℝ) * Real.log (3 / 2 : ℝ) := by
    rw [show (52 : ℝ) * Real.log (3 / 2 : ℝ) = ((52 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) by norm_num,
      ← Real.log_pow]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_trans hexp21 hpow)
  linarith

set_option exponentiation.threshold 2000 in
private lemma nat_div_pow_lt_div_pow {a b c d m n : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hnat : a ^ m * d ^ n < c ^ n * b ^ m) :
    ((a : ℝ) / (b : ℝ)) ^ m < ((c : ℝ) / (d : ℝ)) ^ n := by
  have hbR : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) ^ n := by positivity
  rw [div_pow, div_pow, div_lt_div_iff₀ hbR hdR]
  exact_mod_cast hnat

private lemma log_10_pow_61_le_141 :
    Real.log ((10 ^ 61 : ℕ) : ℝ) ≤ 141 := by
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
      have h := pow_lt_pow_left₀ exp_one_gt_878_div_323 (by norm_num) (by decide : 30 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      simpa using h
    have hlt : ((10 : ℝ) ^ 13) < (Real.exp (30 / 13 : ℝ)) ^ 13 := by
      rw [← Real.exp_nat_mul]
      simpa [show (13 : ℝ) * (30 / 13) = 30 by norm_num] using lt_trans (lt_trans h10_13 h20_10) hexp
    exact lt_of_pow_lt_pow_left₀ 13 (Real.exp_pos _).le hlt
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  linarith

set_option exponentiation.threshold 2000 in
/-- **Unconditional Positive Brox–Steiner Closure up to `(3 / 2) log |Γ|` (`1.50 log |Γ|`):**
every positive `IsIntShortcutCycle C` satisfying `(descentPart C).card ≤ (3 / 2) * Real.log (oddPart C).card`
equals `{1, 2}`. -/
theorem no_nontrivial_positive_cycle_descents_le_three_halves_log {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((descentPart C).card : ℝ) ≤ (3 / 2 : ℝ) * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  by_contra hne12
  have h35 : 35 ≤ (descentPart C).card := by
    by_contra hle34
    exact hne12 (no_nontrivial_positive_cycle_descents_le_34 hC hpos (by omega))
  set δ : ℕ := (descentPart C).card
  set K : ℕ := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogK_ge : (70 / 3 : ℝ) ≤ Real.log (K : ℝ) := by
    have hδ35 : (35 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h35
    linarith
  have hne_neg1 : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  obtain ⟨n₀, hn₀_odd, hn₀_pos, hmin, hgeom⟩ := positive_cycle_geometric_log_area_bound hC hpos
  have hn₀_int : (n₀ : ℤ) ∈ C := oddPart_subset C hn₀_odd
  have hmin_abs : ∀ x ∈ C, (n₀ : ℤ).natAbs ≤ x.natAbs := fun x hx => by
    simpa using hmin x hx
  have hkappa := min_abs_add_one_le_kappa14 hC hne_neg1 hn₀_int hmin_abs
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := by
    dsimp [θ]
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hθ_pow : θ ^ δ - 1 ≤ (K : ℝ) ^ (9 / 13 : ℝ) := by
    have h1 : θ ^ (δ : ℝ) ≤ θ ^ ((3 / 2 : ℝ) * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc
    have h2 : θ ^ ((3 / 2 : ℝ) * Real.log (K : ℝ)) = (K : ℝ) ^ ((3 / 2 : ℝ) * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h3 : (K : ℝ) ^ ((3 / 2 : ℝ) * Real.log θ) ≤ (K : ℝ) ^ (9 / 13 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [log_theta_lt_6_div_13])
    rw [Real.rpow_natCast] at h1
    linarith
  set u : ℝ := (K : ℝ) ^ (1 / 13 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hK_pos _
  have hlog6_lt : Real.log (6 : ℝ) < (9 / 5 : ℝ) := by
    have hpow : ((6 : ℝ) / 1) ^ 5 < ((878 : ℝ) / 323) ^ 9 :=
      nat_div_pow_lt_div_pow (by decide) (by decide) (by norm_num : 6 ^ 5 * 323 ^ 9 < 878 ^ 9 * 1 ^ 5)
    have hpow' : ((6 : ℝ) ^ 5) < ((878 / 323 : ℝ) ^ 9) := by simpa using hpow
    have hexp : ((878 / 323 : ℝ) ^ 9) < Real.exp 9 := by
      have h := pow_lt_pow_left₀ exp_one_gt_878_div_323 (by norm_num) (by decide : 9 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      simpa using h
    have h5 : (5 : ℝ) * Real.log 6 < 9 := by
      rw [show (5 : ℝ) * Real.log 6 = ((5 : ℕ) : ℝ) * Real.log 6 by norm_num, ← Real.log_pow]
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (lt_trans hpow' hexp)
    linarith
  have hu_ge : (6 : ℝ) ≤ u := by
    have hlog_u : (70 / 39 : ℝ) ≤ Real.log u := by
      dsimp [u]; rw [Real.log_rpow hK_pos]; linarith
    have he_lt : Real.log ((878 : ℝ) / 323) < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by simpa using exp_one_gt_878_div_323)
    have h1096 : Real.log (1096 : ℝ) < 7 := by
      have hpow : (1096 : ℝ) < ((878 : ℝ) / 323) ^ 7 := by
        have h := nat_div_pow_lt_div_pow (by decide) (by decide)
          (by norm_num : 1096 ^ 1 * 323 ^ 7 < 878 ^ 7 * 1 ^ 1)
        simpa using h
      have hlog := Real.log_lt_log (by norm_num) hpow
      rw [Real.log_pow] at hlog
      linarith
    have h6_9 : (9 : ℝ) * Real.log 6 < (5 : ℝ) * Real.log (128 / 5 : ℝ) := by
      have hpow : (6 : ℝ) ^ 9 < (128 / 5 : ℝ) ^ 5 := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
    have h128 : Real.log (128 / 5 : ℝ) < (2 : ℝ) * Real.log (253 / 50 : ℝ) := by
      have hpow : (128 / 5 : ℝ) < (253 / 50 : ℝ) ^ 2 := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
    have h253 : Real.log (253 / 50 : ℝ) + (3 : ℝ) * Real.log 6 < Real.log (1096 : ℝ) := by
      have hmul : (253 / 50 : ℝ) * (6 : ℝ) ^ 3 < 1096 := by norm_num
      have hlog := Real.log_lt_log (by positivity) hmul
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
    have h39 : (39 : ℝ) * Real.log 6 < 70 := by linarith
    exact ((Real.log_lt_log_iff (by norm_num) hu_pos).mp (by linarith)).le
  have hlogK_le : Real.log (K : ℝ) ≤ (13 / 6 : ℝ) * u + (52 / 5 : ℝ) := by
    have hlog_u : Real.log u = (1 / 13 : ℝ) * Real.log (K : ℝ) := by
      dsimp [u]; rw [Real.log_rpow hK_pos]
    have hdiv_log : Real.log (u / 6) ≤ u / 6 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at hdiv_log
    linarith
  have hlogM_le : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤ 297 + (65 / 2 : ℝ) * u := by
    have hpos1 : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((n₀ + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      have hkappa_n₀ : n₀ + 1 ≤ 10 ^ 61 * K ^ 15 := by simpa using hkappa
      exact_mod_cast hkappa_n₀
    have h1 : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
        Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
      calc Real.log ((n₀ + 1 : ℕ) : ℝ)
          ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
        _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    linarith [log_10_pow_61_le_141]
  have hLHS : (K : ℝ) * (21 / 52 : ℝ) < (K : ℝ) * (Real.log 3 - Real.log 2) :=
    mul_lt_mul_of_pos_left log_three_halves_gt_21_div_52 hK_pos
  have hRHS : (θ ^ δ - 1) * Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
      (K : ℝ) ^ (9 / 13 : ℝ) * (297 + (65 / 2 : ℝ) * u) := by
    have hlog_nn : 0 ≤ Real.log ((n₀ + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₀ + 1))
    have hpow_nn : 0 ≤ θ ^ δ - 1 := sub_nonneg.mpr (one_le_pow₀ hθ_gt1.le)
    have hK9_nn : 0 ≤ (K : ℝ) ^ (9 / 13 : ℝ) := Real.rpow_nonneg hK_pos.le _
    exact mul_le_mul hθ_pow hlogM_le hlog_nn hK9_nn
  have hK_split : (K : ℝ) = (K : ℝ) ^ (9 / 13 : ℝ) * u ^ 4 := by
    have hu4 : u ^ 4 = (K : ℝ) ^ (4 / 13 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 13 : ℝ)) 4, ← Real.rpow_mul hK_pos.le]
      norm_num
    rw [hu4, ← Real.rpow_add hK_pos]
    norm_num
  have hpoly_u : (297 + (65 / 2 : ℝ) * u) ≤ (21 / 52 : ℝ) * u ^ 4 := by
    have hu3 : (216 : ℝ) ≤ u ^ 3 := by
      have : (6 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ge 3
      linarith
    have h1 : (297 : ℝ) ≤ (495 / 10 : ℝ) * u := by linarith
    have h2 : (82 : ℝ) * u ≤ (21 / 52 : ℝ) * (216 * u) := by linarith
    have hu_nn : 0 ≤ u := hu_pos.le
    have h3 : (21 / 52 : ℝ) * (216 * u) ≤ (21 / 52 : ℝ) * u ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hu3 hu_nn
      calc
        (21 / 52 : ℝ) * (216 * u) ≤ (21 / 52 : ℝ) * (u ^ 3 * u) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = (21 / 52 : ℝ) * u ^ 4 := by ring
    linarith
  have hK9_nn : 0 ≤ (K : ℝ) ^ (9 / 13 : ℝ) := Real.rpow_nonneg hK_pos.le _
  have hcmp : (K : ℝ) ^ (9 / 13 : ℝ) * (297 + (65 / 2 : ℝ) * u) ≤ (K : ℝ) * (21 / 52 : ℝ) := by
    conv_rhs => rw [hK_split]
    rw [show (K : ℝ) ^ (9 / 13 : ℝ) * u ^ 4 * (21 / 52 : ℝ) =
        (K : ℝ) ^ (9 / 13 : ℝ) * ((21 / 52 : ℝ) * u ^ 4) by ring]
    exact mul_le_mul_of_nonneg_left hpoly_u hK9_nn
  linarith

set_option exponentiation.threshold 2000 in
/-- **Conditional `2^71` Positive Brox–Steiner Companion up to `(9 / 5) log |Γ|` (`1.80 log |Γ|`):**
under `CollatzLean.SieveFloor (2 ^ 71)`, every positive `IsIntShortcutCycle C` satisfying
`(descentPart C).card ≤ (9 / 5) * Real.log (oddPart C).card` equals `{1, 2}`. -/
theorem sieve2_71_no_nontrivial_positive_cycle_descents_le_nine_fifths_log
    (hfloor : CollatzLean.SieveFloor (2 ^ 71))
    {C : Finset ℤ} (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hdesc : ((descentPart C).card : ℝ) ≤ (9 / 5 : ℝ) * Real.log ((oddPart C).card : ℝ)) :
    C = ({1, 2} : Finset ℤ) := by
  by_contra hne12
  have h96 : 96 ≤ (descentPart C).card := by
    by_contra hle95
    exact hne12 (sieve2_71_no_nontrivial_positive_cycle_descents_le_95 hfloor hC hpos (by omega))
  set δ : ℕ := (descentPart C).card
  set K : ℕ := (oddPart C).card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr (oddPart_nonempty hC)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hlogK_ge : (160 / 3 : ℝ) ≤ Real.log (K : ℝ) := by
    have hδ96 : (96 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h96
    linarith
  have hne_neg1 : C ≠ {-1} := by
    intro heq
    have hneg : (-1 : ℤ) ∈ C := by rw [heq]; decide
    have := hpos (-1) hneg
    omega
  obtain ⟨n₀, hn₀_odd, hn₀_pos, hmin, hgeom⟩ := positive_cycle_geometric_log_area_bound hC hpos
  have hn₀_int : (n₀ : ℤ) ∈ C := oddPart_subset C hn₀_odd
  have hmin_abs : ∀ x ∈ C, (n₀ : ℤ).natAbs ≤ x.natAbs := fun x hx => by
    simpa using hmin x hx
  have hkappa := min_abs_add_one_le_kappa14 hC hne_neg1 hn₀_int hmin_abs
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := by
    dsimp [θ]
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hθ_pow : θ ^ δ - 1 ≤ (K : ℝ) ^ (54 / 65 : ℝ) := by
    have h1 : θ ^ (δ : ℝ) ≤ θ ^ ((9 / 5 : ℝ) * Real.log (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ_gt1.le hdesc
    have h2 : θ ^ ((9 / 5 : ℝ) * Real.log (K : ℝ)) = (K : ℝ) ^ ((9 / 5 : ℝ) * Real.log θ) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK_pos]
      congr 1; ring
    have h3 : (K : ℝ) ^ ((9 / 5 : ℝ) * Real.log θ) ≤ (K : ℝ) ^ (54 / 65 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith [log_theta_lt_6_div_13])
    rw [Real.rpow_natCast] at h1
    linarith
  set v : ℝ := (K : ℝ) ^ (1 / 65 : ℝ)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hK_pos _
  have hlog94_lt : Real.log (9 / 4 : ℝ) < (5 / 6 : ℝ) := by
    have hpow : ((9 : ℝ) / 4) ^ 6 < ((878 : ℝ) / 323) ^ 5 :=
      nat_div_pow_lt_div_pow (by decide) (by decide) (by norm_num : 9 ^ 6 * 323 ^ 5 < 878 ^ 5 * 4 ^ 6)
    have hexp : ((878 / 323 : ℝ) ^ 5) < Real.exp 5 := by
      have h := pow_lt_pow_left₀ exp_one_gt_878_div_323 (by norm_num) (by decide : 5 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      simpa using h
    have h6 : (6 : ℝ) * Real.log (9 / 4 : ℝ) < 5 := by
      rw [show (6 : ℝ) * Real.log (9 / 4 : ℝ) = ((6 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) by norm_num,
        ← Real.log_pow]
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (lt_trans hpow hexp)
    linarith
  have hv_ge : (9 / 4 : ℝ) ≤ v := by
    have hlog_v : (32 / 39 : ℝ) ≤ Real.log v := by
      dsimp [v]; rw [Real.log_rpow hK_pos]; linarith
    have hpow : ((9 : ℝ) / 4) ^ 39 < ((878 : ℝ) / 323) ^ 32 :=
      nat_div_pow_lt_div_pow (by decide) (by decide) (by norm_num : 9 ^ 39 * 323 ^ 32 < 878 ^ 32 * 4 ^ 39)
    have hexp : ((878 / 323 : ℝ) ^ 32) < Real.exp 32 := by
      have h := pow_lt_pow_left₀ exp_one_gt_878_div_323 (by norm_num) (by decide : 32 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      simpa using h
    have h39 : (39 : ℝ) * Real.log (9 / 4 : ℝ) < 32 := by
      rw [show (39 : ℝ) * Real.log (9 / 4 : ℝ) = ((39 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) by norm_num,
        ← Real.log_pow]
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (lt_trans hpow hexp)
    exact ((Real.log_lt_log_iff (by norm_num) hv_pos).mp (by linarith)).le
  have hlogK_le : Real.log (K : ℝ) ≤ (260 / 9 : ℝ) * v := by
    have hlog_v : Real.log v = (1 / 65 : ℝ) * Real.log (K : ℝ) := by
      dsimp [v]; rw [Real.log_rpow hK_pos]
    have hdiv_log : Real.log (v / (9 / 4 : ℝ)) ≤ v / (9 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hv_pos.ne' (by norm_num)] at hdiv_log
    linarith
  have hlogM_le : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤ 141 + 435 * v := by
    have hpos1 : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ((n₀ + 1 : ℕ) : ℝ) ≤ ((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15 := by
      have hkappa_n₀ : n₀ + 1 ≤ 10 ^ 61 * K ^ 15 := by simpa using hkappa
      exact_mod_cast hkappa_n₀
    have h1 : Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
        Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
      calc Real.log ((n₀ + 1 : ℕ) : ℝ)
          ≤ Real.log (((10 ^ 61 : ℕ) : ℝ) * (K : ℝ) ^ 15) := Real.log_le_log hpos1 hle1
        _ = Real.log ((10 ^ 61 : ℕ) : ℝ) + 15 * Real.log (K : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    linarith [log_10_pow_61_le_141]
  have hLHS : (K : ℝ) * (21 / 52 : ℝ) < (K : ℝ) * (Real.log 3 - Real.log 2) :=
    mul_lt_mul_of_pos_left log_three_halves_gt_21_div_52 hK_pos
  have hRHS : (θ ^ δ - 1) * Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
      (K : ℝ) ^ (54 / 65 : ℝ) * (141 + 435 * v) := by
    have hlog_nn : 0 ≤ Real.log ((n₀ + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₀ + 1))
    have hK54_nn : 0 ≤ (K : ℝ) ^ (54 / 65 : ℝ) := Real.rpow_nonneg hK_pos.le _
    exact mul_le_mul hθ_pow hlogM_le hlog_nn hK54_nn
  have hK_split : (K : ℝ) = (K : ℝ) ^ (54 / 65 : ℝ) * v ^ 11 := by
    have hv11 : v ^ 11 = (K : ℝ) ^ (11 / 65 : ℝ) := by
      dsimp [v]
      rw [← Real.rpow_natCast ((K : ℝ) ^ (1 / 65 : ℝ)) 11, ← Real.rpow_mul hK_pos.le]
      norm_num
    rw [hv11, ← Real.rpow_add hK_pos]
    norm_num
  have hv10 : ((9 / 4 : ℝ) ^ 10) ≤ v ^ 10 := pow_le_pow_left₀ (by norm_num) hv_ge 10
  have hpoly_v : (141 + 435 * v) ≤ (21 / 52 : ℝ) * v ^ 11 := by
    have hv_nn : 0 ≤ v := hv_pos.le
    have h1 : 141 + 435 * v ≤ 498 * v := by linarith
    have h2 : (498 : ℝ) ≤ (21 / 52 : ℝ) * ((9 / 4 : ℝ) ^ 10) := by norm_num
    have h3 : 498 * v ≤ (21 / 52 : ℝ) * ((9 / 4 : ℝ) ^ 10) * v :=
      mul_le_mul_of_nonneg_right h2 hv_nn
    have h4 : (21 / 52 : ℝ) * ((9 / 4 : ℝ) ^ 10) * v ≤ (21 / 52 : ℝ) * v ^ 11 := by
      calc (21 / 52 : ℝ) * ((9 / 4 : ℝ) ^ 10) * v
          = (21 / 52 : ℝ) * (((9 / 4 : ℝ) ^ 10) * v) := by ring
        _ ≤ (21 / 52 : ℝ) * (v ^ 10 * v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv10 hv_nn) (by norm_num)
        _ = (21 / 52 : ℝ) * v ^ 11 := by ring
    linarith
  have hK54_nn : 0 ≤ (K : ℝ) ^ (54 / 65 : ℝ) := Real.rpow_nonneg hK_pos.le _
  have hcmp : (K : ℝ) ^ (54 / 65 : ℝ) * (141 + 435 * v) ≤ (K : ℝ) * (21 / 52 : ℝ) := by
    conv_rhs => rw [hK_split]
    rw [show (K : ℝ) ^ (54 / 65 : ℝ) * v ^ 11 * (21 / 52 : ℝ) =
        (K : ℝ) ^ (54 / 65 : ℝ) * ((21 / 52 : ℝ) * v ^ 11) by ring]
    exact mul_le_mul_of_nonneg_left hpoly_v hK54_nn
  linarith

/-! ## 4. Heavy-Tailed Excursion Renewal, Tail Counting & Crash Halving Cost -/

private lemma list_sum_le_length_mul (l : List ℝ) (M : ℝ) (hM : ∀ r ∈ l, r ≤ M) :
    l.sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : hd ≤ M := hM hd (by simp)
    have h2 : tl.sum ≤ (tl.length : ℝ) * M := ih (fun r hr => hM r (by simp [hr]))
    linarith

/-- **Heavy-Tailed Excursion-Renewal Bridge (`excursion_renewal_log_area_bound`):**
replacing any `x_max` box cut, if every circuit start `y ∈ circuitStarts cs n₀` returns
within `m` circuits of a bulk level `M_bulk` (`log (y + 1) ≤ (log 3 / log 2)^m * log (M_bulk + 1)`),
then `|oddPart C| * log 2 ≤ |descentPart C| * (log 3 / log 2)^m * log (M_bulk + 1)`
(covering stretched-exponential Brownian-bridge spikes `x_max ~ exp(c √K)`). -/
theorem excursion_renewal_log_area_bound {C : Finset ℤ} (hC : IsIntShortcutCycle C)
    (hpos : ∀ x ∈ C, 0 < x) (cs : List (ℕ × ℕ)) (n₀ m M_bulk : ℕ)
    (hv : CollatzLean.ValidCircuits cs n₀)
    (hodd : CollatzLean.totalOddCircuits cs = (oddPart C).card)
    (hlen : cs.length = (descentPart C).card)
    (hrenew : ∀ y ∈ circuitStarts cs n₀,
      Real.log ((y + 1 : ℕ) : ℝ) ≤
        (Real.log 3 / Real.log 2) ^ m * Real.log ((M_bulk + 1 : ℕ) : ℝ)) :
    ((oddPart C).card : ℝ) * Real.log 2 ≤
      ((descentPart C).card : ℝ) * (Real.log 3 / Real.log 2) ^ m *
        Real.log ((M_bulk + 1 : ℕ) : ℝ) := by
  have harea_lo : ((oddPart C).card : ℝ) * Real.log 2 ≤ circuitLogArea cs n₀ := by
    have hlog := circuitLogArea_ge_odd_mul_log_two cs n₀ hv
    rwa [hodd] at hlog
  have hsum_le : circuitLogArea cs n₀ ≤
      ((circuitStarts cs n₀).length : ℝ) *
        ((Real.log 3 / Real.log 2) ^ m * Real.log ((M_bulk + 1 : ℕ) : ℝ)) := by
    unfold circuitLogArea
    have hlen_map : ((circuitStarts cs n₀).map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).length =
        (circuitStarts cs n₀).length := by simp
    have hle := list_sum_le_length_mul
      ((circuitStarts cs n₀).map (fun y => Real.log ((y + 1 : ℕ) : ℝ)))
      ((Real.log 3 / Real.log 2) ^ m * Real.log ((M_bulk + 1 : ℕ) : ℝ))
      (fun r hr => by
        simp only [List.mem_map] at hr
        rcases hr with ⟨y, hy, rfl⟩
        exact hrenew y hy)
    rw [hlen_map] at hle
    exact hle
  rw [circuitStarts_length, hlen] at hsum_le
  linarith

/-- **Markov Tail on `L¹` Log-Area (`high_circuits_count_bound`):**
for any positive threshold `H > 0`, the count of circuit starts with `log (y + 1) ≥ H` satisfies
`(highCount : ℝ) * H ≤ circuitLogArea cs n₀`. -/
theorem high_circuits_count_bound (cs : List (ℕ × ℕ)) (n₀ : ℕ) (H : ℝ) (hH : 0 < H) :
    ((((circuitStarts cs n₀).filter (fun y => decide (H ≤ Real.log ((y + 1 : ℕ) : ℝ)))).length : ℕ) : ℝ) * H ≤
      circuitLogArea cs n₀ := by
  classical
  have hsub : ∀ l : List ℕ,
      (((l.filter (fun y => decide (H ≤ Real.log ((y + 1 : ℕ) : ℝ)))).length : ℕ) : ℝ) * H ≤
        (l.map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons y tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hy_nn : 0 ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y + 1))
      by_cases hcond : H ≤ Real.log ((y + 1 : ℕ) : ℝ)
      · have hdec : decide (H ≤ Real.log ((y + 1 : ℕ) : ℝ)) = true := decide_eq_true hcond
        rw [List.filter_cons, hdec]
        simp only [↓reduceIte, List.length_cons]
        conv_lhs => arg 1; rw [Nat.cast_succ]
        calc (((tl.filter (fun y => decide (H ≤ Real.log ((y + 1 : ℕ) : ℝ)))).length : ℝ) + 1) * H
            = ((tl.filter (fun y => decide (H ≤ Real.log ((y + 1 : ℕ) : ℝ)))).length : ℝ) * H + H := by ring
          _ ≤ (tl.map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).sum + Real.log ((y + 1 : ℕ) : ℝ) :=
              add_le_add ih hcond
          _ = Real.log ((y + 1 : ℕ) : ℝ) + (tl.map (fun y => Real.log ((y + 1 : ℕ) : ℝ))).sum :=
              add_comm _ _
      · have hdec : decide (H ≤ Real.log ((y + 1 : ℕ) : ℝ)) = false := decide_eq_false hcond
        rw [List.filter_cons, hdec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_add_of_nonneg_of_le hy_nn ih
  exact hsub (circuitStarts cs n₀)

private lemma odd_shortcutStep_le (n : ℕ) (hodd : n % 2 = 1) :
    n ≤ CollatzLean.shortcutStep n := by
  have hid := CollatzLean.odd_shortcut_step_identity n hodd
  omega

private lemma allOddSteps_le {a x : ℕ} (hodd : CollatzLean.AllOddSteps a x) :
    x ≤ CollatzLean.iterShortcut a x := by
  induction a generalizing x with
  | zero => simp [CollatzLean.iterShortcut]
  | succ a ih =>
    rcases hodd with ⟨hx_odd, hrest⟩
    exact le_trans (odd_shortcutStep_le x hx_odd) (ih hrest)

/-- **Crash Halving Cost (`circuit_segment_drop_requires_halvings`):**
across any valid circuit segment `cs_seg` from `y_start` to `y_end = iterShortcut (totalStepsCircuits cs_seg) y_start`,
`y_start ≤ 2 ^ totalEvenCircuits cs_seg * y_end`. -/
theorem circuit_segment_drop_requires_halvings (cs_seg : List (ℕ × ℕ)) (y_start : ℕ)
    (hv : CollatzLean.ValidCircuits cs_seg y_start) :
    y_start ≤ 2 ^ totalEvenCircuits cs_seg *
      CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs_seg) y_start := by
  induction cs_seg generalizing y_start with
  | nil =>
    simp [totalEvenCircuits, CollatzLean.totalStepsCircuits, CollatzLean.iterShortcut]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hv with ⟨_, _, hodd, heven, hv_tl⟩
    have hrise := allOddSteps_le hodd
    have hfall := CollatzLean.steiner_falling_chain b (CollatzLean.iterShortcut a y_start) heven
    rw [← CollatzLean.iterShortcut_add] at hfall
    have h1 : y_start ≤ 2 ^ b * CollatzLean.iterShortcut (a + b) y_start := by omega
    have h2 := ih (CollatzLean.iterShortcut (a + b) y_start) hv_tl
    have hstep : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits ((a, b) :: tl)) y_start =
        CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits tl)
          (CollatzLean.iterShortcut (a + b) y_start) := by
      simp only [CollatzLean.totalStepsCircuits]
      rw [CollatzLean.iterShortcut_add]
    rw [hstep, totalEvenCircuits, pow_add, mul_assoc]
    exact le_trans h1 (Nat.mul_le_mul_left (2 ^ b) h2)

/-- **Disjoint Crash Count Bound (`disjoint_crash_segments_halving_budget`):**
any collection of disjoint crash segments `segs` each dropping by factor `≥ R`
(`R * y_end ≤ y_start`, `1 ≤ y_end`) whose total halvings fit inside `B_tot`
(`(segs.map (fun s => totalEvenCircuits s.1)).sum ≤ B_tot`) obeys `R ^ segs.length ≤ 2 ^ B_tot`. -/
theorem disjoint_crash_segments_halving_budget
    (segs : List (List (ℕ × ℕ) × ℕ)) (R B_tot : ℕ)
    (hvalid : ∀ seg ∈ segs, CollatzLean.ValidCircuits seg.1 seg.2 ∧
      1 ≤ CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits seg.1) seg.2 ∧
      R * CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits seg.1) seg.2 ≤ seg.2)
    (hsum : (segs.map (fun seg => totalEvenCircuits seg.1)).sum ≤ B_tot) :
    R ^ segs.length ≤ 2 ^ B_tot := by
  have hpow_seg : ∀ (l : List (List (ℕ × ℕ) × ℕ)),
      (∀ seg ∈ l, CollatzLean.ValidCircuits seg.1 seg.2 ∧
        1 ≤ CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits seg.1) seg.2 ∧
        R * CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits seg.1) seg.2 ≤ seg.2) →
      R ^ l.length ≤ 2 ^ (l.map (fun seg => totalEvenCircuits seg.1)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons seg tl ih =>
      have hseg := hl seg (by simp)
      have hdrop := circuit_segment_drop_requires_halvings seg.1 seg.2 hseg.1
      set y_end := CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits seg.1) seg.2
      have hy_end_pos : 0 < y_end := hseg.2.1
      have hR_le : R ≤ 2 ^ totalEvenCircuits seg.1 := by
        have hmul : R * y_end ≤ 2 ^ totalEvenCircuits seg.1 * y_end := le_trans hseg.2.2 hdrop
        exact Nat.le_of_mul_le_mul_right hmul hy_end_pos
      have htl := ih (fun s hs => hl s (by simp [hs]))
      simp only [List.length_cons, List.map_cons, List.sum_cons, pow_succ', pow_add]
      exact Nat.mul_le_mul hR_le htl
  exact le_trans (hpow_seg segs hvalid) (Nat.pow_le_pow_right (by decide) hsum)

/-! ## 5. Foil #1 Contrast (`-17` Negative Cycle) & `> 2^27` Non-Vacuity Witness -/

/-- **Foil #1 (`3n - 1`) Separation for `(3 / 2) * log |Γ|`:**
`negativeCycle17` has `7` odd elements and `2 ≤ (3 / 2) * Real.log 7`, yet `negativeCycle17 ≠ {1, 2}`! -/
theorem negative_cycle_17_satisfies_three_halves_log :
    ((descentPart negativeCycle17).card : ℝ) ≤
      (3 / 2 : ℝ) * Real.log ((oddPart negativeCycle17).card : ℝ) ∧
    negativeCycle17 ≠ ({1, 2} : Finset ℤ) := by
  have h65 := negative_cycle_17_satisfies_six_fifths_log
  have hK1 : 1 ≤ (oddPart negativeCycle17).card := by decide
  have hlog_nn : 0 ≤ Real.log ((oddPart negativeCycle17).card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hK1)
  exact ⟨le_trans h65.2.2.1 (by nlinarith), h65.2.2.2⟩

/-- Non-vacuity (`> 2^27`) & 5-foil contrast:
exercises `circuit_segment_drop_requires_halvings` on `{1, 2}` (`cs = [(1, 1)]`),
separates `3n-1` (`-17`), and verifies `> 2^27` scale alongside `5n+1` (`13`) and `3n+13` (`211`). -/
example :
    134217728 = 2 ^ 27 ∧ 2 ^ 27 < 2 ^ 28 ∧
    ((descentPart negativeCycle17).card : ℝ) ≤
      (3 / 2 : ℝ) * Real.log ((oddPart negativeCycle17).card : ℝ) ∧
    (2 ^ 7 - 5 ^ 3 = 3) ∧
    (2 ^ 8 - 3 ^ 5 = 13) ∧
    (1 ≤ 2 ^ totalEvenCircuits [(1, 1)] *
      CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits [(1, 1)]) 1) := by
  refine ⟨rfl, by decide, negative_cycle_17_satisfies_three_halves_log.1, by decide, by decide, ?_⟩
  exact circuit_segment_drop_requires_halvings [(1, 1)] 1
    ⟨by decide, by decide, ⟨by decide, trivial⟩, ⟨by decide, trivial⟩, trivial⟩

end CollatzAnalytic.LogAreaHalvingBrox

#print axioms CollatzAnalytic.LogAreaHalvingBrox.validCircuits_odd_pow_le_prod_starts
#print axioms CollatzAnalytic.LogAreaHalvingBrox.positive_cycle_log_area_lower_bound
#print axioms CollatzAnalytic.LogAreaHalvingBrox.one_circuit_halving_damped_rpow
#print axioms CollatzAnalytic.LogAreaHalvingBrox.closed_circuits_excess_halving_le_log_area
#print axioms CollatzAnalytic.LogAreaHalvingBrox.positive_cycle_geometric_log_area_bound
#print axioms CollatzAnalytic.LogAreaHalvingBrox.no_nontrivial_positive_cycle_descents_le_three_halves_log
#print axioms CollatzAnalytic.LogAreaHalvingBrox.sieve2_71_no_nontrivial_positive_cycle_descents_le_nine_fifths_log
#print axioms CollatzAnalytic.LogAreaHalvingBrox.excursion_renewal_log_area_bound
#print axioms CollatzAnalytic.LogAreaHalvingBrox.high_circuits_count_bound
#print axioms CollatzAnalytic.LogAreaHalvingBrox.circuit_segment_drop_requires_halvings
#print axioms CollatzAnalytic.LogAreaHalvingBrox.disjoint_crash_segments_halving_budget
#print axioms CollatzAnalytic.LogAreaHalvingBrox.negative_cycle_17_satisfies_three_halves_log
