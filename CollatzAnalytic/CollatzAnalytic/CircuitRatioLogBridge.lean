import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CollatzLean.LaurentSimonsDeWeger

/-!
# Exact Real Circuit Ratio Product & Linear-Form Log-Sum Bridge

Formalizes the exact product decomposition of `2 ^ S / 3 ^ A` over a circuit cycle and
its logarithmic upper bound `< ∑ (1 / x_i)` in both `Fin m` and `CollatzLean.ValidCircuits`
list forms:

- `circuit_step_ratio_real`: exact algebraic identity
  `2 ^ (a + b) / 3 ^ a = (x / x_next) * (1 + (1 - (2 / 3) ^ a) / x)`.
- `cycle_ratio_eq_prod` & `validCircuits_ratio_eq_prod`:
  `2 ^ S / 3 ^ A = ∏ (1 + (1 - (2 / 3) ^ a_i) / x_i)`.
- `cycle_linear_form_lt_sum_inv` & `validCircuits_linear_form_lt_inv_sum`:
  `S * Real.log 2 - A * Real.log 3 < ∑ (1 / x_i)`.
-/

namespace CollatzAnalytic

open CollatzLean
open scoped BigOperators

/-! ### Section 1: `Fin m`-Indexed Cycle Ratio Product & Log-Sum Bound -/

/-- Exact single-circuit ratio in `ℝ`:
    if `2 ^ a * (y + 1) = 3 ^ a * (x + 1)` and `y = 2 ^ b * x_next` with `x, x_next > 0`,
    then `2 ^ (a + b) / 3 ^ a = (x / x_next) * (1 + (1 - (2 / 3) ^ a) / x)`. -/
theorem circuit_step_ratio_real (x x_next y a b : ℕ)
    (hx : 0 < x) (hx_next : 0 < x_next)
    (h_odd : 2 ^ a * (y + 1) = 3 ^ a * (x + 1))
    (h_fall : y = 2 ^ b * x_next) :
    (2 : ℝ) ^ (a + b) / (3 : ℝ) ^ a =
      ((x : ℝ) / (x_next : ℝ)) * (1 + (1 - (2 / 3 : ℝ) ^ a) / (x : ℝ)) := by
  have hx_r : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
  have hxn_r : (x_next : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx_next)
  have h3_r : (3 : ℝ) ^ a ≠ 0 := by positivity
  have h_odd_r : (2 : ℝ) ^ a * ((y : ℝ) + 1) = (3 : ℝ) ^ a * ((x : ℝ) + 1) := by
    exact_mod_cast h_odd
  have h_fall_r : (y : ℝ) = (2 : ℝ) ^ b * (x_next : ℝ) := by
    exact_mod_cast h_fall
  rw [div_pow, pow_add]
  field_simp [hx_r, hxn_r, h3_r]
  calc
    (2 : ℝ) ^ a * (2 : ℝ) ^ b * (x_next : ℝ)
        = (2 : ℝ) ^ a * (y : ℝ) := by rw [h_fall_r]; ring
    _ = (2 : ℝ) ^ a * ((y : ℝ) + 1) - (2 : ℝ) ^ a := by ring
    _ = (3 : ℝ) ^ a * ((x : ℝ) + 1) - (2 : ℝ) ^ a := by rw [h_odd_r]
    _ = (3 : ℝ) ^ a * (x : ℝ) + ((3 : ℝ) ^ a - (2 : ℝ) ^ a) := by ring

/-- Cyclic telescoping of `∏ i : Fin m, (x i : ℝ) / (x ((i + 1) % m) : ℝ) = 1`. -/
theorem prod_cyclic_ratio_eq_one {m : ℕ} (hm : 0 < m) (x : Fin m → ℕ) (hx : ∀ i, 0 < x i) :
    (∏ i : Fin m, ((x i : ℝ) / (x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : ℝ))) = 1 := by
  have h_ne : ∀ i : Fin m, (x i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hx i))
  rw [Finset.prod_div_distrib]
  let shift : Fin m ≃ Fin m := {
    toFun := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
    invFun := fun j => ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩
    left_inv := fun i => by
      ext
      simp only
      have hi := i.isLt
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h_top | h_lt
      · have h_m : i.val + 1 = m := by omega
        simp [h_m]
        omega
      · rw [Nat.mod_eq_of_lt h_lt]
        have h_eq : i.val + 1 + m - 1 = i.val + m := by omega
        rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    right_inv := fun j => by
      ext
      simp only
      have hj := j.isLt
      rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
      · simp only [hj0, zero_add]
        have h_lt : m - 1 < m := by omega
        rw [Nat.mod_eq_of_lt h_lt]
        have h_eq : m - 1 + 1 = m := by omega
        simp [h_eq]
      · have h_eq : j.val + m - 1 = (j.val - 1) + m := by omega
        rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < m)]
        have h_eq2 : j.val - 1 + 1 = j.val := by omega
        rw [h_eq2, Nat.mod_eq_of_lt hj]
  }
  have h_denom :
      (∏ i : Fin m, (x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : ℝ)) =
      (∏ i : Fin m, (x i : ℝ)) :=
    Fintype.prod_equiv shift _ _ (fun _ => rfl)
  rw [h_denom, div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => h_ne i))]

/-- **Exact Cycle Product Formula in `ℝ` (`Fin m`):**
    `(2 : ℝ) ^ (∑ i, (a i + b i)) / (3 : ℝ) ^ (∑ i, a i) = ∏ i, (1 + (1 - (2 / 3) ^ a_i) / x_i)`. -/
theorem cycle_ratio_eq_prod {m : ℕ} (hm : 0 < m)
    (x y a b : Fin m → ℕ)
    (hx : ∀ i, 0 < x i)
    (h_odd : ∀ i, 2 ^ (a i) * (y i + 1) = 3 ^ (a i) * (x i + 1))
    (h_fall : ∀ i : Fin m, y i = 2 ^ (b i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) :
    (2 : ℝ) ^ (∑ i, (a i + b i)) / (3 : ℝ) ^ (∑ i, a i) =
      ∏ i : Fin m, (1 + (1 - (2 / 3 : ℝ) ^ (a i)) / (x i : ℝ)) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  have h_step : ∀ i : Fin m,
      (2 : ℝ) ^ (a i + b i) / (3 : ℝ) ^ (a i) =
      ((x i : ℝ) / (x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : ℝ)) *
        (1 + (1 - (2 / 3 : ℝ) ^ (a i)) / (x i : ℝ)) :=
    fun i => circuit_step_ratio_real (x i) _ (y i) (a i) (b i)
      (hx i) (hx _) (h_odd i) (h_fall i)
  simp_rw [h_step, Finset.prod_mul_distrib, prod_cyclic_ratio_eq_one hm x hx, one_mul]

/-- **Strict Linear-Form Upper Bound (`Fin m`):**
    `S * Real.log 2 - A * Real.log 3 < ∑ i, (1 : ℝ) / (x i : ℝ)`. -/
theorem cycle_linear_form_lt_sum_inv {m : ℕ} (hm : 0 < m)
    (x y a b : Fin m → ℕ)
    (hx : ∀ i, 0 < x i)
    (ha : ∀ i, 1 ≤ a i)
    (h_odd : ∀ i, 2 ^ (a i) * (y i + 1) = 3 ^ (a i) * (x i + 1))
    (h_fall : ∀ i : Fin m, y i = 2 ^ (b i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) :
    ((∑ i, (a i + b i) : ℕ) : ℝ) * Real.log 2 - ((∑ i, a i : ℕ) : ℝ) * Real.log 3 <
      ∑ i : Fin m, (1 : ℝ) / (x i : ℝ) := by
  let A := ∑ i, a i
  let S := ∑ i, (a i + b i)
  have h_prod := cycle_ratio_eq_prod hm x y a b hx h_odd h_fall
  let u : Fin m → ℝ := fun i => (1 - (2 / 3 : ℝ) ^ (a i)) / (x i : ℝ)
  have hu_pos : ∀ i, 0 < u i := by
    intro i
    apply div_pos
    · have hlt : (2 / 3 : ℝ) ^ (a i) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by have := ha i; omega)
      linarith
    · exact Nat.cast_pos.mpr (hx i)
  have h1u_pos : ∀ i, 0 < 1 + u i := fun i => by linarith [hu_pos i]
  have h_lhs_log :
      Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ A) = (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_rhs_log :
      Real.log (∏ i : Fin m, (1 + u i)) = ∑ i : Fin m, Real.log (1 + u i) :=
    Real.log_prod (fun i _ => ne_of_gt (h1u_pos i))
  have h_eq : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 = ∑ i : Fin m, Real.log (1 + u i) := by
    rw [← h_lhs_log, h_prod, h_rhs_log]
  rw [h_eq]
  apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
  intro i _
  have h_log_le : Real.log (1 + u i) ≤ u i := by
    linarith [Real.log_le_sub_one_of_pos (h1u_pos i)]
  have h_u_lt : u i < (1 : ℝ) / (x i : ℝ) := by
    dsimp [u]
    apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr (hx i))
    have : 0 < (2 / 3 : ℝ) ^ (a i) := by positivity
    linarith
  exact lt_of_le_of_lt h_log_le h_u_lt

/-! ### Section 2: `CollatzLean.ValidCircuits` List Companions -/

/-- Exact product `∏ (1 + (1 - (2 / 3) ^ a_i) / x_i)` along a circuit list starting at `x`. -/
noncomputable def circuitRatioProd : List (ℕ × ℕ) → ℕ → ℝ
  | [], _ => 1
  | (a, b) :: rest, x =>
      (1 + (1 - (2 / 3 : ℝ) ^ a) / (x : ℝ)) * circuitRatioProd rest (iterShortcut (a + b) x)

/-- Reciprocal sum `∑ (1 / x_i)` along a circuit list starting at `x`. -/
noncomputable def circuitInvSum : List (ℕ × ℕ) → ℕ → ℝ
  | [], _ => 0
  | (a, b) :: rest, x =>
      (1 : ℝ) / (x : ℝ) + circuitInvSum rest (iterShortcut (a + b) x)

private theorem shortcutStep_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ shortcutStep n := by
  unfold shortcutStep
  split <;> omega

private theorem iterShortcut_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ iterShortcut k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    simp only [iterShortcut]
    exact ih (shortcutStep_pos hn)

theorem validCircuits_path_ratio_eq_prod :
    ∀ (cs : List (ℕ × ℕ)) (x : ℕ),
      1 ≤ x → ValidCircuits cs x →
      (2 : ℝ) ^ totalStepsCircuits cs / (3 : ℝ) ^ totalOddCircuits cs =
        ((x : ℝ) / (iterShortcut (totalStepsCircuits cs) x : ℝ)) * circuitRatioProd cs x := by
  intro cs
  induction cs with
  | nil =>
    intro x hx _
    have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [totalStepsCircuits, totalOddCircuits, iterShortcut, circuitRatioProd, hx_ne]
  | cons ab rest ih =>
    intro x hx hv
    rcases ab with ⟨a, b⟩
    obtain ⟨_ha, _hb, hodd, heven, hv_rest⟩ := hv
    let x' := iterShortcut (a + b) x
    have hx' : 1 ≤ x' := iterShortcut_pos (a + b) hx
    have hrise : 2 ^ a * (iterShortcut a x + 1) = 3 ^ a * (x + 1) :=
      steiner_rising_chain a x hodd
    have hfall : iterShortcut a x = 2 ^ b * x' := by
      change iterShortcut a x = 2 ^ b * iterShortcut (a + b) x
      rw [iterShortcut_add]
      exact (steiner_falling_chain b (iterShortcut a x) heven).symm
    have h_head := circuit_step_ratio_real x x' (iterShortcut a x) a b hx hx' hrise hfall
    have h_tail := ih x' hx' hv_rest
    let x'' := iterShortcut (totalStepsCircuits rest) x'
    have hx'' : 1 ≤ x'' := iterShortcut_pos (totalStepsCircuits rest) hx'
    have hx'_ne : (x' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx''_ne : (x'' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h_it : iterShortcut (a + b + totalStepsCircuits rest) x = x'' := by
      rw [iterShortcut_add]
    simp only [totalStepsCircuits, totalOddCircuits, circuitRatioProd]
    rw [h_it]
    calc
      (2 : ℝ) ^ (a + b + totalStepsCircuits rest) / (3 : ℝ) ^ (a + totalOddCircuits rest)
          = ((2 : ℝ) ^ (a + b) / (3 : ℝ) ^ a) *
              ((2 : ℝ) ^ totalStepsCircuits rest / (3 : ℝ) ^ totalOddCircuits rest) := by
            rw [pow_add (2 : ℝ) (a + b), pow_add (3 : ℝ) a]
            ring
      _ = (((x : ℝ) / (x' : ℝ)) * (1 + (1 - (2 / 3 : ℝ) ^ a) / (x : ℝ))) *
            (((x' : ℝ) / (x'' : ℝ)) * circuitRatioProd rest x') := by
          rw [h_head, h_tail]
      _ = ((x : ℝ) / (x'' : ℝ)) * ((1 + (1 - (2 / 3 : ℝ) ^ a) / (x : ℝ)) * circuitRatioProd rest x') := by
          field_simp [hx'_ne, hx''_ne]

/-- **Exact Cycle Product Formula (`CollatzLean.ValidCircuits`):** -/
theorem validCircuits_ratio_eq_prod (cs : List (ℕ × ℕ)) (x : ℕ)
    (hx : 1 ≤ x) (hv : ValidCircuits cs x)
    (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    (2 : ℝ) ^ totalStepsCircuits cs / (3 : ℝ) ^ totalOddCircuits cs = circuitRatioProd cs x := by
  have h_path := validCircuits_path_ratio_eq_prod cs x hx hv
  have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcyc, div_self hx_ne, one_mul] at h_path
  exact h_path

private theorem circuitRatioProd_pos :
    ∀ (cs : List (ℕ × ℕ)) (x : ℕ), 1 ≤ x → ValidCircuits cs x → 0 < circuitRatioProd cs x := by
  intro cs
  induction cs with
  | nil => intro _ _ _; simp [circuitRatioProd]
  | cons ef r ih =>
    intro x hx hv
    rcases ef with ⟨e, f⟩
    obtain ⟨he, _hf, _hodd, _heven, hr⟩ := hv
    have hx' := iterShortcut_pos (e + f) hx
    have h1e_pos : 0 < 1 + (1 - (2 / 3 : ℝ) ^ e) / (x : ℝ) := by
      have hlt : (2 / 3 : ℝ) ^ e < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hdiv : 0 < (1 - (2 / 3 : ℝ) ^ e) / (x : ℝ) :=
        div_pos (by linarith) (Nat.cast_pos.mpr hx)
      linarith
    simp only [circuitRatioProd]
    exact mul_pos h1e_pos (ih (iterShortcut (e + f) x) hx' hr)

private theorem log_circuitRatioProd_lt_circuitInvSum :
    ∀ (cs : List (ℕ × ℕ)) (x : ℕ),
      cs ≠ [] → 1 ≤ x → ValidCircuits cs x →
      Real.log (circuitRatioProd cs x) < circuitInvSum cs x := by
  intro cs
  induction cs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons ab rest ih =>
    intro x _ hx hv
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, _hb, _hodd, _heven, hv_rest⟩ := hv
    let u0 : ℝ := (1 - (2 / 3 : ℝ) ^ a) / (x : ℝ)
    have hu0_pos : 0 < u0 := by
      apply div_pos
      · have hlt : (2 / 3 : ℝ) ^ a < 1 :=
          pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
      · exact Nat.cast_pos.mpr hx
    have h1u0_pos : 0 < 1 + u0 := by linarith
    have hlog0 : Real.log (1 + u0) ≤ u0 := by
      linarith [Real.log_le_sub_one_of_pos h1u0_pos]
    have hu0_lt : u0 < (1 : ℝ) / (x : ℝ) := by
      dsimp [u0]
      apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hx)
      have : 0 < (2 / 3 : ℝ) ^ a := by positivity
      linarith
    have h0_lt : Real.log (1 + u0) < (1 : ℝ) / (x : ℝ) := lt_of_le_of_lt hlog0 hu0_lt
    cases rest with
    | nil =>
      simpa [circuitRatioProd, circuitInvSum, u0] using h0_lt
    | cons cd rest2 =>
      let x' := iterShortcut (a + b) x
      have hx' : 1 ≤ x' := iterShortcut_pos (a + b) hx
      have h_tail_lt := ih x' (by simp) hx' hv_rest
      have h_prod_pos : 0 < circuitRatioProd (cd :: rest2) x' :=
        circuitRatioProd_pos (cd :: rest2) x' hx' hv_rest
      change Real.log ((1 + u0) * circuitRatioProd (cd :: rest2) x') <
        (1 : ℝ) / (x : ℝ) + circuitInvSum (cd :: rest2) x'
      rw [Real.log_mul (ne_of_gt h1u0_pos) (ne_of_gt h_prod_pos)]
      exact add_lt_add h0_lt h_tail_lt

/-- **Strict Linear-Form Upper Bound (`CollatzLean.ValidCircuits`):**
    `(totalStepsCircuits cs : ℝ) * Real.log 2 - (totalOddCircuits cs : ℝ) * Real.log 3 < circuitInvSum cs x`. -/
theorem validCircuits_linear_form_lt_inv_sum (cs : List (ℕ × ℕ)) (x : ℕ)
    (hne : cs ≠ []) (hx : 1 ≤ x) (hv : ValidCircuits cs x)
    (hcyc : iterShortcut (totalStepsCircuits cs) x = x) :
    (totalStepsCircuits cs : ℝ) * Real.log 2 - (totalOddCircuits cs : ℝ) * Real.log 3 <
      circuitInvSum cs x := by
  have h_prod := validCircuits_ratio_eq_prod cs x hx hv hcyc
  have h_lhs_log :
      Real.log ((2 : ℝ) ^ totalStepsCircuits cs / (3 : ℝ) ^ totalOddCircuits cs) =
        (totalStepsCircuits cs : ℝ) * Real.log 2 - (totalOddCircuits cs : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [← h_lhs_log, h_prod]
  exact log_circuitRatioProd_lt_circuitInvSum cs x hne hx hv

end CollatzAnalytic
