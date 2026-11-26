import PerfectoidBridge.LaurentSchwarzVandermonde
import CollatzAnalytic.UnconditionalCycles
import Mathlib.LinearAlgebra.Vandermonde

namespace PerfectoidBridge

open scoped BigOperators
open CollatzLean

noncomputable section

/-!
# Stage 6C: Quartic Two-Logarithm Closure for `1 ≤ m ≤ 18` Cycles (`LaurentQuarticClosure`)

Combines Track 1 (`SiegelLemmaInt` → `LaurentDeterminant` → `LaurentAnalyticBound` →
`LaurentSchwarzVandermonde`) with Phase 40 (`CollatzAnalytic.UnconditionalCycles`) and documents
the exact mathematical status of `LaurentQuartic2DZeroEstimate`:

1. **Global Pure-Exponential Vandermonde Non-Vanishing (Unconditional):**
   Uses multiplicative independence of `2` and `3` (`zpow_two_mul_zpow_three_eq_one_iff`) and
   `Matrix.det_vandermonde_ne_zero_iff` to prove that pure-exponential rows `rows i = (0, i.val)`
   have non-zero integer determinant in **both** `laurentConfluentMatrix` and `laurentMatrix` for
   arbitrary injective `cols : Fin L → ℕ × ℕ` without any coprimality or `v < A` assumptions.
2. **Quartic Two-Logarithm `m ≤ 18` Closure (`EffectiveQuarticLaurent23`):**
   Proves `6810 * (5 + 6000000000 * b^4) < 2^(b - 1)` for all `90 ≤ b` (`A ≥ 8.701 × 10^26` from
   `simons_de_weger_18_circuits_octillion_bound`) and discharges `EffectiveQuarticLaurent23 6000000000`
   and `quartic_closes_eighteen_circuit_cycles_unconditional` **with zero unproven hypotheses**
   via `CollatzAnalytic.effectiveLaurent23_unconditional`.
3. **Analytic Schwarz & Perturbation Bounds (`laurent_quartic_schwarz_lt_half`,
   `laurent_quartic_perturbation_le_half`) and Retiring `LaurentQuartic2DZeroEstimate`:**
   Records the explicit counterexample (`A = 3g, S = 5g, g = 10^27`) showing
   `LaurentQuartic2DZeroEstimate` is **false as stated** (without `Nat.Coprime A S` and box
   oversampling), making the theorems assuming `LaurentQuartic2DZeroEstimate` vacuous historical
   remnants now superseded by `effectiveQuarticLaurent23_unconditional`.
-/

/-! ### 1. Global Pure-Exponential Vandermonde Non-Vanishing -/

/-- Multiplicative independence of `(3^u * 2^v)` over `ℤ` for `(u, v) : ℕ × ℕ`. -/
theorem three_pow_mul_two_pow_injective :
    Function.Injective (fun uv : ℕ × ℕ => (3 : ℤ) ^ uv.1 * (2 : ℤ) ^ uv.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have hq : (3 : ℚ) ^ (u₁ : ℤ) * (2 : ℚ) ^ (v₁ : ℤ) =
      (3 : ℚ) ^ (u₂ : ℤ) * (2 : ℚ) ^ (v₂ : ℤ) := by
    have heq' : (3 : ℤ) ^ u₁ * (2 : ℤ) ^ v₁ = (3 : ℤ) ^ u₂ * (2 : ℤ) ^ v₂ := heq
    exact_mod_cast heq'
  have h2nz : (2 : ℚ) ^ (v₂ : ℤ) ≠ 0 := by positivity
  have h3nz : (3 : ℚ) ^ (u₂ : ℤ) ≠ 0 := by positivity
  have hratio : (2 : ℚ) ^ ((v₁ : ℤ) - (v₂ : ℤ)) * (3 : ℚ) ^ ((u₁ : ℤ) - (u₂ : ℤ)) = 1 := by
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
    field_simp [h2nz, h3nz]
    linarith
  obtain ⟨hv, hu⟩ := (zpow_two_mul_zpow_three_eq_one_iff _ _).mp hratio
  exact Prod.ext (by omega) (by omega)

/-- Global unconditional Vandermonde non-vanishing for pure-exponential rows `rows i = (0, i.val)`
    on `laurentConfluentMatrix`, requiring only `Function.Injective cols`. -/
theorem laurentConfluentMatrix_exp_vandermonde_det_ne_zero (A S L : ℕ)
    (cols : Fin L → ℕ × ℕ) (hinj : Function.Injective cols) :
    (laurentConfluentMatrix A S L (fun i => (0, i.val)) cols).det ≠ 0 := by
  let v : Fin L → ℤ := fun j => (3 : ℤ) ^ (cols j).1 * (2 : ℤ) ^ (cols j).2
  have hv_inj : Function.Injective v := three_pow_mul_two_pow_injective.comp hinj
  have hmat :
      laurentConfluentMatrix A S L (fun i => (0, i.val)) cols = (Matrix.vandermonde v).transpose := by
    ext i j
    unfold laurentConfluentMatrix
    dsimp [Matrix.vandermonde, v]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_pow, ← pow_mul]
    rw [Nat.mul_comm (cols j).1 i.val, Nat.mul_comm (cols j).2 i.val]
  rw [hmat, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj

/-- Global unconditional Vandermonde non-vanishing for pure-exponential rows `rows i = (0, i.val)`
    on `laurentMatrix`, requiring only `Function.Injective cols`. -/
theorem laurentMatrix_exp_vandermonde_det_ne_zero (A S L : ℕ)
    (cols : Fin L → ℕ × ℕ) (hinj : Function.Injective cols) :
    (laurentMatrix A S L (fun i => (0, i.val)) cols).det ≠ 0 := by
  let v : Fin L → ℤ := fun j => (3 : ℤ) ^ (cols j).1 * (2 : ℤ) ^ (cols j).2
  have hv_inj : Function.Injective v := three_pow_mul_two_pow_injective.comp hinj
  have hmat :
      laurentMatrix A S L (fun i => (0, i.val)) cols = (Matrix.vandermonde v).transpose := by
    ext i j
    unfold laurentMatrix
    dsimp [Matrix.vandermonde, v]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_pow, ← pow_mul]
    rw [Nat.mul_comm (cols j).1 i.val, Nat.mul_comm (cols j).2 i.val]
  rw [hmat, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj

/-! ### 2. Quartic Two-Logarithm Hypothesis (`EffectiveQuarticLaurent23`) Closing `1 ≤ m ≤ 18` Cycles -/

/-- Quartic effective two-logarithm linear form hypothesis above the `m ≤ 18` octillion floor
    `A₀ = 870,121,826,425,948,596,728,844,073`: `|2^S - 3^A| ≥ 3^A / 2^(C₄ * (bitLen A)^4)`. -/
def EffectiveQuarticLaurent23 (C₄ : ℕ) : Prop :=
  ∀ A S : ℕ, 870121826425948596728844073 ≤ A → 3 ^ A < 2 ^ S →
    3 ^ A ≤ (2 ^ S - 3 ^ A) * 2 ^ (C₄ * (bitLen A) ^ 4)

private theorem quartic_base_90 : 6810 * (5 + 6000000000 * 90 ^ 4) < 2 ^ 89 := by
  norm_num

private theorem quartic_step_ratio (b : ℕ) (hb : 90 ≤ b) :
    6810 * (5 + 6000000000 * (b + 1) ^ 4) < 2 * (6810 * (5 + 6000000000 * b ^ 4)) := by
  have h_b2 : 90 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have h_b3 : 90 * b ^ 2 ≤ b ^ 3 := by
    rw [show b ^ 3 = b * b ^ 2 by ring]
    exact Nat.mul_le_mul_right _ hb
  have h_4b3 : 4 * b ^ 3 + 6 * b ^ 2 + 4 * b + 1 < b ^ 4 := by
    have h4 : 5 * b ^ 3 < 90 * b ^ 3 := by
      have hpos : 0 < b ^ 3 := Nat.pow_pos (by omega)
      nlinarith
    have h90 : 90 * b ^ 3 ≤ b ^ 4 := by
      rw [show b ^ 4 = b * b ^ 3 by ring]
      exact Nat.mul_le_mul_right _ hb
    nlinarith
  have hpow4 : (b + 1) ^ 4 = b ^ 4 + 4 * b ^ 3 + 6 * b ^ 2 + 4 * b + 1 := by ring
  rw [hpow4]
  omega

/-- Pure elementary induction: `6810 * (5 + 6000000000 * b^4) < 2^(b - 1)` for all `90 ≤ b`. -/
theorem quartic_exp_lt_pow2 (b : ℕ) (hb : 90 ≤ b) :
    6810 * (5 + 6000000000 * b ^ 4) < 2 ^ (b - 1) := by
  have aux : ∀ d : ℕ, 6810 * (5 + 6000000000 * (90 + d) ^ 4) < 2 ^ (89 + d) := by
    intro d
    induction d with
    | zero => exact quartic_base_90
    | succ d ih =>
      let m := 90 + d
      have hm : 90 ≤ m := by omega
      have hstep := quartic_step_ratio m hm
      have h1 : 90 + (d + 1) = m + 1 := by omega
      have h2 : 89 + (d + 1) = (89 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (89 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have h := aux (b - 90)
  have h1 : 90 + (b - 90) = b := by omega
  have h2 : 89 + (b - 90) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem collatz_oddSteps_add_lc (a b n : ℕ) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem collatz_evenSteps_add_lc (a b n : ℕ) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem rising_chain_embeds_lc (a x : ℕ) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => simp [iterCollatz, iterShortcut]
  | succ a ih =>
    obtain ⟨hxodd, hrest⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; split <;> omega
    have htwo : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hsx]
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, htwo, ih (shortcutStep x) hrest]
    rfl

private theorem falling_chain_embeds_lc (b y : ℕ) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y := by
  induction b generalizing y with
  | zero => simp [iterCollatz, iterShortcut]
  | succ b ih =>
    obtain ⟨hyeven, hrest⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep y = y / 2 := by unfold shortcutStep; split <;> omega
    have hone : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hsx]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, hone, ih (shortcutStep y) hrest, iterShortcut_add]
    rfl

private theorem circuits_embed_collatz_lc (cs : List (ℕ × ℕ)) (x : ℕ) (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  induction cs generalizing x with
  | nil => simp [totalCollatzPeriodCircuits, totalStepsCircuits, iterCollatz, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hr := rising_chain_embeds_lc a x hodd
    have hf := falling_chain_embeds_lc b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, hstep, ih (iterShortcut (a + b) x) hrest, ← iterShortcut_add]

set_option exponentiation.threshold 8192 in
/-- Any `EffectiveQuarticLaurent23 6000000000` bound unconditionally excludes all nontrivial
    `1 ≤ m ≤ 18`-circuit Collatz cycles via `simons_de_weger_18_circuits_octillion_bound` and
    `x_min_pow2_floor_18`. -/
theorem quartic_laurent_closes_eighteen_circuit_cycles
    (hq : EffectiveQuarticLaurent23 6000000000) :
    ∀ (cs : List (ℕ × ℕ)) (n : ℕ),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm18 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', _, hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm18' : cs'.length ≤ 18 := by omega
    have hm_pos' : 1 ≤ cs'.length := by
      cases cs' with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_18_circuits_octillion_bound cs' x_min hne' hm18' hx_min_pos hv' hcyc'
        hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_collatz_lc cs' x_min hv', hcyc']
    have hp_pos' : 1 ≤ totalCollatzPeriodCircuits cs' := by
      cases cs' with
      | nil => exact absurd rfl hne'
      | cons ab _ =>
        obtain ⟨ha, hb, _⟩ := hv'
        simp only [totalCollatzPeriodCircuits]
        omega
    have hx_min_8m : 8388609 ≤ x_min :=
      nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
        hcol' hx_min_nontriv 0
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by omega) hx_min_pos
        hge' hv' hcyc' hx_min_nontriv
    have hl := hq (totalOddCircuits cs') (totalStepsCircuits cs') hA_ge hratio
    have hmul := Nat.mul_le_mul_right cs'.length hl
    rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')]
      at hmul
    have hcomb := Nat.le_trans hdiff hmul
    have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs' := by omega
    have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
    have hxm_lt : x_min + 1 < 2 ^ (5 + 6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) := by
      have hpow_pos : 1 ≤ 2 ^ (6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) :=
        Nat.pow_pos (by decide)
      have hm_le : cs'.length * 2 ^ (6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) ≤
          18 * 2 ^ (6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) :=
        Nat.mul_le_mul_right _ hm18'
      have h32 : (32 : ℕ) * 2 ^ (6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) =
          2 ^ (5 + 6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) := by
        have h25 : (32 : ℕ) = 2 ^ 5 := rfl
        rw [h25, ← Nat.pow_add]
      have hx18 : x_min + 1 - cs'.length ≤ 18 * 2 ^ (6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) :=
        le_trans hcancel hm_le
      omega
    have h2_le := (x_min_pow2_floor_18 cs' x_min hne' hm_pos' hm18' hv').1
    have hx_lt_pow :
        (x_min + 1) ^ 6810 <
          2 ^ (6810 * (5 + 6000000000 * (bitLen (totalOddCircuits cs')) ^ 4)) := by
      have h6810 := Nat.pow_lt_pow_left hxm_lt (by decide : 6810 ≠ 0)
      rw [← Nat.pow_mul, Nat.mul_comm _ 6810] at h6810
      exact h6810
    have h2lt :
        2 ^ totalOddCircuits cs' <
          2 ^ (6810 * (5 + 6000000000 * (bitLen (totalOddCircuits cs')) ^ 4)) :=
      lt_of_le_of_lt h2_le hx_lt_pow
    have hexp_lt :
        totalOddCircuits cs' < 6810 * (5 + 6000000000 * (bitLen (totalOddCircuits cs')) ^ 4) := by
      by_contra hge
      push Not at hge
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
      omega
    have hb_ge : 90 ≤ bitLen (totalOddCircuits cs') := by
      by_contra hlt90
      push Not at hlt90
      have hlt2 := lt_two_pow_bitLen (totalOddCircuits cs')
      have h289 : 2 ^ bitLen (totalOddCircuits cs') ≤ 2 ^ 89 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hval : (2 : ℕ) ^ 89 < 870121826425948596728844073 := by decide
      omega
    have hqlt := quartic_exp_lt_pow2 (bitLen (totalOddCircuits cs')) hb_ge
    have hpow2_le := two_pow_bitLen_sub_one_le (totalOddCircuits cs') (by omega)
    omega

/-! ### 3. Linear-Algebraic Kernel Equivalence & Power-of-2 Quartic Grid -/

/-- Exact rational-kernel criterion for integer determinant non-vanishing:
    `M.det ≠ 0` iff `(M.map (Int.cast : ℤ → ℚ)).mulVec c = 0 → c = 0`. -/
theorem int_matrix_det_ne_zero_iff_rat_mulVec_trivial {L : ℕ} (M : Matrix (Fin L) (Fin L) ℤ) :
    M.det ≠ 0 ↔ ∀ c : Fin L → ℚ, (M.map (Int.cast : ℤ → ℚ)).mulVec c = 0 → c = 0 := by
  let MQ : Matrix (Fin L) (Fin L) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hdet_eq : MQ.det = (M.det : ℚ) := by
    change ((Int.castRingHom ℚ).mapMatrix M).det = (Int.castRingHom ℚ) M.det
    exact (RingHom.map_det (Int.castRingHom ℚ) M).symm
  constructor
  · intro hne c hc
    have hMQ_ne : MQ.det ≠ 0 := by
      rw [hdet_eq]
      exact_mod_cast hne
    exact Matrix.eq_zero_of_mulVec_eq_zero hMQ_ne hc
  · intro hker
    have hlin_inj : Function.Injective (Matrix.toLin' MQ) := by
      intro u v huv
      simp only [Matrix.toLin'_apply] at huv
      exact sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
    let eqv : (Fin L → ℚ) ≃ₗ[ℚ] (Fin L → ℚ) :=
      LinearEquiv.ofBijective (Matrix.toLin' MQ) ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
    have hMQ_ne : MQ.det ≠ 0 := by
      rw [← LinearMap.det_toLin']
      exact (LinearEquiv.isUnit_det' eqv).ne_zero
    intro hz
    rw [hz, Int.cast_zero] at hdet_eq
    exact hMQ_ne hdet_eq

/-- Column-grid map `(u, v) ∈ [0, U) × [0, U)` on `Fin (U * U)`. -/
def laurentQuarticCols (U L : ℕ) : Fin L → ℕ × ℕ :=
  fun j => (j.val % U, j.val / U)

/-- **HISTORICAL / FALSE AS STATED — RETIRED IN FAVOR OF `effectiveQuarticLaurent23_unconditional`:**
    Confluent 2D zero-estimate predicate on `(laurentRectRows R₀ T₀) × (laurentQuarticCols U L)`.

    **Explicit Counterexample (`LaurentQuartic2DZeroEstimate` is FALSE):**
    Take `g = 10^27`, `A = 3g`, `S = 5g`. Then `870121826425948596728844073 ≤ A`,
    `3^A = 27^g < 32^g = 2^S`, `S ≤ 2 * A`, `b = bitLen A = 92`, `T₀ + 1 = 92`, and `U = 23552`.
    All `4001` columns `(u_k, v_k) = (3k, 5(4000 - k))` (`0 ≤ k ≤ 4000`) lie inside `[0, U) × [0, U)`
    and evaluate to the identical confluent node `u_k * S + v_k * A = 60000g`, causing their
    column vectors `C(60000g, r) * 2^(20000t) * (27/32)^(tk)` to lie inside a `(T₀ + 1) = 92`-dimensional
    subspace over `ℚ`, so they are linearly dependent (`det = 0`, nontrivial kernel `c ≠ 0`).
    Any theorem below that takes `(hz : LaurentQuartic2DZeroEstimate)` as an assumption is therefore
    vacuous; see `effectiveQuarticLaurent23_unconditional` and
    `quartic_closes_eighteen_circuit_cycles_unconditional` for the unconditional Phase-40 discharge. -/
def LaurentQuartic2DZeroEstimate : Prop :=
  ∀ A S : ℕ, 870121826425948596728844073 ≤ A → 3 ^ A < 2 ^ S → S ≤ 2 * A →
    let b := bitLen A
    let T₀ := b - 1
    let R₀ := 65536 * b - 1
    let U := 256 * b
    let L := (R₀ + 1) * (T₀ + 1)
    ∀ c : Fin L → ℚ,
      ((laurentConfluentMatrix A S L (laurentRectRows R₀ T₀) (laurentQuarticCols U L)).map
        (Int.cast : ℤ → ℚ)).mulVec c = 0 → c = 0

/-! ### 4. Unconditional Discharge of Schwarz & Perturbation Bounds via Pure Powers of `2` -/

/-- Whenever `1 ≤ A`, `3^A < 2^S`, and `Λ(A, S) ≤ 1 / 2`, we have `A < S` and `S ≤ 2 * A`. -/
theorem A_lt_S_and_S_le_two_A {A S : ℕ} (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S)
    (hlam : linearForm23 A S ≤ 1 / 2) :
    A < S ∧ S ≤ 2 * A := by
  have hAS : A < S := by
    have h2lt3 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2lt2 : 2 ^ A < 2 ^ S := lt_trans h2lt3 hratio
    by_contra hge
    push Not at hge
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    omega
  have hS2A : S ≤ 2 * A := by
    have hexp_neg : Real.exp (-linearForm23 A S) = (3 : ℝ) ^ A / (2 : ℝ) ^ S := by
      rw [Real.exp_neg, exp_linearForm23_eq_ratio, inv_div]
    have hadd : -linearForm23 A S + 1 ≤ Real.exp (-linearForm23 A S) :=
      Real.add_one_le_exp (-linearForm23 A S)
    have hhalf : (1 / 2 : ℝ) ≤ (3 : ℝ) ^ A / (2 : ℝ) ^ S := by
      rw [← hexp_neg]
      linarith
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hreal : (2 : ℝ) ^ S ≤ 2 * (3 : ℝ) ^ A := by
      have hmul := (le_div_iff₀ h2S_pos).mp hhalf
      linarith
    have hnat : 2 ^ S ≤ 2 * 3 ^ A := by exact_mod_cast hreal
    have h3lt4 : 3 ^ A < 4 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
    have h4pow : 4 ^ A = 2 ^ (2 * A) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    have hlt2 : 2 ^ S < 2 ^ (2 * A + 1) := by
      have h1 : 2 * 3 ^ A < 2 * 4 ^ A := Nat.mul_lt_mul_of_pos_left h3lt4 (by decide)
      have h2 : 2 ^ S < 2 * 4 ^ A := lt_of_le_of_lt hnat h1
      rwa [h4pow, ← Nat.pow_succ'] at h2
    have hlt_exp : S < 2 * A + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    omega
  exact ⟨hAS, hS2A⟩

private theorem bitLen_ge_90_of_octillion {A : ℕ}
    (hA : 870121826425948596728844073 ≤ A) : 90 ≤ bitLen A := by
  by_contra hlt90
  push Not at hlt90
  have hlt2 := lt_two_pow_bitLen A
  have h289 : 2 ^ bitLen A ≤ 2 ^ 89 := Nat.pow_le_pow_right (by decide) (by omega)
  have hval : (2 : ℕ) ^ 89 < 870121826425948596728844073 := by decide
  omega

private theorem b_lt_two_pow_div_eight {b : ℕ} (hb : 90 ≤ b) : b < 2 ^ (b / 8) := by
  have hq : 11 ≤ b / 8 := by omega
  have haux : ∀ q : ℕ, 11 ≤ q → 8 * q + 7 < 2 ^ q := by
    intro q hq0
    induction q with
    | zero => omega
    | succ q ih =>
      rcases eq_or_lt_of_le hq0 with h11 | hgt
      · have hq10 : q = 10 := by omega
        subst hq10
        decide
      · have hq11 : 11 ≤ q := by omega
        have ih' := ih hq11
        rw [Nat.pow_succ']
        omega
  have hdm := Nat.div_add_mod b 8
  have hmod : b % 8 < 8 := Nat.mod_lt b (by decide)
  have hbd := haux (b / 8) hq
  omega

private theorem choose_le_pow_nat (n r : ℕ) : Nat.choose n r ≤ n ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · have hdesc : Nat.descFactorial n r ≤ n ^ r := Nat.descFactorial_le_pow n r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hfac_pos : 1 ≤ r.factorial := Nat.succ_le_of_lt (Nat.factorial_pos r)
    have hmul : Nat.choose n r ≤ r.factorial * Nat.choose n r := Nat.le_mul_of_pos_left _ hfac_pos
    exact le_trans hmul hdesc

private theorem laurent_quartic_schwarz_exponent_gap {b bh L R₀ : ℕ}
    (hb : 90 ≤ b) (hbh : bh = b / 8)
    (hL : L = 65536 * b ^ 2) (hR₀ : R₀ = 65536 * b - 1) :
    L * (16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2) + 2 ≤ 2 * L * (L - 1) := by
  have hL_pos : 1 ≤ L := by rw [hL]; nlinarith
  have hbh_le : 8 * bh ≤ b := by rw [hbh]; omega
  have hR₀_le : R₀ ≤ 65536 * b := by omega
  have hper_L : 16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2 + 3 ≤ 2 * L := by
    have hmul : R₀ * (b + bh + 15) ≤ (65536 * b) * (b + bh + 15) :=
      Nat.mul_le_mul_right _ hR₀_le
    rw [hL]
    nlinarith
  have h2L : 2 ≤ L := by rw [hL]; nlinarith
  have hper_sub : 16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2 ≤ 2 * (L - 1) - 1 := by omega
  have hmulL : L * (16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2) ≤ L * (2 * (L - 1) - 1) :=
    Nat.mul_le_mul_left L hper_sub
  have hsub : L * (2 * (L - 1) - 1) + 2 ≤ L * (2 * (L - 1)) := by
    have h1 : 1 ≤ 2 * (L - 1) := by omega
    calc
      L * (2 * (L - 1) - 1) + 2 ≤ L * (2 * (L - 1) - 1) + L := by omega
      _ = L * ((2 * (L - 1) - 1) + 1) := by ring
      _ = L * (2 * (L - 1)) := by rw [Nat.sub_add_cancel h1]
  have hassoc : L * (2 * (L - 1)) = 2 * L * (L - 1) := by ring
  omega

private theorem hexp_three_le_lc (T₀ b : ℕ) (h : T₀ ≤ b) :
    2 * (16 * T₀ * (512 * b)) ≤ 16384 * b ^ 2 := by
  nlinarith

/-- **Unconditional Analytic Schwarz `< 1/2` Discharge:**
    On the power-of-2 grid `T₀ = b - 1`, `R₀ = 65536 * b - 1`, `U = 256 * b`, `L = (R₀ + 1) * (T₀ + 1)`,
    applying Stage 6B's `laurentConfluentIdealMatrix_det_explicit_schwarz_bound` at radius `R = 16`
    yields `|(laurentConfluentIdealMatrix A S L rows cols).det| < 1 / 2` unconditionally. -/
theorem laurent_quartic_schwarz_lt_half {A S : ℕ}
    (hA : 870121826425948596728844073 ≤ A) (hratio : 3 ^ A < 2 ^ S) (hS2A : S ≤ 2 * A) :
    let b := bitLen A
    let T₀ := b - 1
    let R₀ := 65536 * b - 1
    let U := 256 * b
    let L := (R₀ + 1) * (T₀ + 1)
    |(laurentConfluentIdealMatrix A S L (laurentRectRows R₀ T₀) (laurentQuarticCols U L)).det| <
      1 / 2 := by
  intro b T₀ R₀ U L
  have hb90 : 90 ≤ b := bitLen_ge_90_of_octillion hA
  have hb_pos : 1 ≤ b := by omega
  have hL_eq : L = 65536 * b ^ 2 := by
    have hR : R₀ + 1 = 65536 * b := by dsimp [R₀]; omega
    have hT : T₀ + 1 = b := by dsimp [T₀]; omega
    dsimp [L]
    rw [hR, hT]
    ring
  have hL_UU : L = U * U := by
    rw [hL_eq]
    dsimp [U]
    ring
  have hS_pos : 1 ≤ S := pos_S_of_lt_pow (by omega) hratio
  have hAS : A < S := by
    have h2lt3 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2lt2 : 2 ^ A < 2 ^ S := lt_trans h2lt3 hratio
    by_contra hge
    push Not at hge
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    omega
  have hr_bd : ∀ i : Fin L, (laurentRectRows R₀ T₀ i).1 ≤ R₀ := by
    intro i
    unfold laurentRectRows
    have hR0_pos : 0 < R₀ + 1 := Nat.succ_pos R₀
    have hm := Nat.mod_lt i.val hR0_pos
    omega
  have ht_bd : ∀ i : Fin L, (laurentRectRows R₀ T₀ i).2 ≤ T₀ := by
    intro i
    unfold laurentRectRows
    have hdiv : i.val / (R₀ + 1) < T₀ + 1 := Nat.div_lt_of_lt_mul i.isLt
    omega
  let Y_max : ℕ := 512 * b * S
  have hy_bd : ∀ j : Fin L, laurentExpNode A S (laurentQuarticCols U L j) ≤ Y_max := by
    intro j
    unfold laurentExpNode laurentQuarticCols
    dsimp only
    have hU_pos : 0 < U := by dsimp [U]; omega
    have hu : j.val % U < U := Nat.mod_lt j.val hU_pos
    have hv : j.val / U < U := Nat.div_lt_of_lt_mul (by rw [← hL_UU]; exact j.isLt)
    have h1 : (j.val % U) * S ≤ U * S := Nat.mul_le_mul_right S hu.le
    have h2 : (j.val / U) * A ≤ U * S := Nat.mul_le_mul hv.le hAS.le
    have hsum_eq : U * S + U * S = Y_max := by dsimp [Y_max, U]; ring
    linarith
  have hsch := laurentConfluentIdealMatrix_det_explicit_schwarz_bound
    (laurentRectRows R₀ T₀) (laurentQuarticCols U L) hr_bd ht_bd hy_bd
    (R := 16) (by norm_num)
  let bh : ℕ := b / 8
  have hb_lt_2bh : b < 2 ^ bh := b_lt_two_pow_div_eight hb90
  have hA_lt_2b : A < 2 ^ b := lt_two_pow_bitLen A
  have hS_lt_2bp1 : S < 2 ^ (b + 1) := by
    rw [Nat.pow_succ']
    omega
  have h16Y_le : 16 * Y_max ≤ 2 ^ (b + bh + 14) := by
    have h512 : 512 * b * S ≤ 2 ^ 9 * 2 ^ bh * 2 ^ (b + 1) := by
      have h1 : 512 * b ≤ 2 ^ 9 * 2 ^ bh := by
        have h9 : (512 : ℕ) = 2 ^ 9 := rfl
        rw [h9]
        exact Nat.mul_le_mul_left _ hb_lt_2bh.le
      exact Nat.mul_le_mul h1 hS_lt_2bp1.le
    have hpow : 2 ^ 9 * 2 ^ bh * 2 ^ (b + 1) = 2 ^ (b + bh + 10) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    have hmul16 : 16 * (512 * b * S) ≤ 2 ^ 4 * 2 ^ (b + bh + 10) :=
      Nat.mul_le_mul_left 16 (le_trans h512 hpow.le)
    rw [← Nat.pow_add] at hmul16
    simpa [Y_max, show 4 + (b + bh + 10) = b + bh + 14 by omega] using hmul16
  have hR01_le : 1 + R₀ ≤ 2 ^ (b + bh + 14) := by
    have hR0_eq : 1 + R₀ = 65536 * b := by dsimp [R₀]; omega
    have h16 : 65536 * b ≤ 2 ^ 16 * 2 ^ bh := by
      rw [show (65536 : ℕ) = 2 ^ 16 by rfl]
      exact Nat.mul_le_mul_left _ hb_lt_2bh.le
    have hexp : 2 ^ 16 * 2 ^ bh ≤ 2 ^ (b + bh + 14) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpoly_base : (1 + (16 : ℝ) * (Y_max : ℝ) + (R₀ : ℝ)) ≤ (2 : ℝ) ^ (b + bh + 15) := by
    have hnat : 1 + 16 * Y_max + R₀ ≤ 2 ^ (b + bh + 15) := by
      rw [show b + bh + 15 = (b + bh + 14) + 1 by omega, Nat.pow_succ']
      omega
    exact_mod_cast hnat
  have hpoly_pow :
      (1 + (16 : ℝ) * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ ≤ (2 : ℝ) ^ (R₀ * (b + bh + 15)) := by
    calc
      (1 + (16 : ℝ) * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀
          ≤ ((2 : ℝ) ^ (b + bh + 15)) ^ R₀ := pow_le_pow_left₀ (by positivity) hpoly_base R₀
      _ = (2 : ℝ) ^ (R₀ * (b + bh + 15)) := by rw [← pow_mul, Nat.mul_comm]
  have hexp_bound :
      Real.exp ((16 : ℝ) * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ)) ≤
        (2 : ℝ) ^ (16384 * b ^ 2) := by
    have hS0 : (S : ℝ) ≠ 0 := by positivity
    have heq :
        (16 : ℝ) * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ) =
          ((16 * T₀ * (512 * b) : ℕ) : ℝ) * Real.log 3 := by
      dsimp [Y_max]
      push_cast
      field_simp [hS0]
    rw [heq, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h34 : (3 : ℝ) ^ (16 * T₀ * (512 * b)) ≤ (4 : ℝ) ^ (16 * T₀ * (512 * b)) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h4pow : (4 : ℝ) ^ (16 * T₀ * (512 * b)) = (2 : ℝ) ^ (2 * (16 * T₀ * (512 * b))) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hT0_le : T₀ ≤ b := by dsimp [T₀]; omega
    have hexp_le := hexp_three_le_lc T₀ b hT0_le
    exact le_trans (le_trans h34 h4pow.le) (pow_le_pow_right₀ (by norm_num) hexp_le)
  have hL_fac_le : (Nat.factorial L : ℝ) ≤ (2 : ℝ) ^ (L * (16 + 2 * bh)) := by
    have hfac_nat : Nat.factorial L ≤ L ^ L := Nat.factorial_le_pow L
    have hL_le_2 : L ≤ 2 ^ (16 + 2 * bh) := by
      rw [hL_eq, show (65536 : ℕ) = 2 ^ 16 by rfl, Nat.pow_add, Nat.mul_comm 2 bh, Nat.pow_mul]
      have hsq : b ^ 2 ≤ (2 ^ bh) ^ 2 := Nat.pow_le_pow_left hb_lt_2bh.le 2
      exact Nat.mul_le_mul_left _ hsq
    have hnat : Nat.factorial L ≤ (2 ^ (16 + 2 * bh)) ^ L :=
      le_trans hfac_nat (Nat.pow_le_pow_left hL_le_2 L)
    rw [← Nat.pow_mul, Nat.mul_comm] at hnat
    exact_mod_cast hnat
  have hMR_le :
      (1 + (16 : ℝ) * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ *
        Real.exp ((16 : ℝ) * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ)) ≤
          (2 : ℝ) ^ (R₀ * (b + bh + 15) + 16384 * b ^ 2) := by
    rw [pow_add]
    exact mul_le_mul hpoly_pow hexp_bound (by positivity) (by positivity)
  have hMRL_le :
      ((1 + (16 : ℝ) * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ *
        Real.exp ((16 : ℝ) * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ))) ^ L ≤
          (2 : ℝ) ^ (L * (R₀ * (b + bh + 15) + 16384 * b ^ 2)) := by
    calc
      _ ≤ ((2 : ℝ) ^ (R₀ * (b + bh + 15) + 16384 * b ^ 2)) ^ L :=
            pow_le_pow_left₀ (by positivity) hMR_le L
      _ = (2 : ℝ) ^ (L * (R₀ * (b + bh + 15) + 16384 * b ^ 2)) := by
            rw [← pow_mul, Nat.mul_comm]
  have hnum_le :
      (Nat.factorial L : ℝ) *
        ((1 + (16 : ℝ) * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ *
          Real.exp ((16 : ℝ) * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ))) ^ L ≤
            (2 : ℝ) ^ (L * (16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2)) := by
    have hsplit :
        L * (16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2) =
          L * (16 + 2 * bh) + L * (R₀ * (b + bh + 15) + 16384 * b ^ 2) := by ring
    rw [hsplit, pow_add]
    exact mul_le_mul hL_fac_le hMRL_le (by positivity) (by positivity)
  have hden_eq : (16 : ℝ) ^ (L * (L - 1) / 2) = (2 : ℝ) ^ (2 * L * (L - 1)) := by
    have hLeven : L = 2 * (32768 * b ^ 2) := by rw [hL_eq]; ring
    have hhalf : L * (L - 1) / 2 = (32768 * b ^ 2) * (L - 1) := by
      conv_lhs => rw [hLeven, Nat.mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [← hLeven]
    have hexp : 4 * (L * (L - 1) / 2) = 2 * L * (L - 1) := by
      rw [hhalf, hL_eq]
      ring
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, hexp]
  have hgap := laurent_quartic_schwarz_exponent_gap hb90 rfl hL_eq rfl
  have hratio_le :
      (2 : ℝ) ^ (L * (16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2)) /
        (2 : ℝ) ^ (2 * L * (L - 1)) ≤ 1 / 4 := by
    have hpow2 :
        (2 : ℝ) ^ (L * (16 + 2 * bh + R₀ * (b + bh + 15) + 16384 * b ^ 2) + 2) ≤
          (2 : ℝ) ^ (2 * L * (L - 1)) :=
      pow_le_pow_right₀ (by norm_num) hgap
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hdiv :
      (Nat.factorial L : ℝ) *
        ((1 + (16 : ℝ) * (Y_max : ℝ) + (R₀ : ℝ)) ^ R₀ *
          Real.exp ((16 : ℝ) * (T₀ : ℝ) * (Y_max : ℝ) * Real.log 3 / (S : ℝ))) ^ L /
        (16 : ℝ) ^ (L * (L - 1) / 2) ≤ 1 / 4 := by
    rw [hden_eq]
    exact le_trans (div_le_div_of_nonneg_right hnum_le (by positivity)) hratio_le
  linarith

/-- **Unconditional Perturbation `≤ 1/2` Discharge:**
    Under `(2 : ℝ)^(6000000000 * (bitLen A)^4) * Λ(A, S) < 1`, the Stage 6A determinant
    perturbation remainder on the quartic schedule is `≤ 1 / 2`. -/
theorem laurent_quartic_perturbation_le_half {A S : ℕ}
    (hA : 870121826425948596728844073 ≤ A) (hratio : 3 ^ A < 2 ^ S) (hS2A : S ≤ 2 * A)
    (hlt : (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4) * linearForm23 A S < 1) :
    let b := bitLen A
    let T₀ := b - 1
    let R₀ := 65536 * b - 1
    let U := 256 * b
    let L := (R₀ + 1) * (T₀ + 1)
    let bh := b / 8
    let B : ℝ := (2 : ℝ) ^ (R₀ * (b + bh + 10) + 768 * b ^ 2)
    (∀ i j : Fin L,
      ((laurentConfluentMatrix A S L (laurentRectRows R₀ T₀) (laurentQuarticCols U L) i j : ℤ) : ℝ) ≤ B) ∧
    (Nat.factorial L : ℝ) * (L : ℝ) *
      (((T₀ * U : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * B ^ L ≤ 1 / 2 := by
  intro b T₀ R₀ U L bh B
  have hb90 : 90 ≤ b := bitLen_ge_90_of_octillion hA
  have hS_pos : 1 ≤ S := pos_S_of_lt_pow (by omega) hratio
  have hAS : A < S := by
    have h2lt3 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2lt2 : 2 ^ A < 2 ^ S := lt_trans h2lt3 hratio
    by_contra hge
    push Not at hge
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    omega
  have hL_eq : L = 65536 * b ^ 2 := by
    have hR : R₀ + 1 = 65536 * b := by dsimp [R₀]; omega
    have hT : T₀ + 1 = b := by dsimp [T₀]; omega
    dsimp [L]
    rw [hR, hT]
    ring
  have hL_UU : L = U * U := by
    rw [hL_eq]
    dsimp [U]
    ring
  have hb_lt_2bh : b < 2 ^ bh := b_lt_two_pow_div_eight hb90
  have hA_lt_2b : A < 2 ^ b := lt_two_pow_bitLen A
  have hS_lt_2bp1 : S < 2 ^ (b + 1) := by
    rw [Nat.pow_succ']
    omega
  have h512Y_le : 512 * b * S ≤ 2 ^ (b + bh + 10) := by
    have h1 : 512 * b ≤ 2 ^ 9 * 2 ^ bh := by
      rw [show (512 : ℕ) = 2 ^ 9 by rfl]
      exact Nat.mul_le_mul_left _ hb_lt_2bh.le
    have h2 := Nat.mul_le_mul h1 hS_lt_2bp1.le
    rw [← Nat.pow_add, ← Nat.pow_add] at h2
    simpa [show 9 + bh + (b + 1) = b + bh + 10 by omega] using h2
  have hB :
      ∀ i j : Fin L,
        ((laurentConfluentMatrix A S L (laurentRectRows R₀ T₀) (laurentQuarticCols U L) i j : ℤ) : ℝ) ≤
          B := by
    intro i j
    unfold laurentConfluentMatrix laurentRectRows laurentQuarticCols
    dsimp only [Matrix.of_apply]
    set r := i.val % (R₀ + 1)
    set t := i.val / (R₀ + 1)
    set u := j.val % U
    set v := j.val / U
    have hU_pos : 0 < U := by dsimp [U]; omega
    have hr_le : r ≤ R₀ := Nat.le_of_lt_succ (Nat.mod_lt i.val (Nat.succ_pos R₀))
    have ht_le : t ≤ T₀ := by
      have hdiv : i.val / (R₀ + 1) < T₀ + 1 := Nat.div_lt_of_lt_mul i.isLt
      omega
    have hu_lt : u < U := Nat.mod_lt j.val hU_pos
    have hv_lt : v < U := Nat.div_lt_of_lt_mul (by rw [← hL_UU]; exact j.isLt)
    have hY_le : u * S + v * A ≤ 512 * b * S := by
      have h1 : u * S ≤ U * S := Nat.mul_le_mul_right S hu_lt.le
      have h2 : v * A ≤ U * S := Nat.mul_le_mul hv_lt.le hAS.le
      have hsum_eq : U * S + U * S = 512 * b * S := by dsimp [U]; ring
      linarith
    have hch_le : Nat.choose (u * S + v * A) r ≤ (2 ^ (b + bh + 10)) ^ R₀ := by
      have hc := choose_le_pow_nat (u * S + v * A) r
      have h1 : (u * S + v * A) ^ r ≤ (2 ^ (b + bh + 10)) ^ r :=
        Nat.pow_le_pow_left (le_trans hY_le h512Y_le) r
      have h2 : (2 ^ (b + bh + 10)) ^ r ≤ (2 ^ (b + bh + 10)) ^ R₀ :=
        Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hr_le
      exact le_trans hc (le_trans h1 h2)
    have hpow32_le : 3 ^ (t * u) * 2 ^ (t * v) ≤ 2 ^ (768 * b ^ 2) := by
      have htu : t * u ≤ 256 * b ^ 2 := by
        have hT0_le : T₀ ≤ b := by dsimp [T₀]; omega
        have h1 : t * u ≤ b * (256 * b) := Nat.mul_le_mul (le_trans ht_le hT0_le) hu_lt.le
        nlinarith
      have htv : t * v ≤ 256 * b ^ 2 := by
        have hT0_le : T₀ ≤ b := by dsimp [T₀]; omega
        have h1 : t * v ≤ b * (256 * b) := Nat.mul_le_mul (le_trans ht_le hT0_le) hv_lt.le
        nlinarith
      have h34 : 3 ^ (t * u) ≤ 4 ^ (256 * b ^ 2) :=
        le_trans (Nat.pow_le_pow_left (by decide) (t * u)) (Nat.pow_le_pow_right (by decide) htu)
      have h2le : 2 ^ (t * v) ≤ 2 ^ (256 * b ^ 2) := Nat.pow_le_pow_right (by decide) htv
      have hmul := Nat.mul_le_mul h34 h2le
      have h4eq : 4 ^ (256 * b ^ 2) = 2 ^ (512 * b ^ 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
        congr 1
        ring
      rw [h4eq, ← Nat.pow_add] at hmul
      simpa [show 512 * b ^ 2 + 256 * b ^ 2 = 768 * b ^ 2 by ring] using hmul
    have hnat_entry :
        Nat.choose (u * S + v * A) r * 3 ^ (t * u) * 2 ^ (t * v) ≤
          2 ^ (R₀ * (b + bh + 10) + 768 * b ^ 2) := by
      rw [Nat.mul_assoc, Nat.pow_add]
      rw [← Nat.pow_mul, Nat.mul_comm (b + bh + 10) R₀] at hch_le
      exact Nat.mul_le_mul hch_le hpow32_le
    have hZ :
        ((laurentConfluentMatrix A S L (laurentRectRows R₀ T₀) (laurentQuarticCols U L) i j : ℤ) : ℝ) ≤
          B := by
      have hZ0 :
          ((Nat.choose (u * S + v * A) r : ℤ) * (3 : ℤ) ^ (t * u) * (2 : ℤ) ^ (t * v) : ℝ) ≤
            (2 : ℝ) ^ (R₀ * (b + bh + 10) + 768 * b ^ 2) := by
        exact_mod_cast hnat_entry
      unfold laurentConfluentMatrix laurentRectRows laurentQuarticCols
      simpa [B] using hZ0
    exact hZ
  refine ⟨hB, ?_⟩
  have hlam_pos : 0 < linearForm23 A S := linearForm23_pos hratio
  have hL2 : L ≤ 2 ^ (16 + 2 * bh) := by
    rw [hL_eq, show (65536 : ℕ) = 2 ^ 16 by rfl, Nat.pow_add, Nat.mul_comm 2 bh, Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb_lt_2bh.le 2)
  have hcoeff_nat :
      Nat.factorial L * L * (T₀ * U) ≤
        2 ^ (L * (16 + 2 * bh) + (16 + 2 * bh) + bh + (8 + bh)) := by
    have hfac : Nat.factorial L ≤ 2 ^ (L * (16 + 2 * bh)) := by
      have h1 := Nat.factorial_le_pow L
      have h2 := le_trans h1 (Nat.pow_le_pow_left hL2 L)
      rw [← Nat.pow_mul, Nat.mul_comm] at h2
      exact h2
    have hT0 : T₀ ≤ 2 ^ bh := le_trans (by dsimp [T₀]; omega) hb_lt_2bh.le
    have hU : U ≤ 2 ^ (8 + bh) := by
      dsimp [U]
      rw [show (256 : ℕ) = 2 ^ 8 by rfl, Nat.pow_add]
      exact Nat.mul_le_mul_left _ hb_lt_2bh.le
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul hfac hL2) (Nat.mul_le_mul hT0 hU)
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hm1
    simpa [Nat.add_assoc] using hm1
  have hexp_pert :
      (L * (16 + 2 * bh) + (16 + 2 * bh) + bh + (8 + bh)) +
        L * (R₀ * (b + bh + 10) + 768 * b ^ 2) + 1 ≤
          6000000000 * b ^ 4 := by
    have hbh_le : 8 * bh ≤ b := by dsimp [bh]; omega
    have hR₀_le : R₀ ≤ 65536 * b := by dsimp [R₀]; omega
    have h1 : R₀ * (b + bh + 10) ≤ (65536 * b) * (b + bh + 10) :=
      Nat.mul_le_mul_right _ hR₀_le
    have h2 : L * (R₀ * (b + bh + 10) + 768 * b ^ 2) ≤
        L * (65536 * b * (b + bh + 10) + 768 * b ^ 2) :=
      Nat.mul_le_mul_left L (by omega)
    have h_small :
        65536 * b ^ 2 * (16 + 2 * bh) + (16 + 2 * bh) + bh + (8 + bh) +
          65536 * b ^ 2 * (65536 * b * (b + bh + 10) + 768 * b ^ 2) + 1 ≤
            6000000000 * b ^ 4 := by
      have hbh_b : bh ≤ b := by omega
      have hb3 : 90 * b ^ 2 ≤ b ^ 3 := by
        rw [show b ^ 3 = b * b ^ 2 by ring]
        exact Nat.mul_le_mul_right _ hb90
      have hb4 : 90 * b ^ 3 ≤ b ^ 4 := by
        rw [show b ^ 4 = b * b ^ 3 by ring]
        exact Nat.mul_le_mul_right _ hb90
      nlinarith
    rw [hL_eq] at h2 ⊢
    omega
  have hBL : B ^ L = (2 : ℝ) ^ (L * (R₀ * (b + bh + 10) + 768 * b ^ 2)) := by
    dsimp [B]
    rw [← pow_mul, Nat.mul_comm]
  have hprod_le :
      (Nat.factorial L : ℝ) * (L : ℝ) * ((T₀ * U : ℕ) : ℝ) * B ^ L ≤
        (2 : ℝ) ^ (6000000000 * b ^ 4 - 1) := by
    have hnat1 : (Nat.factorial L : ℝ) * (L : ℝ) * ((T₀ * U : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (L * (16 + 2 * bh) + (16 + 2 * bh) + bh + (8 + bh)) := by
      exact_mod_cast hcoeff_nat
    have hmul := mul_le_mul hnat1 hBL.le (by positivity) (by positivity)
    rw [← pow_add] at hmul
    have hexp1 :
        (L * (16 + 2 * bh) + (16 + 2 * bh) + bh + (8 + bh)) +
          L * (R₀ * (b + bh + 10) + 768 * b ^ 2) ≤ 6000000000 * b ^ 4 - 1 := by
      omega
    exact le_trans hmul (pow_le_pow_right₀ (by norm_num) hexp1)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
  have hdivS :
      (Nat.factorial L : ℝ) * (L : ℝ) * (((T₀ * U : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * B ^ L ≤
        (Nat.factorial L : ℝ) * (L : ℝ) * ((T₀ * U : ℕ) : ℝ) * B ^ L * linearForm23 A S := by
    have hnn : 0 ≤ (Nat.factorial L : ℝ) * (L : ℝ) * ((T₀ * U : ℕ) : ℝ) * B ^ L := by positivity
    have hdiv1 : linearForm23 A S / (S : ℝ) ≤ linearForm23 A S :=
      div_le_self hlam_pos.le hS1
    calc
      (Nat.factorial L : ℝ) * (L : ℝ) * (((T₀ * U : ℕ) : ℝ) * linearForm23 A S / (S : ℝ)) * B ^ L
          = ((Nat.factorial L : ℝ) * (L : ℝ) * ((T₀ * U : ℕ) : ℝ) * B ^ L) *
              (linearForm23 A S / (S : ℝ)) := by ring
      _ ≤ ((Nat.factorial L : ℝ) * (L : ℝ) * ((T₀ * U : ℕ) : ℝ) * B ^ L) *
            linearForm23 A S := mul_le_mul_of_nonneg_left hdiv1 hnn
  have hfinal :
      (Nat.factorial L : ℝ) * (L : ℝ) * ((T₀ * U : ℕ) : ℝ) * B ^ L * linearForm23 A S ≤ 1 / 2 := by
    have hb_pos : 0 < b := by omega
    have h4pos : 0 < b ^ 4 := Nat.pow_pos hb_pos
    have hpos : 1 ≤ 6000000000 * b ^ 4 := Nat.mul_pos (by decide) h4pos
    have hsub1 : (2 : ℝ) ^ (6000000000 * b ^ 4) = 2 * (2 : ℝ) ^ (6000000000 * b ^ 4 - 1) := by
      have hsp : 6000000000 * b ^ 4 = (6000000000 * b ^ 4 - 1) + 1 := by omega
      conv_lhs => rw [hsp, pow_succ']
    have h1 := mul_le_mul_of_nonneg_right hprod_le hlam_pos.le
    rw [hsub1] at hlt
    linarith
  exact le_trans hdivS hfinal

/-- **Stage 6C Main Analytic-to-Algebraic Reduction:**
    Unconditionally discharges all Schwarz circle-norm, perturbation, and continued-fraction bounds,
    proving `LaurentQuartic2DZeroEstimate → EffectiveQuarticLaurent23 6000000000`. -/
theorem laurent_quartic_zero_estimate_implies_effectiveQuarticLaurent23
    (hz : LaurentQuartic2DZeroEstimate) :
    EffectiveQuarticLaurent23 6000000000 := by
  intro A S hA hratio
  by_contra hlt_nat
  push Not at hlt_nat
  have hreal_lt :
      (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4) * linearForm23 A S < 1 := by
    have hrel := linearForm23_le_rel_gap hratio
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hrel hpow_nn
    have hnat_real :
        (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4) * (((2 ^ S - 3 ^ A : ℕ) : ℝ) / (3 : ℝ) ^ A) < 1 := by
      have hlt_r :
          ((2 ^ S - 3 ^ A : ℕ) : ℝ) * (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4) < (3 : ℝ) ^ A := by
        exact_mod_cast hlt_nat
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
      calc
        (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4) * (((2 ^ S - 3 ^ A : ℕ) : ℝ) / (3 : ℝ) ^ A)
            = (((2 ^ S - 3 ^ A : ℕ) : ℝ) * (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4)) / (3 : ℝ) ^ A := by
                ring
        _ < (3 : ℝ) ^ A / (3 : ℝ) ^ A := div_lt_div_of_pos_right hlt_r h3_pos
        _ = 1 := div_self h3_pos.ne'
    exact lt_of_le_of_lt hmul hnat_real
  have hlam_le_half : linearForm23 A S ≤ 1 / 2 := by
    have hb90 : 90 ≤ bitLen A := bitLen_ge_90_of_octillion hA
    have h4pos : 0 < (bitLen A) ^ 4 := Nat.pow_pos (by omega : 0 < bitLen A)
    have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (6000000000 * (bitLen A) ^ 4) := by
      have hexp1 : 1 ≤ 6000000000 * (bitLen A) ^ 4 := Nat.mul_pos (by decide) h4pos
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp1)
    have hlam_pos : 0 < linearForm23 A S := linearForm23_pos hratio
    nlinarith
  have hS2A := (A_lt_S_and_S_le_two_A (by omega) hratio hlam_le_half).2
  let b := bitLen A
  let T₀ := b - 1
  let R₀ := 65536 * b - 1
  let U := 256 * b
  let L := (R₀ + 1) * (T₀ + 1)
  let rows := laurentRectRows R₀ T₀
  let cols := laurentQuarticCols U L
  have hker := hz A S hA hratio hS2A
  have hdet_ne : (laurentConfluentMatrix A S L rows cols).det ≠ 0 :=
    (int_matrix_det_ne_zero_iff_rat_mulVec_trivial _).mpr hker
  have hdet_ge : (1 : ℝ) ≤ |((laurentConfluentMatrix A S L rows cols).map (Int.cast : ℤ → ℝ)).det| :=
    (int_det_abs_ge_one_of_ne_zero _ hdet_ne).2
  have hsch := laurent_quartic_schwarz_lt_half hA hratio hS2A
  obtain ⟨hB, hpert⟩ := laurent_quartic_perturbation_le_half hA hratio hS2A hreal_lt
  have ht_bd : ∀ i : Fin L, (rows i).2 ≤ T₀ := by
    intro i
    unfold rows laurentRectRows
    have hdiv : i.val / (R₀ + 1) < T₀ + 1 := Nat.div_lt_of_lt_mul i.isLt
    omega
  have hv_bd : ∀ j : Fin L, (cols j).2 ≤ U := by
    intro j
    unfold cols laurentQuarticCols
    have hL_UU : L = U * U := by
      have hb_pos : 1 ≤ b := by have := bitLen_ge_90_of_octillion hA; omega
      have hR : R₀ + 1 = 65536 * b := by dsimp [R₀]; omega
      have hT : T₀ + 1 = b := by dsimp [T₀]; omega
      dsimp [L, U]; rw [hR, hT]; ring
    have hdiv : j.val / U < U := Nat.div_lt_of_lt_mul (by rw [← hL_UU]; exact j.isLt)
    exact hdiv.le
  have htri := laurentConfluentMatrix_det_triangle_split (by omega) hratio rows cols _ (by positivity)
    ht_bd hv_bd hB
  linarith

/-- **Vacuous Historical Conditional Reduction (see `LaurentQuartic2DZeroEstimate` counterexample):**
    because `LaurentQuartic2DZeroEstimate` is false as stated, use
    `quartic_closes_eighteen_circuit_cycles_unconditional` instead. -/
theorem laurent_quartic_zero_estimate_closes_eighteen_circuits
    (hz : LaurentQuartic2DZeroEstimate) :
    ∀ (cs : List (ℕ × ℕ)) (n : ℕ),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  quartic_laurent_closes_eighteen_circuit_cycles
    (laurent_quartic_zero_estimate_implies_effectiveQuarticLaurent23 hz)

/-! ### 5. Unconditional Discharge from Phase 40 (`CollatzAnalytic.UnconditionalCycles`) -/

/-- **Unconditional Quartic Two-Logarithm Bound (`EffectiveQuarticLaurent23 6000000000`):**
    discharged with zero hypotheses from Phase 40 (`CollatzAnalytic.effectiveLaurent23_unconditional`),
    and directly from `CollatzAnalytic.scaledRhinForm23_main` (`11801^28 * S^85`), superseding the
    retired `LaurentQuartic2DZeroEstimate` route. -/
theorem effectiveQuarticLaurent23_unconditional : EffectiveQuarticLaurent23 6000000000 := by
  intro A S hA hratio
  have h11801 : 11801 ≤ A := by omega
  have hlaurent := CollatzAnalytic.effectiveLaurent23_unconditional A S h11801 hratio
  have hb90 : 90 ≤ bitLen A := bitLen_ge_90_of_octillion hA
  have hexp_le : 30 * (bitLen A) ^ 2 ≤ 6000000000 * (bitLen A) ^ 4 := by
    have hbpos : 1 ≤ (bitLen A) ^ 2 := Nat.pow_pos (by omega)
    nlinarith
  have hpow_le : (2 : ℕ) ^ (30 * (bitLen A) ^ 2) ≤ 2 ^ (6000000000 * (bitLen A) ^ 4) :=
    Nat.pow_le_pow_right (by decide) hexp_le
  exact Nat.le_trans hlaurent (Nat.mul_le_mul_left _ hpow_le)

/-- **Unconditional Quartic `m ≤ 18` Cycle Exclusion:**
    applies `quartic_laurent_closes_eighteen_circuit_cycles` with zero unproven hypotheses. -/
theorem quartic_closes_eighteen_circuit_cycles_unconditional
    (cs : List (ℕ × ℕ)) (n : ℕ)
    (hne : cs ≠ []) (hlen : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  quartic_laurent_closes_eighteen_circuit_cycles effectiveQuarticLaurent23_unconditional
    cs n hne hlen hn hv hcyc

end

end PerfectoidBridge
