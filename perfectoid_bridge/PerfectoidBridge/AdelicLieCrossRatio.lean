import PerfectoidBridge.PerfectoidFractalDim
import Mathlib.NumberTheory.Padics.PadicNumbers
import CollatzLean.ChristoffelCycles

/-!
# Phase 45: `S`-Arithmetic Lie Synthesis, `2`-Adic Iwasawa Logarithm, & Rational-Cycle Obstructions

Unifies the `perfectoid_bridge` and `collatz_lean` perspectives under the `{∞, 2, 3}`
`S`-arithmetic Lie group action of `Aff₁(ℝ) × Aff₁(ℚ_[2]) × Aff₁(ℚ_[3])` while proving exact
rigidity boundaries against two common heuristic overclaims:

1. **Solvable `aff₁` Lie Algebra & `{2, 3, ∞}` Product Formula (`aff1Bracket_jacobi`,
   `aff1Bracket_derived_zero`, `s_unit_adelic_product_formula`):**
   Formalizes the 2D affine Lie bracket `[(a₁, b₁), (a₂, b₂)] = (0, a₁ b₂ - a₂ b₁)`, proves
   its Jacobi identity and 2-step solvability (explaining why Ratner's unipotent semisimple
   rigidity stops short on `Aff₁`), and proves the `{∞, 2, 3}` adelic product formula
   `|3^a · 2^(-b)|_∞ · ‖3^a · 2^(-b)‖₂ · ‖3^a · 2^(-b)‖₃ = 1`.
2. **`2`-Adic Iwasawa Lie Logarithm & LTE Valuation (`iwasawaLog2`, `norm_iwasawaLog2`,
   `norm_three_pow_two_mul_sub_one`, `norm_iwasawaLog2_collatz_pow`):**
   Constructs `log₂(1 + 4z) = ∑_{n ≥ 0} (-1)^n (4z)^(n+1) / (n+1)` on `ℤ_[2]`, proves exact
   ultrametric isometric scaling `‖iwasawaLog2 z‖ = (1 / 4) * ‖z‖`, and shows that on `3^(2k)`
   it recovers the elementary `2`-adic Lifting-the-Exponent valuation `‖3^(2k) - 1‖ = (1 / 8) * ‖k‖₂`
   (while `|2^S - 3^A|_2 = |2^S - 3^A|_3 = 1`).
3. **Cross-Ratio Clustering vs. Piecewise Parity Breaking (`aff1_preserves_crossRatio`,
   `inv_preserves_crossRatio`, `padic_crossRatio_clustered_norm_eq_one`, `shortcutStep_breaks_crossRatio`):**
   Proves projective invariance of the `4`-point cross-ratio under single global `PGL₂` maps and
   ultrametric unit clustering, AND formally exhibits via `(1, 2, 5, 8) ↦ (2, 1, 8, 4)`
   (`8/7 ≠ -9/7`) that piecewise `div 2` vs. `(3x + 1)/2` switching breaks dynamical cross-ratio
   invariance along Collatz orbits.
4. **Adelic Parity-and-Mod-`3^r` Collision Floor
   (`adelic_parity_mod3_collision_archimedean_floor`):**
   Couples Terras `2`-adic parity uniqueness with `3^r` congruences and Archimedean discreteness:
   distinct integers agreeing on `k` Collatz parities and modulo `3^r` satisfy `2^k * 3^r ≤ |m - n|`.
5. **Exact Parity-LCP Valuation & `ℤ[1/6]` vs. `p ≥ 5` Rational-Cycle Obstruction
   (`shortcutStep_same_parity_norm2_double`, `two_pow_dvd_diff_iff_parityVec_eq`,
   `exact_two_adic_lcp_norm`, `s_int_inv_six_cycle_iff_integer_cycle`,
   `non_integer_lorenz_cycle_prime_ge_five_pole`):**
   Proves `‖T(x) - T(y)‖₂ = 2‖x - y‖₂` when `x ≡ y (mod 2)` (`v₂` drops by `1` until parity
   splits), characterizes `‖x - y‖₂ = 2^(-m)` as exact `m`-bit longest common prefix of
   `parityVec`, proves that a Lorenz cycle `C / (2^S - 3^A)` lies in `ℤ[1/6]` iff it lies in `ℤ`,
   and proves every non-integer rational Lorenz cycle fails integrality via a pole at some
   prime `p ≥ 5`.
-/

namespace PerfectoidBridge

open CollatzLean
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section SolvableLieAndProductFormula

/-- Elements of the 2-dimensional affine Lie algebra `aff₁(K)` represented as `(scale, trans)`. -/
abbrev Aff1Lie (K : Type*) := K × K

/-- Lie bracket `[(a₁, b₁), (a₂, b₂)] = (0, a₁ * b₂ - a₂ * b₁)` on `aff₁(K)`. -/
def aff1Bracket {K : Type*} [Ring K] (X Y : Aff1Lie K) : Aff1Lie K :=
  (0, X.1 * Y.2 - Y.1 * X.2)

theorem aff1Bracket_skew {K : Type*} [Ring K] (X Y : Aff1Lie K) :
    aff1Bracket X Y = -(aff1Bracket Y X) := by
  ext <;> simp [aff1Bracket]

theorem aff1Bracket_jacobi {K : Type*} [CommRing K] (X Y Z : Aff1Lie K) :
    aff1Bracket X (aff1Bracket Y Z) + aff1Bracket Y (aff1Bracket Z X) +
      aff1Bracket Z (aff1Bracket X Y) = 0 := by
  ext
  · simp [aff1Bracket]
  · simp only [Prod.snd_add, Prod.snd_zero, aff1Bracket]
    ring

/-- `aff₁` is metabelian (2-step solvable): brackets of derived elements vanish identically. -/
theorem aff1Bracket_derived_zero {K : Type*} [Ring K] (X₁ X₂ Y₁ Y₂ : Aff1Lie K) :
    aff1Bracket (aff1Bracket X₁ X₂) (aff1Bracket Y₁ Y₂) = (0, 0) := by
  simp [aff1Bracket]

private theorem norm_int_eq_one_padic {p : ℕ} [Fact (Nat.Prime p)] {k : ℤ}
    (hnd : ¬ ((p : ℤ) ∣ k)) : ‖(k : ℚ_[p])‖ = 1 := by
  have hle : ‖(k : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one (k : ℤ_[p])
  have hge : 1 ≤ ‖(k : ℤ_[p])‖ := by
    by_contra hlt
    exact hnd ((PadicInt.norm_int_lt_one_iff_dvd k).mp (lt_of_not_ge hlt))
  have hz : ‖(k : ℤ_[p])‖ = 1 := le_antisymm hle hge
  simpa [PadicInt.norm_def] using hz

private theorem norm_nat_eq_one_padic2 {m : ℕ} (hm : m % 2 = 1) : ‖(m : ℤ_[2])‖ = 1 := by
  have hnd : ¬ ((2 : ℤ) ∣ (m : ℤ)) := by omega
  have hq : ‖((m : ℤ) : ℚ_[2])‖ = 1 := norm_int_eq_one_padic hnd
  have hq' : ‖((m : ℤ_[2]) : ℚ_[2])‖ = 1 := by simpa using hq
  rwa [← PadicInt.norm_def] at hq'

/-- **Adelic `{∞, 2, 3}` Product Formula:** every `{2, 3}`-unit `3^a * 2^(-b)` has product of
    absolute values equal to `1` across `ℝ × ℚ_[2] × ℚ_[3]`. -/
theorem s_unit_adelic_product_formula (a b : ℤ) :
    |(3 : ℝ) ^ a * (2 : ℝ) ^ (-b)| *
        ‖(3 : ℚ_[2]) ^ a * (2 : ℚ_[2]) ^ (-b)‖ *
        ‖(3 : ℚ_[3]) ^ a * (2 : ℚ_[3]) ^ (-b)‖ = 1 := by
  have h3_q2 : ‖(3 : ℚ_[2])‖ = 1 := by
    simpa using norm_int_eq_one_padic (p := 2) (k := 3) (by decide)
  have h2_q3 : ‖(2 : ℚ_[3])‖ = 1 := by
    simpa using norm_int_eq_one_padic (p := 3) (k := 2) (by decide)
  have h2_q2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 2))
  have h3_q3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 3))
  have hR : |(3 : ℝ) ^ a * (2 : ℝ) ^ (-b)| = (3 : ℝ) ^ a * (2 : ℝ) ^ (-b) :=
    abs_of_pos (by positivity)
  have hQ2 : ‖(3 : ℚ_[2]) ^ a * (2 : ℚ_[2]) ^ (-b)‖ = (2 : ℝ) ^ b := by
    rw [norm_mul, norm_zpow, norm_zpow, h3_q2, one_zpow, one_mul, h2_q2, inv_zpow, zpow_neg, inv_inv]
  have hQ3 : ‖(3 : ℚ_[3]) ^ a * (2 : ℚ_[3]) ^ (-b)‖ = (3 : ℝ) ^ (-a) := by
    rw [norm_mul, norm_zpow, norm_zpow, h3_q3, h2_q3, one_zpow, mul_one, inv_zpow, ← zpow_neg]
  rw [hR, hQ2, hQ3]
  have h3pos : (0 : ℝ) < (3 : ℝ) := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  calc
    (3 : ℝ) ^ a * (2 : ℝ) ^ (-b) * (2 : ℝ) ^ b * (3 : ℝ) ^ (-a)
        = ((3 : ℝ) ^ a * (3 : ℝ) ^ (-a)) * ((2 : ℝ) ^ (-b) * (2 : ℝ) ^ b) := by ring
    _ = (3 : ℝ) ^ (a + -a) * (2 : ℝ) ^ (-b + b) := by
        rw [← zpow_add₀ h3pos.ne', ← zpow_add₀ h2pos.ne']
    _ = 1 := by simp

end SolvableLieAndProductFormula

section UltrametricAndIwasawaLog2

theorem ultrametric_norm_add_le {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    (a b : G) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  have h := IsUltrametricDist.dist_triangle_max (a + b) a 0
  have h1 : dist (a + b) 0 = ‖a + b‖ := by simp [dist_eq_norm]
  have h2 : dist (a + b) a = ‖b‖ := by simp [dist_eq_norm]
  have h3 : dist a 0 = ‖a‖ := by simp [dist_eq_norm]
  rw [h1, h2, h3, max_comm] at h
  exact h

theorem ultrametric_isosceles {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    {a b : G} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  have hle : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := ultrametric_norm_add_le a b
  rw [max_eq_left (le_of_lt h)] at hle
  have hge : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
    have ha : a = (a + b) + (-b) := by abel
    conv_lhs => rw [ha]
    exact ultrametric_norm_add_le (a + b) (-b)
  rw [norm_neg] at hge
  have hge' : ‖a‖ ≤ ‖a + b‖ := by
    rcases le_max_iff.mp hge with h1 | h2
    · exact h1
    · exact absurd h2 (not_le.mpr h)
  exact le_antisymm hle hge'

private theorem norm_padic2_two : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
  simpa [one_div] using (Padic.norm_p (p := 2))

private theorem norm_padicInt2_two : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
  simpa [one_div] using (PadicInt.norm_p (p := 2))

private theorem norm_padic2_four : ‖(4 : ℚ_[2])‖ = (1 / 4 : ℝ) := by
  have h4 : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
  rw [h4, norm_pow, norm_padic2_two]
  norm_num

private theorem norm_padicInt2_four : ‖(4 : ℤ_[2])‖ = (1 / 4 : ℝ) := by
  have h4 : (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 := by norm_num
  rw [h4, norm_pow, norm_padicInt2_two]
  norm_num

private theorem norm_natCast_padic2_ge :
    ∀ m : ℕ, 1 ≤ m → (1 / (m : ℝ)) ≤ ‖(m : ℚ_[2])‖ := by
  intro m
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → (1 / (m : ℝ)) ≤ ‖(m : ℚ_[2])‖) m ?_
  intro m ih hm
  by_cases h2 : 2 ∣ m
  · obtain ⟨j, rfl⟩ := h2
    have hj1 : 1 ≤ j := by omega
    have hjlt : j < 2 * j := by omega
    have hj := ih j hjlt hj1
    have hnorm : ‖((2 * j : ℕ) : ℚ_[2])‖ = (1 / 2 : ℝ) * ‖(j : ℚ_[2])‖ := by
      push_cast
      rw [norm_mul, norm_padic2_two]
    rw [hnorm]
    have hmul : (1 / ((2 * j : ℕ) : ℝ)) = (1 / 2 : ℝ) * (1 / (j : ℝ)) := by
      push_cast
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hj (by norm_num)
  · have hnd : ¬ ((2 : ℤ) ∣ (m : ℤ)) := fun h => h2 (Int.ofNat_dvd.mp h)
    have h1 : ‖((m : ℤ) : ℚ_[2])‖ = 1 := norm_int_eq_one_padic (p := 2) hnd
    have h1' : ‖(m : ℚ_[2])‖ = 1 := by simpa using h1
    rw [h1']
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_one_of_le₀ hm1 (by positivity)

private theorem succ_add_three_le_two_pow : ∀ k : ℕ, k + 4 ≤ 2 ^ (k + 2)
  | 0 => by decide
  | k + 1 => by
    have ih := succ_add_three_le_two_pow k
    have hpos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow (k + 2) 2 (by decide)
    rw [pow_succ']
    omega

/-- `n`-th Taylor term `(-1)^n * (4z)^(n+1) / (n+1)` of the `2`-adic logarithm `log₂(1 + 4z)`. -/
def iwasawaLog2Term (z : ℤ_[2]) (n : ℕ) : ℚ_[2] :=
  (-1 : ℚ_[2]) ^ n * ((4 : ℚ_[2]) * (z : ℚ_[2])) ^ (n + 1) / ((n + 1 : ℕ) : ℚ_[2])

/-- `2`-adic Iwasawa Lie logarithm `log₂(1 + 4z)` on `ℤ_[2]`. -/
def iwasawaLog2 (z : ℤ_[2]) : ℚ_[2] :=
  ∑' n : ℕ, iwasawaLog2Term z n

private theorem norm_padicInt_cast (z : ℤ_[2]) : ‖(z : ℚ_[2])‖ = ‖z‖ :=
  (PadicInt.norm_def (z := z)).symm

private theorem norm_padicInt_pow_le_self (z : ℤ_[2]) (k : ℕ) : ‖z‖ ^ (k + 1) ≤ ‖z‖ := by
  have hle1 : ‖z‖ ≤ 1 := PadicInt.norm_le_one z
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  have hpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ hnn hle1
  calc
    ‖z‖ ^ (k + 1) = ‖z‖ ^ k * ‖z‖ := pow_succ _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hpow hnn
    _ = ‖z‖ := one_mul _

private theorem norm_iwasawaLog2Term_zero (z : ℤ_[2]) :
    ‖iwasawaLog2Term z 0‖ = (1 / 4 : ℝ) * ‖z‖ := by
  unfold iwasawaLog2Term
  simp [norm_padic2_four]

private theorem norm_iwasawaLog2Term_one (z : ℤ_[2]) :
    ‖iwasawaLog2Term z 1‖ ≤ (1 / 8 : ℝ) * ‖z‖ := by
  unfold iwasawaLog2Term
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_mul, norm_padic2_four, norm_padicInt_cast]
  have hden : ‖((1 + 1 : ℕ) : ℚ_[2])‖ = (1 / 2 : ℝ) := by simpa using norm_padic2_two
  rw [hden, mul_pow]
  have hz2 : ‖z‖ ^ 2 ≤ ‖z‖ := norm_padicInt_pow_le_self z 1
  nlinarith

private theorem norm_iwasawaLog2Term_two (z : ℤ_[2]) :
    ‖iwasawaLog2Term z 2‖ ≤ (1 / 64 : ℝ) * ‖z‖ := by
  unfold iwasawaLog2Term
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_mul, norm_padic2_four, norm_padicInt_cast]
  have hden : ‖((2 + 1 : ℕ) : ℚ_[2])‖ = 1 := by
    simpa using norm_int_eq_one_padic (p := 2) (k := 3) (by decide)
  rw [hden, div_one, mul_pow]
  have hz3 : ‖z‖ ^ 3 ≤ ‖z‖ := norm_padicInt_pow_le_self z 2
  nlinarith

private theorem norm_iwasawaLog2Term_add_three (z : ℤ_[2]) (k : ℕ) :
    ‖iwasawaLog2Term z (k + 3)‖ ≤ (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ‖z‖ := by
  unfold iwasawaLog2Term
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_mul, norm_padic2_four, norm_padicInt_cast, mul_pow]
  have hden : (1 / ((k + 4 : ℕ) : ℝ)) ≤ ‖((k + 3 + 1 : ℕ) : ℚ_[2])‖ := by
    simpa [Nat.add_assoc] using norm_natCast_padic2_ge (k + 4) (by omega)
  have hden_pos : 0 < ‖((k + 3 + 1 : ℕ) : ℚ_[2])‖ :=
    lt_of_lt_of_le (by positivity) hden
  have hinv_le : (‖((k + 3 + 1 : ℕ) : ℚ_[2])‖)⁻¹ ≤ (k + 4 : ℝ) := by
    have hmul : 1 ≤ (k + 4 : ℝ) * ‖((k + 3 + 1 : ℕ) : ℚ_[2])‖ := by
      have hm := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ (k + 4 : ℝ))
      have hdiv : (k + 4 : ℝ) * (1 / ((k + 4 : ℕ) : ℝ)) = 1 := by
        push_cast
        field_simp
      linarith
    have hcancel := inv_mul_cancel₀ hden_pos.ne'
    nlinarith
  have hpow_le : (k + 4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    exact_mod_cast succ_add_three_le_two_pow k
  have hz_pow : ‖z‖ ^ (k + 3 + 1) ≤ ‖z‖ := norm_padicInt_pow_le_self z (k + 3)
  have hnum_le : (1 / 4 : ℝ) ^ (k + 3 + 1) * ‖z‖ ^ (k + 3 + 1) ≤
      (1 / 4 : ℝ) ^ (k + 4) * ‖z‖ :=
    mul_le_mul_of_nonneg_left hz_pow (by positivity)
  have h2_inv : (2 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 4) =
      (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    calc
      (2 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 4)
          = (2 : ℝ) ^ (k + 2) * ((1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (5 + (k + 1))) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
              show 2 * (k + 4) = (k + 2) + (5 + (k + 1)) by omega,
              pow_add (1 / 2 : ℝ) (k + 2) (5 + (k + 1))]
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (k + 2) * ((1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (k + 1)) := by
            rw [← mul_assoc, ← mul_pow, pow_add (1 / 2 : ℝ) 5 (k + 1)]
      _ = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by norm_num
  rw [div_eq_mul_inv]
  calc
    (1 / 4 : ℝ) ^ (k + 3 + 1) * ‖z‖ ^ (k + 3 + 1) * (‖((k + 3 + 1 : ℕ) : ℚ_[2])‖)⁻¹
        ≤ (1 / 4 : ℝ) ^ (k + 4) * ‖z‖ * (2 : ℝ) ^ (k + 2) :=
          mul_le_mul hnum_le (le_trans hinv_le hpow_le) (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (k + 4)) * ‖z‖ := by ring
    _ = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ‖z‖ := by rw [h2_inv]

theorem summable_iwasawaLog2Term (z : ℤ_[2]) : Summable (iwasawaLog2Term z) := by
  rw [← summable_nat_add_iff 3]
  have hgeom : Summable (fun k : ℕ => (1 / 32 : ℝ) * ‖z‖ * (1 / 2 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b h => by omega)).mul_left ((1 / 32 : ℝ) * ‖z‖)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  refine Filter.Eventually.of_forall fun k => ?_
  simpa [mul_assoc, mul_left_comm, mul_comm] using norm_iwasawaLog2Term_add_three z k

/-- **Ultrametric Isometric Scaling of `2`-Adic Iwasawa Logarithm:**
    for every `z : ℤ_[2]`, `‖log₂(1 + 4z)‖ = (1 / 4) * ‖z‖`. -/
theorem norm_iwasawaLog2 (z : ℤ_[2]) : ‖iwasawaLog2 z‖ = (1 / 4 : ℝ) * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    have h0 : iwasawaLog2Term 0 = fun _ => 0 := by
      funext n
      simp [iwasawaLog2Term]
    simp [iwasawaLog2, h0]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hs : Summable (iwasawaLog2Term z) := summable_iwasawaLog2Term z
    have hsplit : iwasawaLog2 z =
        iwasawaLog2Term z 0 + ∑' n : ℕ, iwasawaLog2Term z (n + 1) := by
      have h1 := hs.sum_add_tsum_nat_add 1
      simpa [iwasawaLog2] using h1.symm
    have hs1 : Summable (fun n : ℕ => iwasawaLog2Term z (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs
    have hsplit_tail : ∑' n : ℕ, iwasawaLog2Term z (n + 1) =
        (iwasawaLog2Term z 1 + iwasawaLog2Term z 2) +
          ∑' k : ℕ, iwasawaLog2Term z (k + 3) := by
      have h2 := hs1.sum_add_tsum_nat_add 2
      simpa [Finset.sum_range_succ, add_assoc] using h2.symm
    have hgeom_base : Summable (fun k : ℕ => ((1 / 64 : ℝ) * ‖z‖) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 64 : ℝ) * ‖z‖)
    have hgeom : Summable (fun k : ℕ => (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ‖z‖) :=
      hgeom_base.congr fun k => by rw [pow_succ']; ring
    have hs3_norm : Summable (fun k : ℕ => ‖iwasawaLog2Term z (k + 3)‖) :=
      Summable.of_norm_bounded_eventually_nat hgeom
        (Filter.Eventually.of_forall fun k => by
          simpa using norm_iwasawaLog2Term_add_three z k)
    have htsum_geom : (∑' k : ℕ, (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ‖z‖) =
        (1 / 32 : ℝ) * ‖z‖ := by
      have hsub : (fun k : ℕ => (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ‖z‖) =
          fun k => ((1 / 64 : ℝ) * ‖z‖) * (1 / 2 : ℝ) ^ k := by
        funext k
        rw [pow_succ']
        ring
      rw [hsub, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have htail_bound : ‖∑' n : ℕ, iwasawaLog2Term z (n + 1)‖ ≤ (11 / 64 : ℝ) * ‖z‖ := by
      rw [hsplit_tail]
      have htri1 := norm_add_le (iwasawaLog2Term z 1 + iwasawaLog2Term z 2)
        (∑' k : ℕ, iwasawaLog2Term z (k + 3))
      have htri2 := norm_add_le (iwasawaLog2Term z 1) (iwasawaLog2Term z 2)
      have htsum_norm : ‖∑' k : ℕ, iwasawaLog2Term z (k + 3)‖ ≤
          ∑' k : ℕ, ‖iwasawaLog2Term z (k + 3)‖ :=
        norm_tsum_le_tsum_norm hs3_norm
      have htsum_le : ∑' k : ℕ, ‖iwasawaLog2Term z (k + 3)‖ ≤
          ∑' k : ℕ, (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ‖z‖ :=
        hs3_norm.tsum_le_tsum (norm_iwasawaLog2Term_add_three z) hgeom
      have h1 := norm_iwasawaLog2Term_one z
      have h2 := norm_iwasawaLog2Term_two z
      linarith
    have hstrict : ‖∑' n : ℕ, iwasawaLog2Term z (n + 1)‖ < ‖iwasawaLog2Term z 0‖ := by
      rw [norm_iwasawaLog2Term_zero]
      linarith
    rw [hsplit, ultrametric_isosceles hstrict, norm_iwasawaLog2Term_zero]

theorem iwasawaLog2_eq_zero_iff (z : ℤ_[2]) : iwasawaLog2 z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hnorm := norm_iwasawaLog2 z
    rw [h, norm_zero] at hnorm
    have hz : ‖z‖ = 0 := by linarith
    exact norm_eq_zero.mp hz
  · intro hz
    subst hz
    have h0 : iwasawaLog2Term 0 = fun _ => 0 := by
      funext n
      simp [iwasawaLog2Term]
    simp [iwasawaLog2, h0]

private theorem nine_pow_mod_four (j : ℕ) : 9 ^ j % 4 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

private theorem nine_pow_odd_mod_sixteen (m : ℕ) : 9 ^ (2 * m + 1) % 16 = 9 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hexp : 9 ^ (2 * (m + 1) + 1) = 9 ^ (2 * m + 1) * 81 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
      norm_num
    rw [hexp]
    omega

/-- **`2`-Adic LTE Valuation of Collatz Powers:**
    for all `k : ℕ`, `‖3^(2k) - 1‖₂ = (1 / 8) * ‖k‖₂`. -/
theorem norm_three_pow_two_mul_sub_one :
    ∀ k : ℕ, ‖(3 : ℤ_[2]) ^ (2 * k) - 1‖ = (1 / 8 : ℝ) * ‖(k : ℤ_[2])‖ := by
  intro k
  refine Nat.strongRecOn
    (motive := fun k => ‖(3 : ℤ_[2]) ^ (2 * k) - 1‖ = (1 / 8 : ℝ) * ‖(k : ℤ_[2])‖) k ?_
  intro k ih
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases h2 : 2 ∣ k
    · obtain ⟨j, rfl⟩ := h2
      have hj1 : 1 ≤ j := by omega
      have hj := ih j (by omega)
      have hfac : (3 : ℤ_[2]) ^ (2 * (2 * j)) - 1 =
          ((3 : ℤ_[2]) ^ (2 * j) - 1) * ((3 : ℤ_[2]) ^ (2 * j) + 1) := by
        rw [show 2 * (2 * j) = 2 * j + 2 * j by omega, pow_add]
        ring
      have hadd_norm : ‖(3 : ℤ_[2]) ^ (2 * j) + 1‖ = (1 / 2 : ℝ) := by
        have h9mod : 9 ^ j % 4 = 1 := nine_pow_mod_four j
        have h9pos : 1 ≤ 9 ^ j := Nat.one_le_pow j 9 (by decide)
        obtain ⟨q, hq⟩ : ∃ q : ℕ, 9 ^ j + 1 = 2 * (2 * q + 1) := ⟨(9 ^ j - 1) / 4, by omega⟩
        have hnat : 3 ^ (2 * j) + 1 = 2 * (2 * q + 1) := by
          rw [← hq, pow_mul]
          norm_num
        have hcast : (3 : ℤ_[2]) ^ (2 * j) + 1 = (2 : ℤ_[2]) * ((2 * q + 1 : ℕ) : ℤ_[2]) := by
          exact_mod_cast hnat
        have hq_norm : ‖((2 * q + 1 : ℕ) : ℤ_[2])‖ = 1 :=
          norm_nat_eq_one_padic2 (by omega)
        rw [hcast, norm_mul, norm_padicInt2_two, hq_norm, mul_one]
      have hk_norm : ‖((2 * j : ℕ) : ℤ_[2])‖ = (1 / 2 : ℝ) * ‖(j : ℤ_[2])‖ := by
        push_cast
        rw [norm_mul, norm_padicInt2_two]
      rw [hfac, norm_mul, hj, hadd_norm, hk_norm]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have h9mod := nine_pow_odd_mod_sixteen m
      have h9ge : 1 ≤ 9 ^ (2 * m + 1) := Nat.one_le_pow _ 9 (by decide)
      obtain ⟨q, hq⟩ : ∃ q : ℕ, 9 ^ (2 * m + 1) = 8 * (2 * q + 1) + 1 :=
        ⟨(9 ^ (2 * m + 1) - 9) / 16, by omega⟩
      have hcast : (3 : ℤ_[2]) ^ (2 * (2 * m + 1)) - 1 =
          (2 : ℤ_[2]) ^ 3 * ((2 * q + 1 : ℕ) : ℤ_[2]) := by
        have hc : ((3 ^ (2 * (2 * m + 1)) : ℕ) : ℤ_[2]) =
            ((8 * (2 * q + 1) + 1 : ℕ) : ℤ_[2]) :=
          congrArg Nat.cast (by rw [pow_mul]; simpa using hq)
        have hqcast : ((2 * q + 1 : ℕ) : ℤ_[2]) = 2 * (q : ℤ_[2]) + 1 := by
          push_cast
          rfl
        push_cast at hc
        rw [hqcast]
        linear_combination hc
      have hq_norm : ‖((2 * q + 1 : ℕ) : ℤ_[2])‖ = 1 :=
        norm_nat_eq_one_padic2 (by omega)
      have hk_norm : ‖((2 * m + 1 : ℕ) : ℤ_[2])‖ = 1 :=
        norm_nat_eq_one_padic2 (by omega)
      rw [hcast, norm_mul, norm_pow, norm_padicInt2_two, hq_norm, hk_norm]
      norm_num

/-- **Iwasawa Logarithm on Collatz Powers:**
    `‖log₂(3^(2k))‖₂ = ‖log₂(1 + 4 * ((3^(2k) - 1)/4))‖₂ = (1 / 8) * ‖k‖₂`.
    Mathematically this recovers the elementary `2`-adic LTE valuation of `3^(2k) - 1`, while
    `‖2^S - 3^A‖₂ = ‖2^S - 3^A‖₃ = 1` pushes cycle denominator cancellation to primes `p ≥ 5`. -/
theorem norm_iwasawaLog2_collatz_pow (k : ℕ) :
    ‖iwasawaLog2 (((3 ^ (2 * k) - 1) / 4 : ℕ) : ℤ_[2])‖ = (1 / 8 : ℝ) * ‖(k : ℤ_[2])‖ := by
  have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ 3 (by decide)
  have hdiv : 4 ∣ 3 ^ (2 * k) - 1 := by
    have h9 : 9 ^ k % 4 = 1 := nine_pow_mod_four k
    have h39 : 3 ^ (2 * k) = 9 ^ k := by rw [pow_mul]; norm_num
    omega
  have hz_eq : (4 : ℤ_[2]) * (((3 ^ (2 * k) - 1) / 4 : ℕ) : ℤ_[2]) =
      (3 : ℤ_[2]) ^ (2 * k) - 1 := by
    have hnat : 4 * ((3 ^ (2 * k) - 1) / 4) + 1 = 3 ^ (2 * k) := by omega
    have hcast : ((4 * ((3 ^ (2 * k) - 1) / 4) + 1 : ℕ) : ℤ_[2]) = ((3 ^ (2 * k) : ℕ) : ℤ_[2]) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    exact eq_sub_of_add_eq hcast
  have hnorm_four :
      ‖(4 : ℤ_[2]) * (((3 ^ (2 * k) - 1) / 4 : ℕ) : ℤ_[2])‖ =
        (1 / 4 : ℝ) * ‖(((3 ^ (2 * k) - 1) / 4 : ℕ) : ℤ_[2])‖ := by
    rw [norm_mul, norm_padicInt2_four]
  rw [norm_iwasawaLog2, ← hnorm_four, hz_eq]
  exact norm_three_pow_two_mul_sub_one k

end UltrametricAndIwasawaLog2

section SemisimplePGL2CrossRatio

/-- Projective `4`-point cross-ratio invariant under `PGL₂(K)`. -/
def crossRatio {K : Type*} [Field K] (x₁ x₂ x₃ x₄ : K) : K :=
  ((x₁ - x₃) * (x₂ - x₄)) / ((x₁ - x₄) * (x₂ - x₃))

theorem aff1_preserves_crossRatio {K : Type*} [Field K] (a b x₁ x₂ x₃ x₄ : K) (ha : a ≠ 0) :
    crossRatio (a * x₁ + b) (a * x₂ + b) (a * x₃ + b) (a * x₄ + b) = crossRatio x₁ x₂ x₃ x₄ := by
  unfold crossRatio
  have h13 : (a * x₁ + b) - (a * x₃ + b) = a * (x₁ - x₃) := by ring
  have h24 : (a * x₂ + b) - (a * x₄ + b) = a * (x₂ - x₄) := by ring
  have h14 : (a * x₁ + b) - (a * x₄ + b) = a * (x₁ - x₄) := by ring
  have h23 : (a * x₂ + b) - (a * x₃ + b) = a * (x₂ - x₃) := by ring
  rw [h13, h24, h14, h23]
  have ha2 : a * a ≠ 0 := mul_ne_zero ha ha
  calc
    (a * (x₁ - x₃) * (a * (x₂ - x₄))) / (a * (x₁ - x₄) * (a * (x₂ - x₃)))
        = ((a * a) * ((x₁ - x₃) * (x₂ - x₄))) / ((a * a) * ((x₁ - x₄) * (x₂ - x₃))) := by ring
    _ = ((x₁ - x₃) * (x₂ - x₄)) / ((x₁ - x₄) * (x₂ - x₃)) := mul_div_mul_left _ _ ha2

theorem inv_preserves_crossRatio {K : Type*} [Field K] {x₁ x₂ x₃ x₄ : K}
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₄ : x₄ ≠ 0) :
    crossRatio x₁⁻¹ x₂⁻¹ x₃⁻¹ x₄⁻¹ = crossRatio x₁ x₂ x₃ x₄ := by
  unfold crossRatio
  field_simp [h₁, h₂, h₃, h₄]
  ring

theorem crossRatio_add_swap_eq_one {K : Type*} [Field K] {x₁ x₂ x₃ x₄ : K}
    (h₁₄ : x₁ ≠ x₄) (h₂₃ : x₂ ≠ x₃) :
    crossRatio x₁ x₂ x₃ x₄ + crossRatio x₁ x₃ x₂ x₄ = 1 := by
  unfold crossRatio
  have hden : (x₁ - x₄) * (x₂ - x₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₁₄) (sub_ne_zero.mpr h₂₃)
  have hden2 : (x₁ - x₄) * (x₃ - x₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₁₄) (sub_ne_zero.mpr (Ne.symm h₂₃))
  field_simp [hden, hden2]
  ring

/-- **Ultrametric `2`-Adic Cross-Ratio Clustering:**
    if `{x₁, x₂}` and `{x₃, x₄}` lie in two disjoint `2`-adic Cantor sub-balls separated by
    `‖x₁ - x₃‖ > max ‖x₁ - x₂‖ ‖x₃ - x₄‖`, then `crossRatio x₁ x₂ x₃ x₄` is a `2`-adic unit
    congruent to `1` modulo the uniformizer (`‖crossRatio - 1‖ < 1`). -/
theorem padic_crossRatio_clustered_norm_eq_one (x₁ x₂ x₃ x₄ : ℚ_[2])
    (h12 : ‖x₁ - x₂‖ < ‖x₁ - x₃‖) (h34 : ‖x₃ - x₄‖ < ‖x₁ - x₃‖) :
    ‖crossRatio x₁ x₂ x₃ x₄‖ = 1 ∧ ‖crossRatio x₁ x₂ x₃ x₄ - 1‖ < 1 := by
  have h13_pos : 0 < ‖x₁ - x₃‖ := lt_of_le_of_lt (norm_nonneg _) h12
  have h21 : ‖x₂ - x₁‖ < ‖x₁ - x₃‖ := by simpa [norm_sub_rev] using h12
  have h14 : ‖x₁ - x₄‖ = ‖x₁ - x₃‖ := by
    have heq : x₁ - x₄ = (x₁ - x₃) + (x₃ - x₄) := by ring
    rw [heq]
    exact ultrametric_isosceles h34
  have h23 : ‖x₂ - x₃‖ = ‖x₁ - x₃‖ := by
    have heq : x₂ - x₃ = (x₁ - x₃) + (x₂ - x₁) := by ring
    rw [heq]
    exact ultrametric_isosceles h21
  have h24 : ‖x₂ - x₄‖ = ‖x₁ - x₃‖ := by
    have heq : x₂ - x₄ = (x₁ - x₄) + (x₂ - x₁) := by ring
    rw [heq]
    have hlt : ‖x₂ - x₁‖ < ‖x₁ - x₄‖ := by rw [h14]; exact h21
    rw [ultrametric_isosceles hlt, h14]
  have hx14_ne : x₁ ≠ x₄ := by
    intro h
    have hz : ‖x₁ - x₄‖ = 0 := by rw [h, sub_self, norm_zero]
    linarith
  have hx23_ne : x₂ ≠ x₃ := by
    intro h
    have hz : ‖x₂ - x₃‖ = 0 := by rw [h, sub_self, norm_zero]
    linarith
  have hunit : ‖crossRatio x₁ x₂ x₃ x₄‖ = 1 := by
    unfold crossRatio
    rw [norm_div, norm_mul, norm_mul, h14, h23, h24]
    exact div_self (mul_ne_zero h13_pos.ne' h13_pos.ne')
  have hsub1 : crossRatio x₁ x₂ x₃ x₄ - 1 = -crossRatio x₁ x₃ x₂ x₄ := by
    have hsum := crossRatio_add_swap_eq_one hx14_ne hx23_ne
    linear_combination hsum
  have hlt1 : ‖crossRatio x₁ x₂ x₃ x₄ - 1‖ < 1 := by
    rw [hsub1, norm_neg]
    unfold crossRatio
    rw [norm_div, norm_mul, norm_mul, h14, norm_sub_rev x₃ x₂, h23]
    have hnum_lt : ‖x₁ - x₂‖ * ‖x₃ - x₄‖ < ‖x₁ - x₃‖ * ‖x₁ - x₃‖ :=
      mul_lt_mul' (le_of_lt h12) h34 (norm_nonneg _) h13_pos
    exact (div_lt_one (mul_pos h13_pos h13_pos)).mpr hnum_lt
  exact ⟨hunit, hlt1⟩

/-- **Piecewise Parity Branching Breaks Dynamical `PGL₂` Cross-Ratio Invariance:**
    on `(1, 2, 5, 8)` with distinct shortcut images `(2, 1, 8, 4)`, mixed even/odd affine
    branches change the `4`-point cross-ratio from `8 / 7` to `-9 / 7`. -/
theorem shortcutStep_breaks_crossRatio :
    crossRatio ((shortcutStep 1 : ℕ) : ℚ) ((shortcutStep 2 : ℕ) : ℚ)
      ((shortcutStep 5 : ℕ) : ℚ) ((shortcutStep 8 : ℕ) : ℚ) ≠
    crossRatio (1 : ℚ) 2 5 8 := by
  have h1 : shortcutStep 1 = 2 := by decide
  have h2 : shortcutStep 2 = 1 := by decide
  have h5 : shortcutStep 5 = 8 := by decide
  have h8 : shortcutStep 8 = 4 := by decide
  rw [h1, h2, h5, h8]
  unfold crossRatio
  norm_num

end SemisimplePGL2CrossRatio

section AdelicCollisionFloor

/-- **Adelic Parity-and-Mod-`3^r` Collision Floor:**
    any two distinct natural numbers `m ≠ n` that share `k` shortcut Collatz parities
    (`parityVec k m = parityVec k n`) and lie in the same `3^r` coset satisfy `2^k * 3^r ≤ |m - n|`. -/
theorem adelic_parity_mod3_collision_archimedean_floor (k r m n : ℕ) (hne : m ≠ n)
    (hpar : parityVec k m = parityVec k n) (hmod3 : m % 3 ^ r = n % 3 ^ r) :
    2 ^ k * 3 ^ r ≤ Int.natAbs ((m : ℤ) - (n : ℤ)) ∧ 2 ^ k * 3 ^ r ≤ max m n := by
  have h2pow_pos : 0 < 2 ^ k := pow_pos (by decide) k
  have hm_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt m h2pow_pos
  have hn_lt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n h2pow_pos
  have hpar_mod : parityVec k (m % 2 ^ k) = parityVec k (n % 2 ^ k) := by
    rw [terras_parity_periodicity k (m % 2 ^ k) m (Nat.mod_mod m (2 ^ k)),
        terras_parity_periodicity k (n % 2 ^ k) n (Nat.mod_mod n (2 ^ k)), hpar]
  have hmod2 : m % 2 ^ k = n % 2 ^ k :=
    terras_parity_injective k (m % 2 ^ k) (n % 2 ^ k) hm_lt hn_lt hpar_mod
  have hdiff_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
  have hgap_pos : 0 < Int.natAbs ((m : ℤ) - (n : ℤ)) := Int.natAbs_pos.mpr hdiff_ne
  have hdvd2Z : ((2 ^ k : ℕ) : ℤ) ∣ (m : ℤ) - (n : ℤ) :=
    Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod2.symm)
  have hdvd3Z : ((3 ^ r : ℕ) : ℤ) ∣ (m : ℤ) - (n : ℤ) :=
    Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod3.symm)
  have hdvd2 : 2 ^ k ∣ Int.natAbs ((m : ℤ) - (n : ℤ)) := Int.ofNat_dvd_left.mp hdvd2Z
  have hdvd3 : 3 ^ r ∣ Int.natAbs ((m : ℤ) - (n : ℤ)) := Int.ofNat_dvd_left.mp hdvd3Z
  have hcop : Nat.Coprime (2 ^ k) (3 ^ r) :=
    Nat.Coprime.pow k r (by decide : Nat.Coprime 2 3)
  have hdvd23 : 2 ^ k * 3 ^ r ∣ Int.natAbs ((m : ℤ) - (n : ℤ)) :=
    hcop.mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
  have hle_abs : 2 ^ k * 3 ^ r ≤ Int.natAbs ((m : ℤ) - (n : ℤ)) :=
    Nat.le_of_dvd hgap_pos hdvd23
  have hle_max : Int.natAbs ((m : ℤ) - (n : ℤ)) ≤ max m n := by
    omega
  exact ⟨hle_abs, le_trans hle_abs hle_max⟩

end AdelicCollisionFloor

section RationalCyclePrimeObstructionAndParityLCP

/-- **Stepwise `2`-Adic Unwinding on Shared-Parity Pairs:**
    whenever `x ≡ y (mod 2)`, `shortcutStep` expands the `2`-adic distance by exact factor `2`
    (equivalently `v₂(T(x) - T(y)) = v₂(x - y) - 1` until parities diverge). -/
theorem shortcutStep_same_parity_norm2_double (x y : ℕ) (hpar : x % 2 = y % 2) :
    ‖(((shortcutStep x : ℤ) - (shortcutStep y : ℤ) : ℤ) : ℤ_[2])‖ =
      2 * ‖(((x : ℤ) - (y : ℤ) : ℤ) : ℤ_[2])‖ := by
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := by omega
    have hsteps : (x : ℤ) - (y : ℤ) = 2 * ((shortcutStep x : ℤ) - (shortcutStep y : ℤ)) := by
      unfold shortcutStep
      simp [hx, hy]
      omega
    have hcast : (((x : ℤ) - (y : ℤ) : ℤ) : ℤ_[2]) =
        (2 : ℤ_[2]) * (((shortcutStep x : ℤ) - (shortcutStep y : ℤ) : ℤ) : ℤ_[2]) := by
      exact_mod_cast hsteps
    have hnorm := congrArg norm hcast
    rw [norm_mul, norm_padicInt2_two] at hnorm
    linarith
  · have hy : y % 2 ≠ 0 := by omega
    have hsteps : 2 * ((shortcutStep x : ℤ) - (shortcutStep y : ℤ)) = 3 * ((x : ℤ) - (y : ℤ)) := by
      unfold shortcutStep
      simp [hx, hy]
      omega
    have hcast : (2 : ℤ_[2]) * (((shortcutStep x : ℤ) - (shortcutStep y : ℤ) : ℤ) : ℤ_[2]) =
        (3 : ℤ_[2]) * (((x : ℤ) - (y : ℤ) : ℤ) : ℤ_[2]) := by
      exact_mod_cast hsteps
    have hnorm := congrArg norm hcast
    have h3 : ‖(3 : ℤ_[2])‖ = 1 := norm_nat_eq_one_padic2 (by decide)
    rw [norm_mul, norm_mul, norm_padicInt2_two, h3, one_mul] at hnorm
    linarith

private theorem two_pow_dvd_int_iff_norm_le :
    ∀ (m : ℕ) (d : ℤ), ((2 ^ m : ℕ) : ℤ) ∣ d ↔ ‖(d : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ m
  | 0, d => by
    simp [PadicInt.norm_le_one]
  | m + 1, d => by
    constructor
    · rintro ⟨q, hq⟩
      have hq' : d = 2 * ((2 ^ m : ℤ) * q) := by
        push_cast at hq
        rw [pow_succ'] at hq
        linear_combination hq
      have hc : (d : ℤ_[2]) = (2 : ℤ_[2]) * (((2 ^ m : ℤ) * q : ℤ) : ℤ_[2]) := by
        exact_mod_cast hq'
      have ih_q : ‖(((2 ^ m : ℤ) * q : ℤ) : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ m :=
        (two_pow_dvd_int_iff_norm_le m ((2 ^ m : ℤ) * q)).mp ⟨q, by push_cast; rfl⟩
      rw [hc, norm_mul, norm_padicInt2_two, pow_succ']
      nlinarith
    · intro hle
      have hpow_le : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
        rw [pow_succ']
        have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hlt1 : ‖(d : ℤ_[2])‖ < 1 := lt_of_le_of_lt hle (lt_of_le_of_lt hpow_le (by norm_num))
      obtain ⟨q, hq⟩ := (PadicInt.norm_int_lt_one_iff_dvd d).mp hlt1
      have hc : (d : ℤ_[2]) = (2 : ℤ_[2]) * (q : ℤ_[2]) := by exact_mod_cast hq
      rw [hc, norm_mul, norm_padicInt2_two, pow_succ'] at hle
      have hq_le : ‖(q : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ m := by linarith
      obtain ⟨r, hr⟩ := (two_pow_dvd_int_iff_norm_le m q).mpr hq_le
      refine ⟨r, ?_⟩
      push_cast at hr ⊢
      rw [pow_succ']
      linear_combination hq + 2 * hr

/-- **Exact `2^m` Divisibility ↔ `m`-Bit Parity Prefix Identity:**
    two natural numbers `x, y` satisfy `2^m ∣ (x - y)` if and only if they share the exact
    same first `m` shortcut Collatz parities (`parityVec m x = parityVec m y`). -/
theorem two_pow_dvd_diff_iff_parityVec_eq (m x y : ℕ) :
    ((2 ^ m : ℕ) : ℤ) ∣ (x : ℤ) - (y : ℤ) ↔ parityVec m x = parityVec m y := by
  constructor
  · intro hdvd
    have hdvd' : ((2 ^ m : ℕ) : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨-c, ?_⟩
      linear_combination -hc
    have hmodZ : (x : ℤ) ≡ (y : ℤ) [ZMOD ((2 ^ m : ℕ) : ℤ)] := Int.modEq_iff_dvd.mpr hdvd'
    have hmod : x % 2 ^ m = y % 2 ^ m := Int.natCast_modEq_iff.mp hmodZ
    exact terras_parity_periodicity m x y hmod
  · intro hpar
    have h2pow_pos : 0 < 2 ^ m := pow_pos (by decide) m
    have hx_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt x h2pow_pos
    have hy_lt : y % 2 ^ m < 2 ^ m := Nat.mod_lt y h2pow_pos
    have hpar_mod : parityVec m (x % 2 ^ m) = parityVec m (y % 2 ^ m) := by
      rw [terras_parity_periodicity m (x % 2 ^ m) x (Nat.mod_mod x (2 ^ m)),
          terras_parity_periodicity m (y % 2 ^ m) y (Nat.mod_mod y (2 ^ m)), hpar]
    have hmod : x % 2 ^ m = y % 2 ^ m :=
      terras_parity_injective m (x % 2 ^ m) (y % 2 ^ m) hx_lt hy_lt hpar_mod
    exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod.symm)

/-- **`2`-Adic Ball Membership ↔ `m`-Bit Parity Prefix:**
    `parityVec m x = parityVec m y ↔ ‖(x - y : ℤ_[2])‖ ≤ (1/2)^m`. -/
theorem parityVec_eq_iff_padic_norm_le (m x y : ℕ) :
    parityVec m x = parityVec m y ↔ ‖(((x : ℤ) - (y : ℤ) : ℤ) : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ m :=
  (two_pow_dvd_diff_iff_parityVec_eq m x y).symm.trans
    (two_pow_dvd_int_iff_norm_le m ((x : ℤ) - (y : ℤ)))

/-- **Exact `2`-Adic Valuation / Longest Common Prefix (LCP) Law:**
    `x` and `y` diverge at exact parity index `m` (agreeing on the first `m` steps and splitting
    at step `m + 1`) if and only if `‖(x - y : ℤ_[2])‖ = (1 / 2)^m`, i.e., `v₂(x - y) = m`. -/
theorem exact_two_adic_lcp_norm (m x y : ℕ) :
    (parityVec m x = parityVec m y ∧ parityVec (m + 1) x ≠ parityVec (m + 1) y) ↔
      ‖(((x : ℤ) - (y : ℤ) : ℤ) : ℤ_[2])‖ = (1 / 2 : ℝ) ^ m := by
  constructor
  · rintro ⟨heq, hne⟩
    obtain ⟨q, hq⟩ := (two_pow_dvd_diff_iff_parityVec_eq m x y).mpr heq
    have hnd : ¬ ((2 : ℤ) ∣ q) := by
      intro h2q
      apply hne
      apply (two_pow_dvd_diff_iff_parityVec_eq (m + 1) x y).mp
      obtain ⟨r, hr⟩ := h2q
      refine ⟨r, ?_⟩
      push_cast at hq ⊢
      rw [pow_succ']
      linear_combination hq + (2 : ℤ) ^ m * hr
    have hqn : ‖(q : ℤ_[2])‖ = 1 := by
      have h : ‖((q : ℤ_[2]) : ℚ_[2])‖ = 1 := by
        simpa using norm_int_eq_one_padic (p := 2) hnd
      rwa [← PadicInt.norm_def] at h
    have hc : (((x : ℤ) - (y : ℤ) : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ m * (q : ℤ_[2]) := by
      exact_mod_cast hq
    rw [hc, norm_mul, norm_pow, norm_padicInt2_two, hqn, mul_one]
  · intro hnorm
    refine ⟨(parityVec_eq_iff_padic_norm_le m x y).mpr (le_of_eq hnorm), ?_⟩
    intro heq1
    have hle1 := (parityVec_eq_iff_padic_norm_le (m + 1) x y).mp heq1
    rw [hnorm, pow_succ'] at hle1
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    linarith

private theorem lorenz_pow_three_mod_two (A : ℕ) : ((3 : ℤ) ^ A) % 2 = 1 := by
  induction A with
  | zero => decide
  | succ j ih => rw [pow_succ']; omega

private theorem lorenz_pow_two_mod_three (S : ℕ) : ((2 : ℤ) ^ S) % 3 = 1 ∨ ((2 : ℤ) ^ S) % 3 = 2 := by
  induction S with
  | zero => left; decide
  | succ j ih => rcases ih with h | h <;> rw [pow_succ'] <;> omega

private theorem lorenz_den_not_dvd_two_int {S A : ℕ} (hS : 1 ≤ S) :
    ¬ ((2 : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ A)) := by
  have h2S : (2 : ℤ) ∣ (2 : ℤ) ^ S := by
    rw [show S = (S - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  have h3A := lorenz_pow_three_mod_two A
  omega

private theorem lorenz_den_not_dvd_three_int {S A : ℕ} (hA : 1 ≤ A) :
    ¬ ((3 : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ A)) := by
  have h3A : (3 : ℤ) ∣ (3 : ℤ) ^ A := by
    rw [show A = (A - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 3 _
  rcases lorenz_pow_two_mod_three S with h | h <;> omega

private theorem lorenz_den_ne_zero {S A : ℕ} (hS : 1 ≤ S) :
    (2 : ℤ) ^ S - (3 : ℤ) ^ A ≠ 0 := by
  intro heq
  have h2 := lorenz_den_not_dvd_two_int (A := A) hS
  rw [heq] at h2
  exact h2 (dvd_zero 2)

/-- **`ℤ[1/6]` vs. `ℚ ∩ ℤ₆` Rational-Cycle Collapse:**
    because `gcd(2^S - 3^A, 6) = 1`, a rational Lorenz cycle `x₀ = C / (2^S - 3^A)` belongs to
    `ℤ[1/6]` (i.e. `2^a * 3^b * x₀ ∈ ℤ`) **if and only if** `x₀ ∈ ℤ` (`(2^S - 3^A) ∣ C`). Thus
    rational ghost cycles like `-5 / 7` lie in `ℤ_{(2)} ∩ ℤ_{(3)}`, never in `ℤ[1/6]`. -/
theorem s_int_inv_six_cycle_iff_integer_cycle {S A : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (C : ℤ) :
    (∃ a b : ℕ, ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ (2 : ℤ) ^ a * (3 : ℤ) ^ b * C) ↔
      ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ C := by
  constructor
  · rintro ⟨a, b, hdvd⟩
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
    have hdvdN : D.natAbs ∣ (2 ^ a * 3 ^ b) * C.natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
      have hcast : Int.natAbs ((2 : ℤ) ^ a * (3 : ℤ) ^ b * C) = (2 ^ a * 3 ^ b) * C.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        norm_num
      rwa [hcast] at h1
    have hnot2 : ¬ 2 ∣ D.natAbs := fun h => lorenz_den_not_dvd_two_int hS (Int.ofNat_dvd_left.mpr h)
    have hnot3 : ¬ 3 ∣ D.natAbs := fun h => lorenz_den_not_dvd_three_int hA (Int.ofNat_dvd_left.mpr h)
    have hcop2 : Nat.Coprime D.natAbs 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
    have hcop3 : Nat.Coprime D.natAbs 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3).symm
    have hcop : Nat.Coprime D.natAbs (2 ^ a * 3 ^ b) :=
      (hcop2.pow_right a).mul_right (hcop3.pow_right b)
    exact Int.natAbs_dvd_natAbs.mp (hcop.dvd_of_dvd_mul_left hdvdN)
  · intro hC
    refine ⟨0, 0, ?_⟩
    simpa using hC

/-- **Exclusive `p ≥ 5` Poles of Non-Integer Rational Lorenz Cycles:**
    whenever `(2^S - 3^A) ∤ C` (`1 ≤ S, 1 ≤ A`), the reduced rational cycle `C / (2^S - 3^A)`
    has a genuine prime divisor `p ≥ 5` in its denominator (`p ∣ den`, `¬ p ∣ num`). -/
theorem non_integer_lorenz_cycle_prime_ge_five_pole {S A : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A)
    {C : ℤ} (hnot : ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ C)) :
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
    let g : ℕ := Nat.gcd D.natAbs C.natAbs
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧
      p ∣ (D.natAbs / g) ∧ ¬ (p ∣ (C.natAbs / g)) := by
  intro D g
  let N := D.natAbs
  let M := C.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr (lorenz_den_ne_zero hS)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M hN_pos
  have hgN : g ∣ N := Nat.gcd_dvd_left N M
  have hgM : g ∣ M := Nat.gcd_dvd_right N M
  have hgdN : g * (N / g) = N := Nat.mul_div_cancel' hgN
  have hgmM : g * (M / g) = M := Nat.mul_div_cancel' hgM
  have hd_ne_one : N / g ≠ 1 := by
    intro hd1
    have hg_eq : g = N := by rw [hd1, mul_one] at hgdN; exact hgdN
    have hNM : N ∣ M := by rwa [← hg_eq]
    exact hnot (Int.natAbs_dvd_natAbs.mp hNM)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd_ne_one
  have hpN : p ∣ N := dvd_trans hpd (Nat.div_dvd_of_dvd hgN)
  have hnot2 : ¬ 2 ∣ N := fun h => lorenz_den_not_dvd_two_int hS (Int.ofNat_dvd_left.mpr h)
  have hnot3 : ¬ 3 ∣ N := fun h => lorenz_den_not_dvd_three_int hA (Int.ofNat_dvd_left.mpr h)
  have hp2 : p ≠ 2 := by rintro rfl; exact hnot2 hpN
  have hp3 : p ≠ 3 := by rintro rfl; exact hnot3 hpN
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hnotM : ¬ (p ∣ M / g) := by
    intro hpM
    have hgpN : g * p ∣ N := by
      obtain ⟨k, hk⟩ := hpd
      refine ⟨k, ?_⟩
      calc
        N = g * (N / g) := hgdN.symm
        _ = g * (p * k) := by rw [hk]
        _ = g * p * k := by ring
    have hgpM : g * p ∣ M := by
      obtain ⟨k, hk⟩ := hpM
      refine ⟨k, ?_⟩
      calc
        M = g * (M / g) := hgmM.symm
        _ = g * (p * k) := by rw [hk]
        _ = g * p * k := by ring
    have hgpg : g * p ∣ g := Nat.dvd_gcd hgpN hgpM
    have hle := Nat.le_of_dvd hg_pos hgpg
    nlinarith [hp.two_le]
  exact ⟨p, hp, hp5, hpd, hnotM⟩

/-- Every primitive Christoffel shrinking Lorenz cycle (`1 ≤ A' < S'`, `3 ≤ S'`,
    `3 ^ A' < 2 ^ S'`, `Nat.Coprime A' S'`) has `D = 2 ^ S' - 3 ^ A' > 1`, and every prime
    divisor `p ∣ D` satisfies `5 ≤ p` and `¬ p ∣ C(w)` (every prime factor of `D` is a genuine
    reduced rational pole). -/
theorem christoffel_lorenz_cycle_all_prime_factors_are_poles
    (A' S' rho : Nat) (hA : 1 ≤ A') (hAS : A' < S') (hS3 : 3 ≤ S')
    (hcop : Nat.Coprime A' S') (hlt : 3 ^ A' < 2 ^ S') :
    let D := CollatzLean.natDist (2 ^ S') (3 ^ A')
    1 < D ∧ ∀ p : Nat, Nat.Prime p → p ∣ D →
      5 ≤ p ∧ ¬ p ∣ CollatzLean.shortcutWordDrift (CollatzLean.mechanicalWord A' S' rho) := by
  intro D
  have hS1 : 1 ≤ S' := by omega
  have hD_eq : D = 2 ^ S' - 3 ^ A' := by
    unfold D CollatzLean.natDist
    omega
  have hcop23 := CollatzLean.coprime_23_of_natDist_pow hA hS1
  have hcop_CD := CollatzLean.christoffel_drift_coprime_denom hA hAS hcop rho
  have hD_ne1 : D ≠ 1 := by
    intro hD1
    have hsub : 2 ^ S' - 3 ^ A' = 1 := hD_eq ▸ hD1
    have ⟨_, hS2⟩ := CollatzLean.two_pow_sub_three_pow_eq_one hA hlt hsub
    omega
  refine ⟨by omega, ?_⟩
  intro p hp hpd
  have hp2 : p ≠ 2 := by
    intro hp_eq
    subst hp_eq
    have hg : 2 ∣ Nat.gcd D 2 := Nat.dvd_gcd hpd (dvd_refl 2)
    rw [hcop23.1] at hg
    omega
  have hp3 : p ≠ 3 := by
    intro hp_eq
    subst hp_eq
    have hg : 3 ∣ Nat.gcd D 3 := Nat.dvd_gcd hpd (dvd_refl 3)
    rw [hcop23.2] at hg
    omega
  have hp5 : 5 ≤ p := by
    have hp_ge2 : 2 ≤ p := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact False.elim (hp2 rfl)
    · have : p = 3 ∨ 5 ≤ p := by omega
      rcases this with rfl | h5
      · exact False.elim (hp3 rfl)
      · exact h5
  refine ⟨hp5, ?_⟩
  intro hpc
  have hg : p ∣ Nat.gcd (CollatzLean.shortcutWordDrift (CollatzLean.mechanicalWord A' S' rho)) D :=
    Nat.dvd_gcd hpc hpd
  rw [hcop_CD] at hg
  have hp1 : p ≤ 1 := Nat.le_of_dvd (by decide) hg
  have := hp.two_le
  omega

/-- Forwarding the Phase 48 Mathlib-free Christoffel cycle exclusion theorem into `PerfectoidBridge`. -/
theorem no_nontrivial_christoffel_collatz_cycles (S x A rho : Nat)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hAS : A ≤ S)
    (hcyc : CollatzLean.iterShortcut S x = x)
    (hpv : CollatzLean.parityVec S x = CollatzLean.mechanicalWord A S rho) :
    x = 1 ∨ x = 2 :=
  CollatzLean.no_nontrivial_christoffel_collatz_cycles S x A rho hS hx hAS hcyc hpv

end RationalCyclePrimeObstructionAndParityLCP

end

end PerfectoidBridge
