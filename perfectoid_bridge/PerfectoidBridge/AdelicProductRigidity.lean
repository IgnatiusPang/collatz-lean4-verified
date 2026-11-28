import PerfectoidBridge.PerfectoidFractalDim
import PerfectoidBridge.Stage4ConditionalClosure
import PerfectoidBridge.Stage6ExperimentalValidation
import PerfectoidBridge.Stage7Gen2Validation
import PerfectoidBridge.LaurentQuarticClosure
import CollatzLean.TwoAdicRationality
import Mathlib.Data.Nat.Totient

/-!
# Adelic Product Formula Discreteness, Furstenberg–Mahler `Φ` Rigidity & Control-Lyapunov Bridge

Formalizes the three global arithmetic mechanisms that separate the discrete integers `ℤ` / `ℕ`
(`dimH = 0`) from `2`-adic fractals via the global product formula:

1. **Adelic / Arakelov `{∞, 2, 3}` Height Coupling & Product-Formula Discreteness (`denseRange_nat_padicInt2`,
   `padic_ghost_cycle_five_sevenths`, `adelic_23_product_eq_coprime23Part`,
   `adelic_23_product_ge_one`, `adelic_23_product_eq_one_iff_s_unit`,
   `adelic_23_discreteness_gap`, `adelic_23_cycle_denominator_product`):**
   `ℕ` and `ℤ` are dense inside `ℤ_[2]` alone (indistinguishable metric-wise from rationals like
   `-5 / 7`, which solves `((2^4 - 3^2) : ℤ_[2]) * z₂ = -5` in `ℤ_[2]`), whereas inside
   `ℝ × ℤ_[2] × ℤ_[3]` every nonzero integer satisfies `|(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖ ≥ 1`
   with equality precisely for `{2, 3}`-S-units `± 2^a * 3^b`.
2. **Simultaneous Base-`2` / Base-`3` & Mersenne Rigidity via `padicParityMap` (`padicInt_digits_periodic_iff_mersenne_mul_int`,
   `noDivergentOrbits_iff_padicParityMap_odd_rational`, `collatz_iff_three_mul_padicParityMap_mem_int`):**
   Proves that arbitrary period-`p` binary periodicity on `ℤ_[2]` is equivalent to
   `(2^p - 1) * z ∈ ℤ`, deduces via Euler's totient theorem that `NoDivergentOrbits` holds iff
   `padicParityMap '' ℕ₊ ⊆ ℤ[(1/2)⁻¹]? ∩ ℚ_{(2)}` (`∃ odd d, d * Φ(n) ∈ ℤ`), and transports
   `collatz_iff_three_phi_is_integer` onto `ℤ_[2]` as `3 * padicParityMap (n : ℤ_[2]) ∈ ℤ`.
3. **Worst-Case Control-Lyapunov Equivalence Above `2^27 = 134,217,728` & Synthesis
   (`collatz_iff_carryLyapunovAt_134m`, `SyracuseControlLyapunovAbove`,
   `collatz_iff_syracuseControlLyapunovAbove_134m`, `three_mechanisms_crossing_fractal_wall`):**
   Proves exact two-way equivalence between `CollatzConjecture` and existence of an unboundedly
   decreasing worst-case potential above `134,217,728`, unifying all three mechanisms with the
   `PerfectoidFractalDim` barrier.
-/

namespace PerfectoidBridge

open CollatzLean
open scoped BigOperators

noncomputable section

private theorem prime_two_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private theorem prime_three_fact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### 1. Adelic `{∞, 2, 3}` Height Coupling & Product-Formula Discreteness vs. `ℤ_[2]` Density -/

section AdelicProductDiscreteness

/-- `ℕ` is topologically dense inside `ℤ_[2]` (`dimH = 0` inside a `1`-dimensional ultrametric space). -/
theorem denseRange_nat_padicInt2 : DenseRange ((↑) : ℕ → ℤ_[2]) := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  exact PadicInt.denseRange_natCast

/-- `ℤ` is topologically dense inside `ℤ_[2]`. -/
theorem denseRange_int_padicInt2 : DenseRange ((↑) : ℤ → ℤ_[2]) := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  exact PadicInt.denseRange_intCast

private theorem padicInt_norm_int_eq_one_of_not_dvd {p : ℕ} (hp : Fact (Nat.Prime p)) {z : ℤ}
    (hnd : ¬ (p : ℤ) ∣ z) : ‖(z : ℤ_[p])‖ = 1 := by
  let : Fact (Nat.Prime p) := hp
  have hle : ‖(z : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one (z : ℤ_[p])
  have hge : 1 ≤ ‖(z : ℤ_[p])‖ := by
    by_contra hlt
    exact hnd ((PadicInt.norm_int_lt_one_iff_dvd z).mp (lt_of_not_ge hlt))
  exact le_antisymm hle hge

private theorem padicInt_norm_nat_eq_one_of_not_dvd {p n : ℕ} (hp : Fact (Nat.Prime p))
    (hnd : ¬ p ∣ n) : ‖(n : ℤ_[p])‖ = 1 := by
  have hz : (n : ℤ_[p]) = ((n : ℤ) : ℤ_[p]) := by norm_cast
  rw [hz]
  exact padicInt_norm_int_eq_one_of_not_dvd hp (fun hdvd => hnd (Int.ofNat_dvd.mp hdvd))

/-- **Rational Ghost Cycle Witness `-5 / 7`:** in `ℤ_[2]` and `ℤ_[3]`, `7 = 2^4 - 3^2` is a unit
    of norm `1`, and `-5 / 7 ∈ ℤ_[2]` solves the `1`-circuit rational equation with `2`-adic norm `1`,
    showing why `ℤ_[2] × ℤ_[3]` alone cannot exclude rational ghost cycles without Archimedean coupling. -/
theorem padic_ghost_cycle_five_sevenths :
    ‖(7 : ℤ_[2])‖ = 1 ∧ ‖(7 : ℤ_[3])‖ = 1 ∧
      ∃ z₂ : ℤ_[2], ((2 : ℤ_[2]) ^ 4 - (3 : ℤ_[2]) ^ 2) * z₂ = -5 ∧ ‖z₂‖ = 1 := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  let : Fact (Nat.Prime 3) := prime_three_fact
  have h7_2 : ‖(7 : ℤ_[2])‖ = 1 := padicInt_norm_nat_eq_one_of_not_dvd prime_two_fact (by decide)
  have h7_3 : ‖(7 : ℤ_[3])‖ = 1 := padicInt_norm_nat_eq_one_of_not_dvd prime_three_fact (by decide)
  have h5_2 : ‖(-5 : ℤ_[2])‖ = 1 := padicInt_norm_int_eq_one_of_not_dvd prime_two_fact (by decide)
  have hu : IsUnit (7 : ℤ_[2]) := PadicInt.isUnit_iff.mpr h7_2
  rcases hu with ⟨u, hu_eq⟩
  refine ⟨h7_2, h7_3, -(5 : ℤ_[2]) * ↑(u⁻¹), ?_, ?_⟩
  · have hden : (2 : ℤ_[2]) ^ 4 - (3 : ℤ_[2]) ^ 2 = (7 : ℤ_[2]) := by norm_num
    rw [hden, ← hu_eq]
    calc
      (↑u : ℤ_[2]) * (-(5 : ℤ_[2]) * ↑(u⁻¹)) = -(5 : ℤ_[2]) * ((↑u : ℤ_[2]) * ↑(u⁻¹)) := by ring
      _ = -(5 : ℤ_[2]) * ((↑(u * u⁻¹) : ℤ_[2])) := by push_cast; rfl
      _ = -5 := by simp
  · rw [norm_mul, h5_2, PadicInt.norm_units, one_mul]

/-- The `{2, 3}`-free core obtained by dividing out all factors of `2` and `3`. -/
def coprime23Part (n : ℕ) : ℕ :=
  if h0 : n = 0 then 0
  else if n % 2 = 0 then coprime23Part (n / 2)
  else if n % 3 = 0 then coprime23Part (n / 3)
  else n
termination_by n
decreasing_by
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

theorem coprime23Part_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ coprime23Part n := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → 1 ≤ coprime23Part m) n ?_ hn
  intro m ih hm
  rw [coprime23Part]
  split_ifs with h0 h2 h3
  · omega
  · exact ih (m / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
  · exact ih (m / 3) (Nat.div_lt_self (by omega) (by decide)) (by omega)
  · exact hm

theorem coprime23Part_not_dvd_two {n : ℕ} (hn : 1 ≤ n) : ¬ 2 ∣ coprime23Part n := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → ¬ 2 ∣ coprime23Part m) n ?_ hn
  intro m ih hm
  rw [coprime23Part]
  split_ifs with h0 h2 h3
  · omega
  · exact ih (m / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
  · exact ih (m / 3) (Nat.div_lt_self (by omega) (by decide)) (by omega)
  · omega

theorem coprime23Part_not_dvd_three {n : ℕ} (hn : 1 ≤ n) : ¬ 3 ∣ coprime23Part n := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → ¬ 3 ∣ coprime23Part m) n ?_ hn
  intro m ih hm
  rw [coprime23Part]
  split_ifs with h0 h2 h3
  · omega
  · exact ih (m / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
  · exact ih (m / 3) (Nat.div_lt_self (by omega) (by decide)) (by omega)
  · omega

theorem exists_two_three_pow_mul_coprime23Part (n : ℕ) :
    ∃ a b : ℕ, n = 2 ^ a * 3 ^ b * coprime23Part n := by
  refine Nat.strongRecOn (motive := fun m => ∃ a b : ℕ, m = 2 ^ a * 3 ^ b * coprime23Part m) n ?_
  intro m ih
  by_cases h0 : m = 0
  · subst h0
    refine ⟨0, 0, ?_⟩
    simp [coprime23Part]
  · by_cases h2 : m % 2 = 0
    · obtain ⟨a, b, hab⟩ := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      have hcp : coprime23Part m = coprime23Part (m / 2) := by
        conv_lhs => rw [coprime23Part]
        simp [h0, h2]
      refine ⟨a + 1, b, ?_⟩
      have hm_eq : m = 2 * (m / 2) := by omega
      calc
        m = 2 * (m / 2) := hm_eq
        _ = 2 * (2 ^ a * 3 ^ b * coprime23Part (m / 2)) := by rw [← hab]
        _ = 2 ^ (a + 1) * 3 ^ b * coprime23Part m := by rw [hcp, pow_succ']; ring
    · by_cases h3 : m % 3 = 0
      · obtain ⟨a, b, hab⟩ := ih (m / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
        have hcp : coprime23Part m = coprime23Part (m / 3) := by
          conv_lhs => rw [coprime23Part]
          simp [h0, h2, h3]
        refine ⟨a, b + 1, ?_⟩
        have hm_eq : m = 3 * (m / 3) := by omega
        calc
          m = 3 * (m / 3) := hm_eq
          _ = 3 * (2 ^ a * 3 ^ b * coprime23Part (m / 3)) := by rw [← hab]
          _ = 2 ^ a * 3 ^ (b + 1) * coprime23Part m := by rw [hcp, pow_succ']; ring
      · refine ⟨0, 0, ?_⟩
        have hcp : coprime23Part m = m := by
          conv_lhs => rw [coprime23Part]
          simp [h0, h2, h3]
        rw [hcp]
        ring

private theorem coprime23Part_two_mul {k : ℕ} (_hk : 1 ≤ k) :
    coprime23Part (2 * k) = coprime23Part k := by
  conv_lhs => rw [coprime23Part]
  have h0 : 2 * k ≠ 0 := by omega
  have h2 : (2 * k) % 2 = 0 := by omega
  simp [h0, h2]

private theorem coprime23Part_three_mul {k : ℕ} (_hk : 1 ≤ k) (hk2 : ¬ 2 ∣ k) :
    coprime23Part (3 * k) = coprime23Part k := by
  conv_lhs => rw [coprime23Part]
  have h0 : 3 * k ≠ 0 := by omega
  have h2 : (3 * k) % 2 ≠ 0 := by omega
  have h3 : (3 * k) % 3 = 0 := by omega
  simp [h0, h2, h3]

theorem coprime23Part_two_three_pow (a b : ℕ) : coprime23Part (2 ^ a * 3 ^ b) = 1 := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul]
    induction b with
    | zero =>
      simp [coprime23Part]
    | succ b ih =>
      have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
      have hnot2 : ¬ 2 ∣ 3 ^ b := by
        intro hd
        have h2p : Nat.Prime 2 := Nat.prime_two
        have h23 : 2 ∣ 3 := h2p.dvd_of_dvd_pow hd
        omega
      rw [pow_succ', coprime23Part_three_mul hpos hnot2, ih]
  | succ a ih =>
    have hpos : 1 ≤ 2 ^ a * 3 ^ b :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    rw [pow_succ', mul_assoc, coprime23Part_two_mul hpos, ih]

/-- Exact `{∞, 2, 3}` product identity on `ℕ`: the product of Archimedean, `2`-adic, and `3`-adic
    norms cancels all factors `2^a * 3^b`, leaving the `{2, 3}`-free integer `coprime23Part n`. -/
theorem nat_adelic_23_product (n : ℕ) :
    (n : ℝ) * ‖(n : ℤ_[2])‖ * ‖(n : ℤ_[3])‖ = (coprime23Part n : ℝ) := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  let : Fact (Nat.Prime 3) := prime_three_fact
  refine Nat.strongRecOn
    (motive := fun m => (m : ℝ) * ‖(m : ℤ_[2])‖ * ‖(m : ℤ_[3])‖ = (coprime23Part m : ℝ)) n ?_
  intro m ih
  by_cases h0 : m = 0
  · subst h0
    simp [coprime23Part]
  · by_cases h2 : m % 2 = 0
    · let k := m / 2
      have hk_pos : 1 ≤ k := by omega
      have hk_lt : k < m := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hm_eq : m = 2 * k := by omega
      have ihk := ih k hk_lt
      have hcp : coprime23Part m = coprime23Part k := by
        rw [hm_eq]
        exact coprime23Part_two_mul hk_pos
      have hn2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
        rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
        norm_num
      have hn3 : ‖(2 : ℤ_[3])‖ = 1 := padicInt_norm_nat_eq_one_of_not_dvd prime_three_fact (by decide)
      rw [hcp, hm_eq]
      push_cast
      rw [norm_mul, norm_mul, hn2, hn3, one_mul]
      calc
        2 * (k : ℝ) * ((2 : ℝ)⁻¹ * ‖(k : ℤ_[2])‖) * ‖(k : ℤ_[3])‖
            = (2 * (2 : ℝ)⁻¹) * ((k : ℝ) * ‖(k : ℤ_[2])‖ * ‖(k : ℤ_[3])‖) := by ring
        _ = (coprime23Part k : ℝ) := by rw [mul_inv_cancel₀ (by norm_num), one_mul, ihk]
    · by_cases h3 : m % 3 = 0
      · let k := m / 3
        have hk_pos : 1 ≤ k := by omega
        have hk_lt : k < m := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hm_eq : m = 3 * k := by omega
        have ihk := ih k hk_lt
        have hcp : coprime23Part m = coprime23Part k := by
          rw [hm_eq]
          exact coprime23Part_three_mul hk_pos (by omega)
        have hn2 : ‖(3 : ℤ_[2])‖ = 1 :=
          padicInt_norm_nat_eq_one_of_not_dvd prime_two_fact (by decide)
        have hn3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
          rw [show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, PadicInt.norm_p]
          norm_num
        rw [hcp, hm_eq]
        push_cast
        rw [norm_mul, norm_mul, hn2, hn3, one_mul]
        calc
          3 * (k : ℝ) * ‖(k : ℤ_[2])‖ * ((3 : ℝ)⁻¹ * ‖(k : ℤ_[3])‖)
              = (3 * (3 : ℝ)⁻¹) * ((k : ℝ) * ‖(k : ℤ_[2])‖ * ‖(k : ℤ_[3])‖) := by ring
          _ = (coprime23Part k : ℝ) := by rw [mul_inv_cancel₀ (by norm_num), one_mul, ihk]
      · have hn2 : ‖(m : ℤ_[2])‖ = 1 := padicInt_norm_nat_eq_one_of_not_dvd prime_two_fact (by omega)
        have hn3 : ‖(m : ℤ_[3])‖ = 1 :=
          padicInt_norm_nat_eq_one_of_not_dvd prime_three_fact (by omega)
        have hcp : coprime23Part m = m := by
          conv_lhs => rw [coprime23Part]
          simp [h0, h2, h3]
        rw [hn2, hn3, hcp, mul_one, mul_one]

/-- Exact `{∞, 2, 3}` product identity on `ℤ`: `|z|_∞ * ‖z‖₂ * ‖z‖₃ = coprime23Part z.natAbs`. -/
theorem adelic_23_product_eq_coprime23Part (z : ℤ) :
    |(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖ = (coprime23Part z.natAbs : ℝ) := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  let : Fact (Nat.Prime 3) := prime_three_fact
  cases z with
  | ofNat n =>
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    change |((n : ℕ) : ℝ)| * ‖((n : ℕ) : ℤ_[2])‖ * ‖((n : ℕ) : ℤ_[3])‖ = (coprime23Part n : ℝ)
    rw [abs_of_nonneg hnn]
    exact nat_adelic_23_product n
  | negSucc n =>
    have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
    change |-((n + 1 : ℕ) : ℝ)| * ‖-((n + 1 : ℕ) : ℤ_[2])‖ * ‖-((n + 1 : ℕ) : ℤ_[3])‖ =
      (coprime23Part (n + 1) : ℝ)
    rw [abs_neg, abs_of_nonneg hnn, norm_neg, norm_neg]
    exact nat_adelic_23_product (n + 1)

/-- **Global Product-Formula Lower Bound:** every nonzero integer `z : ℤ` satisfies
    `|(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖ ≥ 1` inside `ℝ × ℤ_[2] × ℤ_[3]`. -/
theorem adelic_23_product_ge_one {z : ℤ} (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖ := by
  rw [adelic_23_product_eq_coprime23Part]
  have hpos : 1 ≤ coprime23Part z.natAbs := coprime23Part_pos (Int.natAbs_pos.mpr hz)
  exact_mod_cast hpos

/-- Equality holds in the `{∞, 2, 3}` product bound iff `z` is a `{2, 3}`-S-unit `± 2^a * 3^b`. -/
theorem adelic_23_product_eq_one_iff_s_unit {z : ℤ} (_hz : z ≠ 0) :
    |(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖ = 1 ↔ ∃ a b : ℕ, z.natAbs = 2 ^ a * 3 ^ b := by
  rw [adelic_23_product_eq_coprime23Part]
  constructor
  · intro heq
    have hcp : coprime23Part z.natAbs = 1 := by exact_mod_cast heq
    obtain ⟨a, b, hab⟩ := exists_two_three_pow_mul_coprime23Part z.natAbs
    rw [hcp, mul_one] at hab
    exact ⟨a, b, hab⟩
  · rintro ⟨a, b, hab⟩
    rw [hab, coprime23Part_two_three_pow, Nat.cast_one]

/-- **Adelic Discreteness Gap:** any integer `z : ℤ` landing inside the open adelic region
    `|(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖ < 1` must be `0`. -/
theorem adelic_23_discreteness_gap {z : ℤ}
    (hlt : |(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖ < 1) : z = 0 := by
  by_contra hne
  exact absurd (adelic_23_product_ge_one hne) (not_le_of_gt hlt)

private theorem pow_three_mod_two (k : ℕ) : ((3 : ℤ) ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [pow_succ']
    omega

private theorem pow_two_mod_three (S : ℕ) : ((2 : ℤ) ^ S) % 3 = 1 ∨ ((2 : ℤ) ^ S) % 3 = 2 := by
  induction S with
  | zero => left; decide
  | succ j ih =>
    rcases ih with h | h <;> rw [pow_succ'] <;> omega

/-- For every cycle denominator `D = 2^S - 3^k` (`1 ≤ S, 1 ≤ k`), both `2`-adic and `3`-adic
    norms equal `1`, forcing the Archimedean gap `|2^S - 3^k|_∞ ≥ 1`. -/
theorem adelic_23_cycle_denominator_product {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    ‖(((2 : ℤ) ^ S - 3 ^ k : ℤ) : ℤ_[2])‖ = 1 ∧
      ‖(((2 : ℤ) ^ S - 3 ^ k : ℤ) : ℤ_[3])‖ = 1 ∧
      1 ≤ |((2 : ℝ) ^ S - (3 : ℝ) ^ k)| := by
  have hnot2 : ¬ (2 : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ k) := by
    have h2S : (2 : ℤ) ∣ (2 : ℤ) ^ S := by
      rw [show S = (S - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    have h3k := pow_three_mod_two k
    omega
  have hnot3 : ¬ (3 : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ k) := by
    have h3k : (3 : ℤ) ∣ (3 : ℤ) ^ k := by
      rw [show k = (k - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 3 _
    rcases pow_two_mod_three S with h | h <;> omega
  have hne : (2 : ℤ) ^ S - 3 ^ k ≠ 0 := by
    intro heq
    have hpow : (2 : ℕ) ^ S = 3 ^ k := by exact_mod_cast sub_eq_zero.mp heq
    have h0 := (two_pow_eq_three_pow_iff S k).mp hpow
    omega
  have hn2 : ‖(((2 : ℤ) ^ S - 3 ^ k : ℤ) : ℤ_[2])‖ = 1 :=
    padicInt_norm_int_eq_one_of_not_dvd prime_two_fact hnot2
  have hn3 : ‖(((2 : ℤ) ^ S - 3 ^ k : ℤ) : ℤ_[3])‖ = 1 :=
    padicInt_norm_int_eq_one_of_not_dvd prime_three_fact hnot3
  have hprod := adelic_23_product_ge_one hne
  rw [hn2, hn3, mul_one, mul_one] at hprod
  refine ⟨hn2, hn3, ?_⟩
  exact_mod_cast hprod

end AdelicProductDiscreteness

/-! ### 2. Simultaneous Base-`2` / Base-`3` & Mersenne Rigidity via `padicParityMap` -/

section FurstenbergMahlerRigidity

/-- Coercing `n : ℕ` along `padicToTwoAdic : ℤ_[2] →+* TwoAdicInt` matches `TwoAdicInt.ofNat n`. -/
theorem padicToTwoAdic_natCast (n : ℕ) :
    padicToTwoAdic (n : ℤ_[2]) = TwoAdicInt.ofNat n := by
  apply TwoAdicInt.ext
  intro k
  change (PadicInt.toZModPow k (n : ℤ_[2])).val = n % 2 ^ k
  rw [map_natCast, ZMod.val_natCast]

/-- `padicParityMap` on `(n : ℤ_[2])` computes the exact parity conjugate `collatzPhi n`. -/
theorem padicToTwoAdic_padicParityMap_natCast (n : ℕ) :
    padicToTwoAdic (padicParityMap (n : ℤ_[2])) = collatzPhi n := by
  unfold padicParityMap collatzPhi
  change twoAdicEquivPadicInt.symm (twoAdicEquivPadicInt (parityMap (padicToTwoAdic (n : ℤ_[2])))) =
    parityMap (TwoAdicInt.ofNat n)
  rw [twoAdicEquivPadicInt.symm_apply_apply, padicToTwoAdic_natCast]

private theorem padicInt_eq_iff_toZModPow (x y : ℤ_[2]) :
    x = y ↔ ∀ k : ℕ, PadicInt.toZModPow k x = PadicInt.toZModPow k y := by
  constructor
  · rintro rfl k
    rfl
  · intro h
    apply twoAdicEquivPadicInt.symm.injective
    change padicToTwoAdic x = padicToTwoAdic y
    apply TwoAdicInt.ext
    intro k
    exact congrArg ZMod.val (h k)

theorem int_mul_eq_intCast_iff_dvd_approx (d m : ℤ) (z : ℤ_[2]) :
    (d : ℤ_[2]) * z = (m : ℤ_[2]) ↔
      ∀ k : ℕ, (2 : ℤ) ^ k ∣ d * ((padicToTwoAdic z).approx k : ℤ) - m := by
  rw [padicInt_eq_iff_toZModPow]
  refine forall_congr' fun k => ?_
  have hz : PadicInt.toZModPow k z = ((padicToTwoAdic z).approx k : ZMod (2 ^ k)) := by
    change PadicInt.toZModPow k z = ((PadicInt.toZModPow k z).val : ZMod (2 ^ k))
    exact (ZMod.natCast_zmod_val _).symm
  rw [map_mul, map_intCast, map_intCast, hz]
  have hsub :
      (d : ZMod (2 ^ k)) * ((padicToTwoAdic z).approx k : ZMod (2 ^ k)) = (m : ZMod (2 ^ k)) ↔
        ((d * ((padicToTwoAdic z).approx k : ℤ) - m : ℤ) : ZMod (2 ^ k)) = 0 := by
    push_cast
    exact sub_eq_zero.symm
  rw [hsub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

/-- **Base-`2` / Base-`3` Rigidity Characterization of `CollatzConjecture` on `ℤ_[2]`:**
    the global Collatz conjecture holds iff `padicParityMap (n : ℤ_[2]) ∈ (1/3) ℤ` for all `n ≥ 1`. -/
theorem collatz_iff_three_mul_padicParityMap_mem_int :
    CollatzConjecture ↔
      ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (3 : ℤ_[2]) * padicParityMap (n : ℤ_[2]) = (m : ℤ_[2]) := by
  rw [collatz_iff_three_phi_is_integer]
  refine forall₂_congr fun n _hn => exists_congr fun m => ?_
  have hiff := int_mul_eq_intCast_iff_dvd_approx 3 m (padicParityMap (n : ℤ_[2]))
  rw [padicToTwoAdic_padicParityMap_natCast n] at hiff
  norm_num at hiff
  exact hiff.symm

/-- `k`-th binary digit of `z : ℤ_[2]`. -/
def padicBit (k : ℕ) (z : ℤ_[2]) : ℕ :=
  twoAdicDigit k (padicToTwoAdic z)

private theorem approx_sub_bounds (y : TwoAdicInt) (k j : ℕ) :
    0 ≤ (y.approx (k + j) : ℤ) - (y.approx k : ℤ) ∧
      (y.approx (k + j) : ℤ) - (y.approx k : ℤ) ≤ (2 : ℤ) ^ k * ((2 : ℤ) ^ j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := approx_succ_int y (k + j)
    have hdk0 : 0 ≤ (twoAdicDigit (k + j) y : ℤ) := Int.natCast_nonneg _
    have hdk1 : (twoAdicDigit (k + j) y : ℤ) ≤ 1 := by exact_mod_cast twoAdicDigit_le_one (k + j) y
    have h2k_pos : (0 : ℤ) ≤ 2 ^ k := by positivity
    have h2kj_pos : (0 : ℤ) ≤ 2 ^ (k + j) := by positivity
    have hlow : 0 ≤ (2 : ℤ) ^ (k + j) * (twoAdicDigit (k + j) y : ℤ) :=
      mul_nonneg h2kj_pos hdk0
    have hstep : (2 : ℤ) ^ (k + j) * (twoAdicDigit (k + j) y : ℤ) ≤ 2 ^ (k + j) := by
      nlinarith
    have hpow_alg : (2 : ℤ) ^ k * ((2 : ℤ) ^ j - 1) + 2 ^ (k + j) =
        (2 : ℤ) ^ k * ((2 : ℤ) ^ (j + 1) - 1) := by
      rw [pow_add, pow_succ']
      ring
    have hk_add : k + (j + 1) = (k + j) + 1 := by omega
    rw [hk_add, hs]
    constructor <;> linarith [ih.1, ih.2]

/-- **General Period-`p` Mersenne Rationality on `ℤ_[2]`:** binary digits of `z : ℤ_[2]` are
    eventually `p`-periodic (`1 ≤ p`) iff `(2^p - 1) * z` is an ordinary integer `m : ℤ`. -/
theorem padicInt_digits_periodic_iff_mersenne_mul_int (z : ℤ_[2]) {p : ℕ} (hp : 1 ≤ p) :
    (∃ N : ℕ, ∀ k : ℕ, N ≤ k → padicBit (k + p) z = padicBit k z) ↔
      ∃ m : ℤ, ((2 : ℤ_[2]) ^ p - 1) * z = (m : ℤ_[2]) := by
  let y := padicToTwoAdic z
  let M : ℤ := (2 : ℤ) ^ p - 1
  have hM_eq_cast : (M : ℤ_[2]) = (2 : ℤ_[2]) ^ p - 1 := by
    dsimp [M]
    push_cast
    rfl
  have hM_ge : 1 ≤ M := by
    have hp1 : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ p := pow_le_pow_right₀ (by decide) hp
    dsimp [M]
    omega
  have hM_mod : M % 2 = 1 := by
    have hp_eq : p = (p - 1) + 1 := by omega
    have hpow : (2 : ℤ) ^ p = 2 * (2 : ℤ) ^ (p - 1) := by
      calc
        (2 : ℤ) ^ p = (2 : ℤ) ^ ((p - 1) + 1) := by rw [← hp_eq]
        _ = 2 * (2 : ℤ) ^ (p - 1) := pow_succ' 2 (p - 1)
    dsimp [M]
    omega
  have hrhs_equiv :
      (∃ m : ℤ, ((2 : ℤ_[2]) ^ p - 1) * z = (m : ℤ_[2])) ↔
        ∃ m : ℤ, ∀ k : ℕ, (2 : ℤ) ^ k ∣ M * (y.approx k : ℤ) - m := by
    refine exists_congr fun m => ?_
    rw [← hM_eq_cast]
    exact int_mul_eq_intCast_iff_dvd_approx M m z
  rw [hrhs_equiv]
  change (∃ N : ℕ, ∀ k : ℕ, N ≤ k → twoAdicDigit (k + p) y = twoAdicDigit k y) ↔
    ∃ m : ℤ, ∀ k : ℕ, (2 : ℤ) ^ k ∣ M * (y.approx k : ℤ) - m
  constructor
  · rintro ⟨N, hper⟩
    let m : ℤ := M * (y.approx N : ℤ) - ((y.approx (N + p) : ℤ) - (y.approx N : ℤ))
    have hkey : ∀ j : ℕ, M * (y.approx (N + j) : ℤ) - m =
        (y.approx (N + j + p) : ℤ) - (y.approx (N + j) : ℤ) := by
      intro j
      induction j with
      | zero =>
        simp [m]
      | succ j ih =>
        have h1 := approx_succ_int y (N + j)
        have h2 := approx_succ_int y (N + j + p)
        have hdig := hper (N + j) (by omega)
        have hadd1 : N + (j + 1) = (N + j) + 1 := by omega
        have hadd2 : N + (j + 1) + p = (N + j + p) + 1 := by omega
        have hadd3 : N + j + p = (N + j) + p := by omega
        rw [hadd1, show (N + j + 1) + p = (N + j + p) + 1 by omega]
        rw [h1, h2]
        rw [hadd3, hdig, ← hadd3]
        have hpow_p : (2 : ℤ) ^ (N + j + p) = (M + 1) * (2 : ℤ) ^ (N + j) := by
          dsimp [M]
          rw [show N + j + p = (N + j) + p by omega, pow_add]
          ring
        rw [hpow_p]
        nlinarith
    refine ⟨m, fun k => ?_⟩
    rcases Nat.le_total N k with hNk | hkN
    · obtain ⟨j, rfl⟩ : ∃ j, k = N + j := ⟨k - N, by omega⟩
      rw [hkey j, show N + j + p = (N + j) + p by omega]
      exact approx_sub_dvd y (N + j) p
    · obtain ⟨j, rfl⟩ : ∃ j, N = k + j := ⟨N - k, by omega⟩
      have h0 := hkey 0
      simp only [Nat.add_zero] at h0
      have hd1 : (2 : ℤ) ^ k ∣ M * (y.approx (k + j) : ℤ) - m := by
        rw [h0]
        have hd_kj := approx_sub_dvd y (k + j) p
        exact dvd_trans (pow_dvd_pow 2 (by omega : k ≤ k + j)) hd_kj
      have hd2 := approx_sub_dvd y k j
      have heq : M * (y.approx k : ℤ) - m =
          (M * (y.approx (k + j) : ℤ) - m) -
            ((y.approx (k + j) : ℤ) - (y.approx k : ℤ)) * M := by ring
      rw [heq]
      exact Int.dvd_sub hd1 (dvd_mul_of_dvd_left hd2 M)
  · rintro ⟨m, hm⟩
    let q : ℕ → ℤ := fun k => (M * (y.approx k : ℤ) - m) / (2 : ℤ) ^ k
    have hq : ∀ k, (2 : ℤ) ^ k * q k = M * (y.approx k : ℤ) - m :=
      fun k => Int.mul_ediv_cancel' (hm k)
    have hd_bd : ∀ k, twoAdicDigit k y ≤ 1 := fun k => twoAdicDigit_le_one k y
    have hrec : ∀ k, 2 * q (k + 1) = q k + M * (twoAdicDigit k y : ℤ) := by
      intro k
      have h1 := hq (k + 1)
      have h0 := hq k
      have hs := approx_succ_int y k
      rw [pow_succ] at h1
      have hne : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by decide)
      apply Int.eq_of_mul_eq_mul_left hne
      calc
        (2 : ℤ) ^ k * (2 * q (k + 1)) = (2 : ℤ) ^ k * 2 * q (k + 1) := by ring
        _ = M * (y.approx (k + 1) : ℤ) - m := h1
        _ = M * ((y.approx k : ℤ) + (2 : ℤ) ^ k * (twoAdicDigit k y : ℤ)) - m := by rw [hs]
        _ = (M * (y.approx k : ℤ) - m) + (2 : ℤ) ^ k * (M * (twoAdicDigit k y : ℤ)) := by ring
        _ = (2 : ℤ) ^ k * (q k + M * (twoAdicDigit k y : ℤ)) := by rw [← h0]; ring
    have hreach : ∀ r : ℕ, ∀ k, -(r : ℤ) ≤ q k → q k ≤ M + r → ∃ K, 0 ≤ q K ∧ q K ≤ M := by
      intro r
      induction r with
      | zero =>
        intro k h1 h2
        exact ⟨k, by omega, by omega⟩
      | succ r ih =>
        intro k h1 h2
        by_cases hin : 0 ≤ q k ∧ q k ≤ M
        · exact ⟨k, hin⟩
        · have hr := hrec k
          have hdk : twoAdicDigit k y = 0 ∨ twoAdicDigit k y = 1 := by
            have := hd_bd k
            omega
          by_cases hqm1 : q k = -1
          · rcases hdk with hd0 | hd1
            · rw [hqm1, hd0, Nat.cast_zero, mul_zero] at hr
              omega
            · rw [hqm1, hd1, Nat.cast_one, mul_one] at hr
              exact ⟨k + 1, by omega, by omega⟩
          · by_cases hqM1 : q k = M + 1
            · rcases hdk with hd0 | hd1
              · rw [hqM1, hd0, Nat.cast_zero, mul_zero] at hr
                exact ⟨k + 1, by omega, by omega⟩
              · rw [hqM1, hd1, Nat.cast_one, mul_one] at hr
                omega
            · rcases hdk with hd0 | hd1
              · rw [hd0, Nat.cast_zero, mul_zero] at hr
                exact ih (k + 1) (by omega) (by omega)
              · rw [hd1, Nat.cast_one, mul_one] at hr
                exact ih (k + 1) (by omega) (by omega)
    obtain ⟨K, hK⟩ := hreach (q 0).natAbs 0 (by omega) (by omega)
    have hinv : ∀ k, K ≤ k → 0 ≤ q k ∧ q k ≤ M := by
      intro k
      induction k with
      | zero =>
        intro hk
        have e : K = 0 := by omega
        rw [← e]
        exact hK
      | succ k ih =>
        intro hk
        rcases Nat.lt_or_ge k K with hlt | hge
        · have e : K = k + 1 := by omega
          rw [← e]
          exact hK
        · have hprev := ih hge
          have hr := hrec k
          have hdk : (twoAdicDigit k y : ℤ) ≤ 1 := by exact_mod_cast hd_bd k
          have hdk0 : 0 ≤ (twoAdicDigit k y : ℤ) := Int.natCast_nonneg _
          have hMdk0 : 0 ≤ M * (twoAdicDigit k y : ℤ) := by nlinarith
          have hMdk1 : M * (twoAdicDigit k y : ℤ) ≤ M := by nlinarith
          omega
    have hzero_absorb : ∀ k, q k = 0 → ∀ j, q (k + j) = 0 := by
      intro k hqk j
      induction j with
      | zero => simpa using hqk
      | succ j ih =>
        have hr := hrec (k + j)
        rw [ih, zero_add] at hr
        rw [show k + (j + 1) = (k + j) + 1 by omega]
        have hdk : twoAdicDigit (k + j) y = 0 ∨ twoAdicDigit (k + j) y = 1 := by
          have := hd_bd (k + j)
          omega
        rcases hdk with hd0 | hd1
        · rw [hd0, Nat.cast_zero, mul_zero] at hr
          omega
        · rw [hd1, Nat.cast_one, mul_one] at hr
          omega
    have hM_absorb : ∀ k, q k = M → ∀ j, q (k + j) = M := by
      intro k hqk j
      induction j with
      | zero => simpa using hqk
      | succ j ih =>
        have hr := hrec (k + j)
        rw [ih] at hr
        rw [show k + (j + 1) = (k + j) + 1 by omega]
        have hdk : twoAdicDigit (k + j) y = 0 ∨ twoAdicDigit (k + j) y = 1 := by
          have := hd_bd (k + j)
          omega
        rcases hdk with hd0 | hd1
        · rw [hd0, Nat.cast_zero, mul_zero] at hr
          omega
        · rw [hd1, Nat.cast_one, mul_one] at hr
          omega
    have hq_per : ∀ k, K ≤ k → q (k + p) = q k := by
      intro k hk
      obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℤ, (2 : ℤ) ^ k * Δ = (y.approx (k + p) : ℤ) - (y.approx k : ℤ) :=
        ⟨((y.approx (k + p) : ℤ) - (y.approx k : ℤ)) / (2 : ℤ) ^ k,
          Int.mul_ediv_cancel' (approx_sub_dvd y k p)⟩
      have h2k_pos : (0 : ℤ) < 2 ^ k := by positivity
      have hS := approx_sub_bounds y k p
      rw [← hΔ] at hS
      have hΔ_ge : 0 ≤ Δ := by nlinarith
      have hΔ_le : Δ ≤ M := by
        have hmul : (2 : ℤ) ^ k * Δ ≤ (2 : ℤ) ^ k * M := hS.2
        nlinarith
      have hmul_eq : (2 : ℤ) ^ k * ((M + 1) * q (k + p) - q k) = (2 : ℤ) ^ k * (M * Δ) := by
        calc
          (2 : ℤ) ^ k * ((M + 1) * q (k + p) - q k)
              = ((2 : ℤ) ^ (k + p) * q (k + p) - (2 : ℤ) ^ k * q k) := by
                  rw [pow_add]
                  dsimp [M]
                  ring
          _ = (M * (y.approx (k + p) : ℤ) - m) - (M * (y.approx k : ℤ) - m) := by
                  rw [hq (k + p), hq k]
          _ = M * ((y.approx (k + p) : ℤ) - (y.approx k : ℤ)) := by ring
          _ = (2 : ℤ) ^ k * (M * Δ) := by rw [← hΔ]; ring
      have hstep_eq : (M + 1) * q (k + p) - q k = M * Δ :=
        mul_left_cancel₀ h2k_pos.ne' hmul_eq
      have hdiff_eq : q k - q (k + p) = M * (q (k + p) - Δ) := by linarith
      have hk0 := hinv k hk
      have hkp := hinv (k + p) (by omega)
      let c : ℤ := q (k + p) - Δ
      have hc_lt2 : c < 2 := by
        by_contra hge2
        have hc2 : 2 ≤ c := by omega
        have : 2 * M ≤ M * c := by nlinarith
        linarith
      have hc_gt_neg2 : -2 < c := by
        by_contra hle_neg2
        have hcn2 : c ≤ -2 := by omega
        have : M * c ≤ -2 * M := by nlinarith
        linarith
      have hcases : c = -1 ∨ c = 0 ∨ c = 1 := by omega
      rcases hcases with hc | hc | hc
      · have hq0 : q k = 0 := by nlinarith
        have hqM : q (k + p) = M := by nlinarith
        have habs := hzero_absorb k hq0 p
        omega
      · have : q k - q (k + p) = 0 := by
          rw [hdiff_eq]
          change M * c = 0
          rw [hc, mul_zero]
        linarith
      · have hqM : q k = M := by nlinarith
        have hq0 : q (k + p) = 0 := by nlinarith
        have habs := hM_absorb k hqM p
        omega
    refine ⟨K, fun k hk => ?_⟩
    have r1 := hrec (k + p)
    have r0 := hrec k
    have e1 := hq_per k hk
    have e2 := hq_per (k + 1) (by omega)
    rw [show k + 1 + p = k + p + 1 by omega] at e2
    have hmul_d : M * (twoAdicDigit (k + p) y : ℤ) = M * (twoAdicDigit k y : ℤ) := by linarith
    have heq_int : (twoAdicDigit (k + p) y : ℤ) = (twoAdicDigit k y : ℤ) :=
      mul_left_cancel₀ (by omega : M ≠ 0) hmul_d
    exact_mod_cast heq_int

/-- **Odd-Denominator Rationality Characterization of `NoDivergentOrbits`:**
    no Collatz orbit diverges iff every `padicParityMap (n : ℤ_[2])` (`1 ≤ n`) is an odd-denominator
    rational in `ℤ_[2]`. -/
theorem noDivergentOrbits_iff_padicParityMap_odd_rational :
    NoDivergentOrbits ↔
      ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, d % 2 = 1 ∧
        ∃ m : ℤ, (d : ℤ_[2]) * padicParityMap (n : ℤ_[2]) = (m : ℤ_[2]) := by
  rw [noDivergentOrbits_iff_phi_eventually_periodic]
  refine forall₂_congr fun n _hn => ?_
  have hphi : collatzPhi n = padicToTwoAdic (padicParityMap (n : ℤ_[2])) :=
    (padicToTwoAdic_padicParityMap_natCast n).symm
  constructor
  · rintro ⟨N, p, hp, hper⟩
    have hbit : ∃ N' : ℕ, ∀ k : ℕ, N' ≤ k →
        padicBit (k + p) (padicParityMap (n : ℤ_[2])) = padicBit k (padicParityMap (n : ℤ_[2])) :=
      ⟨N, fun k hk => by simpa [padicBit, hphi] using hper k hk⟩
    obtain ⟨m, hm⟩ := (padicInt_digits_periodic_iff_mersenne_mul_int (padicParityMap (n : ℤ_[2])) hp).mp hbit
    have h1pow : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hmod_pow : (2 ^ p) % 2 = 0 := by
      rw [show p = (p - 1) + 1 by omega, pow_succ']
      omega
    refine ⟨2 ^ p - 1, by omega, m, ?_⟩
    rw [Nat.cast_sub h1pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact hm
  · rintro ⟨d, hd, m, hm⟩
    have hd_pos : 0 < d := by omega
    let p := d.totient
    have hp : 1 ≤ p := Nat.totient_pos.mpr hd_pos
    have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd)
    let u : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop
    have hu : u ^ p = 1 := ZMod.pow_totient u
    have hzmod : ((2 : ZMod d) ^ p) = 1 := by
      have := congrArg (fun x : (ZMod d)ˣ => (x : ZMod d)) hu
      simpa [u] using this
    have hzmod0 : (((2 : ℤ) ^ p - 1 : ℤ) : ZMod d) = 0 := by
      push_cast
      rw [hzmod, sub_self]
    have hdvd : (d : ℤ) ∣ (2 : ℤ) ^ p - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hzmod0
    rcases hdvd with ⟨c, hc⟩
    have hmers : ((2 : ℤ_[2]) ^ p - 1) * padicParityMap (n : ℤ_[2]) = ((c * m : ℤ) : ℤ_[2]) := by
      have hcast : ((2 : ℤ_[2]) ^ p - 1) = (c : ℤ_[2]) * (d : ℤ_[2]) := by
        have h1 : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) = (((d : ℤ) * c : ℤ) : ℤ_[2]) :=
          congrArg Int.cast hc
        push_cast at h1
        rw [h1, mul_comm]
      rw [hcast, mul_assoc, hm]
      push_cast
      ring
    obtain ⟨N, hbit⟩ :=
      (padicInt_digits_periodic_iff_mersenne_mul_int (padicParityMap (n : ℤ_[2])) hp).mpr ⟨c * m, hmers⟩
    refine ⟨N, p, hp, fun k hk => ?_⟩
    simpa [padicBit, hphi] using hbit k hk

end FurstenbergMahlerRigidity

/-! ### 3. Worst-Case Control-Lyapunov Equivalence Above `2^27` & Three-Mechanism Synthesis -/

section ControlLyapunovAndSynthesis

/-- **Exact Equivalence for `CarryLyapunovAt 134217728`:** global `CollatzConjecture` holds iff
    there exists an integer-valued Lyapunov potential strictly decreasing above `2^27 = 134,217,728`. -/
theorem collatz_iff_carryLyapunovAt_134m :
    CollatzConjecture ↔ CarryLyapunovAt 134217728 := by
  constructor
  · intro hC
    classical
    refine ⟨fun n => if hn : 1 ≤ n then Nat.find (hC n hn) else 0, fun _ => 1, ?_⟩
    intro n hn
    have hn1 : 1 ≤ n := by omega
    let t := Nat.find (hC n hn1)
    have ht_spec : iterCollatz t n = 1 := Nat.find_spec (hC n hn1)
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, iterCollatz] at ht_spec
      omega
    have h1_pos : 1 ≤ iterCollatz 1 n := iterCollatz_pos 1 n hn1
    have hnext : iterCollatz (t - 1) (iterCollatz 1 n) = 1 := by
      rw [← iterCollatz_add, show 1 + (t - 1) = t by omega]
      exact ht_spec
    have hfind_le : Nat.find (hC (iterCollatz 1 n) h1_pos) ≤ t - 1 :=
      Nat.find_min' (hC (iterCollatz 1 n) h1_pos) hnext
    refine ⟨le_rfl, ?_⟩
    simp only [hn1, h1_pos, ↓reduceDIte]
    exact lt_of_le_of_lt hfind_le (by omega : t - 1 < t)
  · exact lyapunov_134m_implies_collatz

/-- Non-linear odd-Syracuse control-Lyapunov condition above threshold `M`: every odd `n > M`
    reaches a strictly lower potential value `V (iterSyracuse k n) < V n` after some `k ≥ 1` steps. -/
def SyracuseControlLyapunovAbove (M : ℕ) (V : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, M < n → n % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ V (iterSyracuse k n) < V n

private theorem iterCollatz_val2_eq_oddPart_p46 (z : ℕ) (hz : 1 ≤ z) :
    iterCollatz (val2 z) z = oddPart z := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ih hm
  have hval : val2 m = if h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0 := by rw [val2]
  have hodd : oddPart m = if h : 0 < m ∧ m % 2 = 0 then oddPart (m / 2) else m := by rw [oddPart]
  rw [hval, hodd]
  split
  · rename_i hc
    have hstep : collatzStep m = m / 2 := by unfold collatzStep; split <;> omega
    have ih' := ih (m / 2) (by omega) (by omega)
    calc
      iterCollatz (val2 (m / 2) + 1) m = iterCollatz (val2 (m / 2)) (collatzStep m) := by
          rw [Nat.add_comm, iterCollatz_add]; rfl
      _ = iterCollatz (val2 (m / 2)) (m / 2) := by rw [hstep]
      _ = oddPart (m / 2) := ih'
  · rfl

private theorem syracuseStep_embeds_p46 (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ d : ℕ, 2 ≤ d ∧ iterCollatz d n = syracuseStep n := by
  rcases Nat.eq_zero_or_pos (val2 (3 * n + 1)) with hv0 | _hvpos
  · exfalso
    have hv : val2 (3 * n + 1) = val2 ((3 * n + 1) / 2) + 1 := by
      rw [val2]
      split
      · rfl
      · omega
    omega
  have hc1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep
    split <;> omega
  refine ⟨1 + val2 (3 * n + 1), by omega, ?_⟩
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [hc1]
  exact iterCollatz_val2_eq_oddPart_p46 (3 * n + 1) (by omega)

private theorem iterSyracuse_embeds_pos_p46 :
    ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n % 2 = 1 →
      ∃ d : ℕ, 1 ≤ d ∧ iterCollatz d n = iterSyracuse k n := by
  intro k
  induction k with
  | zero => intro _ h0 _ _; omega
  | succ k ih =>
    intro n _ hn hodd
    obtain ⟨d1, hd1, hid1⟩ := syracuseStep_embeds_p46 n hn hodd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨d1, by omega, hid1⟩
    · have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
      have hs_odd : syracuseStep n % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
      obtain ⟨d2, hd2, hid2⟩ := ih (syracuseStep n) hk_pos hs_pos hs_odd
      exact ⟨d1 + d2, by omega, by rw [iterCollatz_add, hid1]; exact hid2⟩

private theorem iterSyracuse_pos_odd_p46 (k n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    1 ≤ iterSyracuse k n ∧ iterSyracuse k n % 2 = 1 := by
  induction k generalizing n with
  | zero => exact ⟨hn, hodd⟩
  | succ k ih =>
    exact ih (syracuseStep n) (oddPart_pos (3 * n + 1) (by omega))
      (oddPart_odd (3 * n + 1) (by omega))

private theorem halving_prefix_even_p46 :
    ∀ j z : ℕ, 1 ≤ z → j < val2 z → iterCollatz j z % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro z hz hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · exact hc.2
    · omega
  | succ j ih =>
    intro z hz hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · have hstep : collatzStep z = z / 2 := by
        unfold collatzStep
        split <;> omega
      rw [Nat.add_comm j 1, iterCollatz_add]
      change iterCollatz j (collatzStep z) % 2 = 0
      rw [hstep]
      have hz2 : 1 ≤ z / 2 := by
        rcases Nat.eq_zero_or_pos (z / 2) with h0 | hpos
        · exfalso; omega
        · exact hpos
      exact ih (z / 2) hz2 (by omega)
    · omega

/-- **Worst-Case Non-Linear Control-Lyapunov Equivalence Above `2^27`:** `CollatzConjecture` holds
    iff there exists an arbitrary non-linear potential `V : ℕ → ℕ` strictly decreasing along odd
    Syracuse trajectories above `134,217,728`. -/
theorem collatz_iff_syracuseControlLyapunovAbove_134m :
    CollatzConjecture ↔ ∃ V : ℕ → ℕ, SyracuseControlLyapunovAbove 134217728 V := by
  constructor
  · intro hC
    classical
    let V : ℕ → ℕ := fun n => if hn : 1 ≤ n then Nat.find (hC n hn) else 0
    refine ⟨V, fun n hn hodd => ?_⟩
    have hn1 : 1 ≤ n := by omega
    let t := Nat.find (hC n hn1)
    have ht_spec : iterCollatz t n = 1 := Nat.find_spec (hC n hn1)
    have ht_ne0 : t ≠ 0 := by
      intro ht0
      rw [ht0, iterCollatz] at ht_spec
      omega
    let v := val2 (3 * n + 1)
    have hv_pos : 1 ≤ v := by
      dsimp [v]
      have hv_eq : val2 (3 * n + 1) =
          if h : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 then val2 ((3 * n + 1) / 2) + 1 else 0 := by
        rw [val2]
      rw [hv_eq]
      split_ifs with hc
      · omega
      · omega
    have hstep1 : collatzStep n = 3 * n + 1 := by
      unfold collatzStep
      split <;> omega
    have hembed : iterCollatz (1 + v) n = syracuseStep n := by
      rw [iterCollatz_add]
      change iterCollatz v (collatzStep n) = syracuseStep n
      rw [hstep1]
      exact iterCollatz_val2_eq_oddPart_p46 (3 * n + 1) (by omega)
    have h1v_le : 1 + v ≤ t := by
      by_contra hlt
      have ht_lt : t < 1 + v := Nat.lt_of_not_ge hlt
      obtain ⟨j, hj_eq⟩ : ∃ j, t = 1 + j := ⟨t - 1, by omega⟩
      have hj_lt : j < v := by omega
      have hev : iterCollatz t n % 2 = 0 := by
        rw [hj_eq, iterCollatz_add]
        change iterCollatz j (collatzStep n) % 2 = 0
        rw [hstep1]
        exact halving_prefix_even_p46 j (3 * n + 1) (by omega) hj_lt
      rw [ht_spec] at hev
      omega
    have hsyr_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
    have hrem : iterCollatz (t - (1 + v)) (syracuseStep n) = 1 := by
      rw [← hembed, ← iterCollatz_add, show 1 + v + (t - (1 + v)) = t by omega]
      exact ht_spec
    have hfind_le : Nat.find (hC (syracuseStep n) hsyr_pos) ≤ t - (1 + v) :=
      Nat.find_min' (hC (syracuseStep n) hsyr_pos) hrem
    refine ⟨1, le_rfl, ?_⟩
    change V (syracuseStep n) < V n
    dsimp [V]
    simp only [hsyr_pos, hn1, ↓reduceDIte]
    exact lt_of_le_of_lt hfind_le (by omega)
  · rintro ⟨V, hV⟩
    have hodd_core : ∀ e m : ℕ, 1 ≤ m → m % 2 = 1 → V m ≤ e →
        ∃ d : ℕ, 1 ≤ iterCollatz d m ∧ iterCollatz d m ≤ 134217728 := by
      intro e
      refine Nat.strongRecOn
        (motive := fun e => ∀ m : ℕ, 1 ≤ m → m % 2 = 1 → V m ≤ e →
          ∃ d : ℕ, 1 ≤ iterCollatz d m ∧ iterCollatz d m ≤ 134217728) e ?_
      intro e ih m hm hodd he
      rcases Nat.lt_or_ge 134217728 m with hm_gt | hm_le
      · obtain ⟨k, hk1, hVk⟩ := hV m hm_gt hodd
        obtain ⟨d1, _hd1, hid1⟩ := iterSyracuse_embeds_pos_p46 k m hk1 hm hodd
        obtain ⟨hs_pos, hs_odd⟩ := iterSyracuse_pos_odd_p46 k m hm hodd
        obtain ⟨d2, hd2_1, hd2_le⟩ := ih (V (iterSyracuse k m)) (by omega)
          (iterSyracuse k m) hs_pos hs_odd (le_refl _)
        exact ⟨d1 + d2, by rw [iterCollatz_add, hid1]; exact hd2_1,
          by rw [iterCollatz_add, hid1]; exact hd2_le⟩
      · exact ⟨0, hm, hm_le⟩
    intro n hn
    let u := oddPart n
    have hu_pos : 1 ≤ u := oddPart_pos n hn
    have hu_odd : u % 2 = 1 := oddPart_odd n hn
    have hval2 : iterCollatz (val2 n) n = u := iterCollatz_val2_eq_oddPart_p46 n hn
    obtain ⟨d, hd1, hd_le⟩ := hodd_core (V u) u hu_pos hu_odd (le_refl _)
    obtain ⟨k2, hk2⟩ := collatz_verified_up_to_134217728 (iterCollatz d u) hd1 hd_le
    refine ⟨val2 n + d + k2, ?_⟩
    rw [iterCollatz_add, iterCollatz_add, hval2]
    exact hk2

/-- **Unified Three-Mechanism Bridge Across the Fractal-Dimension Wall:**
    packages the `dimH = 0` density wall inside `ℤ_[2]` alongside the three arithmetic mechanisms
    that distinguish `ℤ` from generic `2`-adic fractals:
    (1) `{∞, 2, 3}` product-formula discreteness on `ℝ × ℤ_[2] × ℤ_[3]`,
    (2) base-`2`/base-`3` and odd-rational `padicParityMap` rigidity on `ℤ_[2]`, and
    (3) worst-case non-linear control-Lyapunov equivalence above `2^27 = 134,217,728`. -/
theorem three_mechanisms_crossing_fractal_wall :
    (dimH collatzNonShrinkingSet < 1 ∧
        dimH (Set.range ((↑) : ℕ → ℤ_[2])) = 0 ∧
        DenseRange ((↑) : ℕ → ℤ_[2])) ∧
      (∀ z : ℤ, z ≠ 0 → 1 ≤ |(z : ℝ)| * ‖(z : ℤ_[2])‖ * ‖(z : ℤ_[3])‖) ∧
      ((NoDivergentOrbits ↔
          ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, d % 2 = 1 ∧
            ∃ m : ℤ, (d : ℤ_[2]) * padicParityMap (n : ℤ_[2]) = (m : ℤ_[2])) ∧
        (CollatzConjecture ↔
          ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (3 : ℤ_[2]) * padicParityMap (n : ℤ_[2]) = (m : ℤ_[2]))) ∧
      (CollatzConjecture ↔ ∃ V : ℕ → ℕ, SyracuseControlLyapunovAbove 134217728 V) :=
  ⟨⟨dimH_collatzNonShrinkingSet_lt_one, dimH_natRange_eq_zero, denseRange_nat_padicInt2⟩,
   fun _ hz => adelic_23_product_ge_one hz,
   ⟨noDivergentOrbits_iff_padicParityMap_odd_rational,
    collatz_iff_three_mul_padicParityMap_mem_int⟩,
   collatz_iff_syracuseControlLyapunovAbove_134m⟩

/-- **Unconditional exclusion of all nontrivial Collatz cycles with `1 ≤ m ≤ 26` circuits:**
    combines the Phase-40 unconditional two-logarithm Padé form (`CollatzAnalytic`) with the
    Phase-47 two-tier excursion staircase & three-tier `2^27` sieve cascade (`ExcursionCascade26`)
    with zero unproved hypotheses, zero `sorry`, and zero `native_decide`. -/
theorem unconditional_no_nontrivial_cycles_le_26 (cs : List (ℕ × ℕ)) (n : ℕ)
    (hne : cs ≠ []) (hlen : cs.length ≤ 26) (hn : 1 ≤ n)
    (hv : ValidCircuits cs n) (hcyc : iterShortcut (totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzAnalytic.no_nontrivial_cycles_le_twenty_six_circuits cs n hne hlen hn hv hcyc

/-- Unconditional Result A (Phase 49): no nontrivial periodic shortcut cycle of any period
    `S ≥ 1` and any balance profile admits a circular two-swap cyclic shift. -/
theorem unconditional_no_two_swap_cycles (S x r : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : CollatzLean.iterShortcut S x = x)
    (hswap : CollatzLean.CircularTwoSwap (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x))) :
    x = 1 ∨ x = 2 :=
  CollatzAnalytic.no_nontrivial_two_swap_cycles S x r hS hx hcyc hswap

/-- Unconditional Result B (Phase 49): no nontrivial periodic shortcut cycle with circular
    discrepancy `≤ D₀` admits a circular `k`-swap cyclic shift once `86 * bitLen S + 2 * D₀ + 393 ≤ S / k`. -/
theorem unconditional_no_quasi_balanced_k_swap_cycles (S x r k D₀ : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hcyc : CollatzLean.iterShortcut S x = x)
    (hdisc : CollatzLean.HasWordDiscrepancy D₀ (CollatzLean.parityVec S x))
    (hswap : CollatzLean.CircularKSwapBlocks k (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x)))
    (hgap : 86 * CollatzLean.bitLen S + 2 * D₀ + 393 ≤ S / k) :
    x = 1 ∨ x = 2 :=
  CollatzAnalytic.no_nontrivial_quasi_balanced_k_swap_cycles S x r k D₀ hS hx hk hcyc hdisc hswap hgap

end ControlLyapunovAndSynthesis

end

end PerfectoidBridge
