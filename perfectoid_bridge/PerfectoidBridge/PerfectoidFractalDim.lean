import PerfectoidBridge.Stage3FontaineAinf
import CollatzLean.AdelicUnitInvertibility
import CollatzLean.CarryDynamics
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Algebra.Polynomial.Expand

/-!
# Phase 44: Perfectoid 2-Adic Fractals, Sierpiński Tilt & Hausdorff Dimension

Connects the perfectoid/tilting bridge (`Stage2WittDeltaCarry.lean`, `Stage3FontaineAinf.lean`)
to fractal geometry on `ℤ_[2]` and characteristic-`2` polynomial dynamics:

1. **Ultrametric Cantor IFS & Bernstein–Lagarias Isometry (`cantorBranch0`, `cantorBranch1`,
   `dist_cantorBranch0`, `dist_cantorBranch1`, `padicInt_cantor_self_similar`,
   `isometry_padicParityMap`):**
   `ℤ_[2]` decomposes into two disjoint `1/2`-scaled self-similar Cantor copies (`2 * z`, `2 * z + 1`),
   and the transported Bernstein–Lagarias parity map `padicParityMap` is a metric **isometry** of `ℤ_[2]`.
2. **Sierpiński Gasket in the Characteristic-`2` Tilt (`sierpinski_tilt_support_card`,
   `sierpinski_dyadic_mass_eq_three_pow`, `iterate_tiltOddCollatz_decomp`):**
   Iterating carry-free multiplication by `(X + 1)` in `(ZMod 2)[X]` yields `2 ^ popcount k` nonzero
   coefficients per row (`∑_{k < 2^m} 2 ^ s₂(k) = 3 ^ m`, box dimension `log₂ 3`), governing the
   linear part of `tiltOddCollatz` before `collatzTiltDefect` breaks self-similarity.
3. **Hausdorff Dimension `< 1` on Collatz Non-Shrinking Outliers (`dimH_collatzNonShrinkingSet_le`,
   `dimH_collatzNonShrinkingSet_lt_one`):**
   Lifts the tilted Chernoff exponential decay (`CollatzLean.chernoff_terras_exponential_decay`)
   to `2`-adic ball covers of `ℤ_[2]`, proving `dimH collatzNonShrinkingSet ≤ 31 / 32 < 1`.
4. **Formal Fractal-Dimension Barrier (`dimH_natRange_eq_zero`, `fractal_dimension_barrier`):**
   Because `ℕ ↪ ℤ_[2]` is countable, `dimH (Set.range ((↑) : ℕ → ℤ_[2])) = 0`, so proving
   `dimH < 1` (or even `dimH = 0`) on a subset cannot by itself rule out integer intersections.
-/

namespace PerfectoidBridge

open CollatzLean
open scoped BigOperators Polynomial

noncomputable section

section CantorIFSAndIsometry

private theorem prime_two_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Even branch `z ↦ 2 * z` of the `2`-adic Cantor iterated function system. -/
def cantorBranch0 (z : ℤ_[2]) : ℤ_[2] := 2 * z

/-- Odd branch `z ↦ 2 * z + 1` of the `2`-adic Cantor iterated function system. -/
def cantorBranch1 (z : ℤ_[2]) : ℤ_[2] := 2 * z + 1

theorem dist_cantorBranch0 (x y : ℤ_[2]) :
    dist (cantorBranch0 x) (cantorBranch0 y) = (1 / 2 : ℝ) * dist x y := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : cantorBranch0 x - cantorBranch0 y = 2 * (x - y) := by
    unfold cantorBranch0
    ring
  rw [hsub, norm_mul, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
  norm_num

theorem dist_cantorBranch1 (x y : ℤ_[2]) :
    dist (cantorBranch1 x) (cantorBranch1 y) = (1 / 2 : ℝ) * dist x y := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : cantorBranch1 x - cantorBranch1 y = 2 * (x - y) := by
    unfold cantorBranch1
    ring
  rw [hsub, norm_mul, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
  norm_num

private theorem approx_eq_iff_sub_mem_span_pow (x y : ℤ_[2]) (k : ℕ) :
    (padicToTwoAdic x).approx k = (padicToTwoAdic y).approx k ↔
      x - y ∈ Ideal.span {(2 : ℤ_[2]) ^ k} := by
  constructor
  · intro heq
    have hz : PadicInt.toZModPow k x = PadicInt.toZModPow k y :=
      ZMod.val_injective (2 ^ k) heq
    have hsub0 : PadicInt.toZModPow k (x - y) = 0 := by
      rw [map_sub, hz, sub_self]
    have hv := congrArg ZMod.val hsub0
    change ((x - y).appr k : ZMod (2 ^ k)).val = (0 : ZMod (2 ^ k)).val at hv
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt (x - y) k), ZMod.val_zero] at hv
    have hspec := PadicInt.appr_spec k (x - y)
    rw [hv, Nat.cast_zero, sub_zero] at hspec
    exact hspec
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    have h1 := congrArg (PadicInt.toZModPow k) hq
    rw [map_sub, map_mul, map_pow, map_ofNat] at h1
    have h2k : ((2 : ZMod (2 ^ k)) ^ k) = 0 := by
      norm_cast
      exact ZMod.natCast_self (2 ^ k)
    rw [h2k, zero_mul, sub_eq_zero] at h1
    exact congrArg ZMod.val h1

/-- **Self-Similar `ℤ_[2]` Cantor Decomposition:** `ℤ_[2]` is the disjoint union of its two
    `1/2`-scaled copies `cantorBranch0 (ℤ_[2])` and `cantorBranch1 (ℤ_[2])`. -/
theorem padicInt_cantor_self_similar :
    (Set.univ : Set ℤ_[2]) = Set.range cantorBranch0 ∪ Set.range cantorBranch1 ∧
      Disjoint (Set.range cantorBranch0) (Set.range cantorBranch1) := by
  constructor
  · ext z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    have hlt : (padicToTwoAdic z).approx 1 < 2 := by
      simpa using (padicToTwoAdic z).bounded 1
    rcases (show (padicToTwoAdic z).approx 1 = 0 ∨ (padicToTwoAdic z).approx 1 = 1 by omega) with
      h0 | h1
    · have hz0 : (padicToTwoAdic z).approx 1 = (padicToTwoAdic 0).approx 1 := by
        simp only [map_zero]
        exact h0
      have hmem := (approx_eq_iff_sub_mem_span_pow z 0 1).mp hz0
      rw [sub_zero, pow_one, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      exact Or.inl ⟨q, hq.symm⟩
    · have hz1 : (padicToTwoAdic z).approx 1 = (padicToTwoAdic 1).approx 1 := by
        have hone : (padicToTwoAdic 1).approx 1 = 1 := by
          simp only [map_one]
          rfl
        rw [h1, hone]
      have hmem := (approx_eq_iff_sub_mem_span_pow z 1 1).mp hz1
      rw [pow_one, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      exact Or.inr ⟨q, by unfold cantorBranch1; linear_combination -hq⟩
  · rw [Set.disjoint_left]
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    have hmod := congrArg (PadicInt.toZModPow 1) hy
    have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
    have hl : PadicInt.toZModPow 1 (cantorBranch0 x) = 0 := by
      unfold cantorBranch0
      rw [map_mul, map_ofNat, h2, zero_mul]
    have hr : PadicInt.toZModPow 1 (cantorBranch1 y) = 1 := by
      unfold cantorBranch1
      rw [map_add, map_mul, map_ofNat, map_one, h2, zero_mul, zero_add]
    rw [hl, hr] at hmod
    exact absurd hmod (by decide)

/-- Bernstein–Lagarias parity map transported from `CollatzLean.TwoAdicInt` onto `ℤ_[2]`. -/
def padicParityMap (z : ℤ_[2]) : ℤ_[2] :=
  twoAdicEquivPadicInt (parityMap (padicToTwoAdic z))

private theorem padicToTwoAdic_twoAdicEquivPadicInt (w : TwoAdicInt) :
    padicToTwoAdic (twoAdicEquivPadicInt w) = w := by
  change twoAdicEquivPadicInt.symm (twoAdicEquivPadicInt w) = w
  exact twoAdicEquivPadicInt.symm_apply_apply w

private theorem padicParityMap_approx_eq_iff (x y : ℤ_[2]) (k : ℕ) :
    (padicToTwoAdic (padicParityMap x)).approx k = (padicToTwoAdic (padicParityMap y)).approx k ↔
      (padicToTwoAdic x).approx k = (padicToTwoAdic y).approx k := by
  unfold padicParityMap
  rw [padicToTwoAdic_twoAdicEquivPadicInt, padicToTwoAdic_twoAdicEquivPadicInt]
  change encodeBits (parityVec k ((padicToTwoAdic x).approx k)) =
      encodeBits (parityVec k ((padicToTwoAdic y).approx k)) ↔
    (padicToTwoAdic x).approx k = (padicToTwoAdic y).approx k
  constructor
  · intro henc
    have hdec := congrArg (decodeBits k) henc
    have hlenx : (parityVec k ((padicToTwoAdic x).approx k)).length = k := parityVec_length k _
    have hleny : (parityVec k ((padicToTwoAdic y).approx k)).length = k := parityVec_length k _
    have hx := decodeBits_encodeBits (parityVec k ((padicToTwoAdic x).approx k))
    have hy := decodeBits_encodeBits (parityVec k ((padicToTwoAdic y).approx k))
    rw [hlenx] at hx
    rw [hleny] at hy
    rw [hx, hy] at hdec
    exact terras_parity_injective k _ _ ((padicToTwoAdic x).bounded k)
      ((padicToTwoAdic y).bounded k) hdec
  · intro heq
    rw [heq]

private theorem norm_sub_eq_of_same_approx_agreement {x y x' y' : ℤ_[2]}
    (h : ∀ k, (padicToTwoAdic x).approx k = (padicToTwoAdic y).approx k ↔
      (padicToTwoAdic x').approx k = (padicToTwoAdic y').approx k) :
    dist x' y' = dist x y := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hxy : x = y
  · have hx'y' : x' = y' := by
      apply twoAdicEquivPadicInt.symm.injective
      change padicToTwoAdic x' = padicToTwoAdic y'
      apply TwoAdicInt.ext
      intro k
      exact (h k).mp (by rw [hxy])
    rw [hxy, hx'y', sub_self, sub_self, norm_zero]
  · have hx'y' : x' ≠ y' := by
      intro heq
      apply hxy
      apply twoAdicEquivPadicInt.symm.injective
      change padicToTwoAdic x = padicToTwoAdic y
      apply TwoAdicInt.ext
      intro k
      exact (h k).mpr (by rw [heq])
    have hsub1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsub2 : x' - y' ≠ 0 := sub_ne_zero.mpr hx'y'
    have hle_iff1 (n : ℕ) : ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) ↔
        (padicToTwoAdic x).approx n = (padicToTwoAdic y).approx n := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, approx_eq_iff_sub_mem_span_pow]
      rfl
    have hle_iff2 (n : ℕ) : ‖x' - y'‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) ↔
        (padicToTwoAdic x').approx n = (padicToTwoAdic y').approx n := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, approx_eq_iff_sub_mem_span_pow]
      rfl
    have hval1 : (x - y).valuation ≤ (x' - y').valuation := by
      have hv1 : ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-((x - y).valuation : ℤ)) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hsub1]
      have hv2 : ‖x' - y'‖ ≤ ((2 : ℕ) : ℝ) ^ (-((x - y).valuation : ℤ)) :=
        (hle_iff2 _).mpr ((h _).mp ((hle_iff1 _).mp hv1))
      exact (PadicInt.norm_le_pow_iff_le_valuation (x' - y') hsub2 _).mp hv2
    have hval2 : (x' - y').valuation ≤ (x - y).valuation := by
      have hv2 : ‖x' - y'‖ ≤ ((2 : ℕ) : ℝ) ^ (-((x' - y').valuation : ℤ)) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hsub2]
      have hv1 : ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-((x' - y').valuation : ℤ)) :=
        (hle_iff1 _).mpr ((h _).mpr ((hle_iff2 _).mp hv2))
      exact (PadicInt.norm_le_pow_iff_le_valuation (x - y) hsub1 _).mp hv1
    have hval_eq : (x' - y').valuation = (x - y).valuation := le_antisymm hval2 hval1
    rw [PadicInt.norm_eq_zpow_neg_valuation hsub2, PadicInt.norm_eq_zpow_neg_valuation hsub1, hval_eq]

/-- `padicParityMap` preserves `2`-adic distances identically. -/
theorem dist_padicParityMap (x y : ℤ_[2]) :
    dist (padicParityMap x) (padicParityMap y) = dist x y :=
  norm_sub_eq_of_same_approx_agreement fun k => (padicParityMap_approx_eq_iff x y k).symm

/-- **Bernstein–Lagarias Fractal Isometry:** the transported parity conjugation `Φ : ℤ_[2] → ℤ_[2]`
    is a metric isometry preserving all ultrametric balls and Hausdorff dimension. -/
theorem isometry_padicParityMap : Isometry padicParityMap :=
  Isometry.of_dist_eq dist_padicParityMap

end CantorIFSAndIsometry

section SierpinskiTilt

private theorem expand_two_X_add_one :
    Polynomial.expand (ZMod 2) 2 (Polynomial.X + 1) = (Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [map_add, Polynomial.expand_X, map_one]
  linear_combination -Polynomial.X * h2

private theorem X_add_one_pow_two_mul (k : ℕ) :
    (Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 * k) =
      Polynomial.expand (ZMod 2) 2 ((Polynomial.X + 1 : (ZMod 2)[X]) ^ k) := by
  rw [pow_mul, ← expand_two_X_add_one, map_pow]

private theorem support_expand_two_card (f : (ZMod 2)[X]) :
    (Polynomial.expand (ZMod 2) 2 f).support.card = f.support.card := by
  have heq : (Polynomial.expand (ZMod 2) 2 f).support = f.support.image (2 * ·) := by
    ext n
    simp only [Polynomial.mem_support_iff, Finset.mem_image]
    rw [Polynomial.coeff_expand (by decide : 0 < 2) f n]
    constructor
    · intro hn
      by_cases hd : 2 ∣ n
      · simp only [hd, ↓reduceIte] at hn
        obtain ⟨k, rfl⟩ := hd
        exact ⟨k, by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hn, rfl⟩
      · simp only [hd, ↓reduceIte] at hn
        exact (hn rfl).elim
    · rintro ⟨a, ha, rfl⟩
      have hd : 2 ∣ 2 * a := ⟨a, rfl⟩
      simp only [hd, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ha
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ (by decide) hab)]

private theorem support_X_add_one_mul_expand_card (f : (ZMod 2)[X]) :
    ((Polynomial.X + 1 : (ZMod 2)[X]) * Polynomial.expand (ZMod 2) 2 f).support.card =
      2 * (Polynomial.expand (ZMod 2) 2 f).support.card := by
  let g := Polynomial.expand (ZMod 2) 2 f
  have hmul : (Polynomial.X + 1 : (ZMod 2)[X]) * g = g + Polynomial.X * g := by ring
  have hg_even : ∀ n, n ∈ g.support → 2 ∣ n := by
    intro n hn
    rw [Polynomial.mem_support_iff] at hn
    dsimp [g] at hn
    rw [Polynomial.coeff_expand (by decide : 0 < 2) f n] at hn
    by_contra hnd
    simp only [hnd, ↓reduceIte, not_true_eq_false] at hn
  have hxg_odd : ∀ n, n ∈ (Polynomial.X * g).support → ¬ 2 ∣ n := by
    intro n hn hd
    rw [Polynomial.mem_support_iff] at hn
    cases n with
    | zero =>
      simp at hn
    | succ m =>
      rw [Polynomial.coeff_X_mul] at hn
      have hm_even : 2 ∣ m := hg_even m (Polynomial.mem_support_iff.mpr hn)
      omega
  have hdisj : Disjoint g.support (Polynomial.X * g).support := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    exact hxg_odd n h2 (hg_even n h1)
  have hsup : (g + Polynomial.X * g).support = g.support ∪ (Polynomial.X * g).support := by
    ext n
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Finset.mem_union]
    constructor
    · intro hsum
      by_cases hg0 : g.coeff n = 0
      · rw [hg0, zero_add] at hsum
        exact Or.inr hsum
      · exact Or.inl hg0
    · rintro (hg0 | hxg0)
      · have hxg : (Polynomial.X * g).coeff n = 0 := by
          by_contra hne
          exact hxg_odd n (Polynomial.mem_support_iff.mpr hne)
            (hg_even n (Polynomial.mem_support_iff.mpr hg0))
        rw [hxg, add_zero]
        exact hg0
      · have hg0 : g.coeff n = 0 := by
          by_contra hne
          exact hxg_odd n (Polynomial.mem_support_iff.mpr hxg0)
            (hg_even n (Polynomial.mem_support_iff.mpr hne))
        rw [hg0, zero_add]
        exact hxg0
  have hxg_card : (Polynomial.X * g).support.card = g.support.card := by
    have heq : (Polynomial.X * g).support = g.support.map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext n
      simp only [Polynomial.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
      cases n with
      | zero => simp
      | succ m =>
        rw [Polynomial.coeff_X_mul]
        constructor
        · intro hm
          exact ⟨m, hm, rfl⟩
        · rintro ⟨a, ha, haeq⟩
          have : a = m := Nat.succ.inj haeq
          subst this
          exact ha
    rw [heq, Finset.card_map]
  rw [hmul, hsup, Finset.card_union_of_disjoint hdisj, hxg_card]
  dsimp [g]
  omega

/-- **Sierpiński Gasket Row-Support Law:** in the characteristic-`2` tilt `(ZMod 2)[X]`, row `k`
    of `(X + 1)^k` has exactly `2 ^ popcount k` nonzero coefficients. -/
theorem sierpinski_tilt_support_card (k : ℕ) :
    ((Polynomial.X + 1 : (ZMod 2)[X]) ^ k).support.card = 2 ^ popcount k := by
  refine Nat.strongRecOn (motive := fun k =>
    ((Polynomial.X + 1 : (ZMod 2)[X]) ^ k).support.card = 2 ^ popcount k) k ?_
  intro k ih
  cases k with
  | zero =>
    rw [popcount_zero, pow_zero, ← Polynomial.C_1, Polynomial.support_C (by decide)]
    rfl
  | succ k' =>
    let n := k' + 1
    have hn : 0 < n := by omega
    have hlt : n / 2 < n := by omega
    have ih_half := ih (n / 2) hlt
    rw [popcount_step n hn]
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have h2n : n = 2 * (n / 2) := by omega
      change ((Polynomial.X + 1 : (ZMod 2)[X]) ^ n).support.card = 2 ^ (popcount (n / 2) + n % 2)
      conv_lhs => rw [h2n]
      rw [hpar, add_zero, X_add_one_pow_two_mul, support_expand_two_card]
      exact ih_half
    · have h2n : n = 2 * (n / 2) + 1 := by omega
      change ((Polynomial.X + 1 : (ZMod 2)[X]) ^ n).support.card = 2 ^ (popcount (n / 2) + n % 2)
      conv_lhs => rw [h2n]
      rw [hpar, pow_succ', X_add_one_pow_two_mul, support_X_add_one_mul_expand_card,
        support_expand_two_card, ih_half]
      rw [Nat.pow_succ, Nat.mul_comm]

private theorem popcount_add_two_pow :
    ∀ m k : ℕ, k < 2 ^ m → popcount (k + 2 ^ m) = popcount k + 1 := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [popcount_zero, popcount_one]
  | succ m ih =>
    intro k hk
    have hpos : 0 < k + 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (k + 2 ^ (m + 1)) / 2 = k / 2 + 2 ^ m := by rw [hpow]; omega
    have hmod : (k + 2 ^ (m + 1)) % 2 = k % 2 := by rw [hpow]; omega
    rw [popcount_step _ hpos, hdiv, hmod, ih (k / 2) (by rw [hpow] at hk; omega)]
    cases k with
    | zero =>
      simp [popcount_zero]
    | succ k' =>
      rw [popcount_step (k' + 1) (by omega)]
      omega

/-- **Sierpiński Fractal Mass Law (`dim = log₂ 3`):** the cumulative number of active
    coefficients across rows `0 .. 2^m - 1` of the characteristic-`2` tilt is exactly `3^m`. -/
theorem sierpinski_dyadic_mass_eq_three_pow (m : ℕ) :
    (∑ k ∈ Finset.range (2 ^ m), ((Polynomial.X + 1 : (ZMod 2)[X]) ^ k).support.card) = 3 ^ m := by
  induction m with
  | zero =>
    simp [sierpinski_tilt_support_card, popcount_zero]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow, Finset.sum_range_add, ih]
    have hshift :
        (∑ k ∈ Finset.range (2 ^ m), ((Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ m + k)).support.card) =
          2 * ∑ k ∈ Finset.range (2 ^ m), ((Polynomial.X + 1 : (ZMod 2)[X]) ^ k).support.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
      rw [sierpinski_tilt_support_card, sierpinski_tilt_support_card, Nat.add_comm (2 ^ m) k,
        popcount_add_two_pow m k hk_lt, pow_succ']
    rw [hshift, ih, pow_succ']
    omega

/-- **Tilted Odd Collatz Linearity:** iterating `tiltOddCollatz t` in `PreTilt O 2` expands
    linearly as `(t + 1)^k * x + (tiltOddCollatz t)^[k] 0` (`collatzTiltDefect` measures how
    the integer `3n + 1` orbit deviates from this Sierpiński fractal power). -/
theorem iterate_tiltOddCollatz_decomp {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    (t x : PreTilt O 2) (k : ℕ) :
    (tiltOddCollatz t)^[k] x = (t + 1) ^ k * x + (tiltOddCollatz t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold tiltOddCollatz
    rw [pow_succ']
    ring

end SierpinskiTilt

section HausdorffDimension

/-- Dyadic cylinder ball `{z ∈ ℤ_[2] | z ≡ r (mod 2^k)}`. -/
def padicCylinder (k r : ℕ) : Set ℤ_[2] :=
  {z : ℤ_[2] | (padicToTwoAdic z).approx k = r}

/-- `2`-adic Collatz non-shrinking fractal: points whose `8m`-step parity trajectories fail
    exponential shortcut contraction for every `m ≥ 1`. -/
def collatzNonShrinkingSet : Set ℤ_[2] :=
  {z : ℤ_[2] | ∀ m : ℕ, 1 ≤ m → nonShrinking8m m ((padicToTwoAdic z).approx (8 * m)) = true}

theorem ediam_padicCylinder_le (k r : ℕ) :
    Metric.ediam (padicCylinder k r) ≤ (1 / 2 : ENNReal) ^ k := by
  let : Fact (Nat.Prime 2) := prime_two_fact
  rw [Metric.ediam_le_iff]
  intro x hx y hy
  have heq : (padicToTwoAdic x).approx k = (padicToTwoAdic y).approx k := hx.trans hy.symm
  have hmem := (approx_eq_iff_sub_mem_span_pow x y k).mp heq
  have hnorm : ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(k : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (x - y) k).mpr hmem
  have hdist : dist x y ≤ (1 / 2 : ℝ) ^ k := by
    rw [dist_eq_norm]
    calc
      ‖x - y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(k : ℤ)) := hnorm
      _ = (1 / 2 : ℝ) ^ k := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
          norm_cast
  rw [edist_dist]
  calc
    ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hdist
    _ = (1 / 2 : ENNReal) ^ k := by
        have h12 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
          rw [one_div (2 : ENNReal), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [ENNReal.ofReal_pow (by norm_num), ← h12]

private theorem countBelow_eq_finset_card (P : Nat → Bool) (N : ℕ) :
    countBelow P N = ((Finset.range N).filter fun i => P i = true).card := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [countBelow, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter]), ih]
    · exact ih

private theorem countBelow_nonShrinking_32m_le (m : ℕ) :
    countBelow (nonShrinking8m (4 * m)) (2 ^ (32 * m)) ≤ 2 ^ (31 * m) := by
  have hdecay := chernoff_terras_exponential_decay (4 * m)
  rw [show 8 * (4 * m) = 32 * m by omega] at hdecay
  have hbase : (2 : ℕ) * 65536 ^ 4 ≤ 84375 ^ 4 := by decide
  have hmul_pow : (2 : ℕ) ^ m * 65536 ^ (4 * m) ≤ 84375 ^ (4 * m) := by
    calc
      (2 : ℕ) ^ m * 65536 ^ (4 * m) = (2 * 65536 ^ 4) ^ m := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (84375 ^ 4) ^ m := Nat.pow_le_pow_left hbase m
      _ = 84375 ^ (4 * m) := by rw [← pow_mul]
  have hprod : 84375 ^ (4 * m) * countBelow (nonShrinking8m (4 * m)) (2 ^ (32 * m)) ≤
      84375 ^ (4 * m) * 2 ^ (31 * m) := by
    calc
      84375 ^ (4 * m) * countBelow (nonShrinking8m (4 * m)) (2 ^ (32 * m))
          ≤ 65536 ^ (4 * m) * 2 ^ (32 * m) := hdecay
      _ = (2 ^ m * 65536 ^ (4 * m)) * 2 ^ (31 * m) := by
          rw [show 32 * m = m + 31 * m by omega, pow_add]
          ring
      _ ≤ 84375 ^ (4 * m) * 2 ^ (31 * m) :=
          Nat.mul_le_mul_right _ hmul_pow
  exact Nat.le_of_mul_le_mul_left hprod (Nat.pow_pos (by decide))

/-- **Hausdorff Dimension `< 1` for Non-Shrinking `2`-Adic Collatz Points:**
    `dimH collatzNonShrinkingSet ≤ 31 / 32`. -/
theorem dimH_collatzNonShrinkingSet_le :
    dimH collatzNonShrinkingSet ≤ (31 / 32 : ENNReal) := by
  let : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have : BorelSpace ℤ_[2] := ⟨rfl⟩
  have hausdorff_le :
      MeasureTheory.Measure.hausdorffMeasure (31 / 32 : ℝ) collatzNonShrinkingSet ≤ 1 := by
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr => ?_
    have hex_m : ∃ m : ℕ, 1 ≤ m ∧ (1 / 2 : ENNReal) ^ (32 * m) ≤ r := by
      by_cases htop : r = ⊤
      · subst htop
        exact ⟨1, le_rfl, le_top⟩
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (1 / 2 : ℝ) < 1)
        let m := N + 1
        have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le N)
        refine ⟨m, hm1, ?_⟩
        have hpow_le : (1 / 2 : ℝ) ^ (32 * m) ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hle_real : (1 / 2 : ℝ) ^ (32 * m) ≤ r.toReal := le_trans hpow_le hN.le
        have h12 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
          rw [one_div (2 : ENNReal), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        calc
          (1 / 2 : ENNReal) ^ (32 * m) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (32 * m)) := by
              rw [ENNReal.ofReal_pow (by norm_num), ← h12]
          _ ≤ ENNReal.ofReal r.toReal := ENNReal.ofReal_le_ofReal hle_real
          _ = r := ENNReal.ofReal_toReal htop
    obtain ⟨m, _hm1, hm_r⟩ := hex_m
    let t : ℕ → Set ℤ_[2] := fun i =>
      if i < 2 ^ (32 * m) ∧ nonShrinking8m (4 * m) i = true then padicCylinder (32 * m) i else ∅
    have hcover : collatzNonShrinkingSet ⊆ ⋃ i, t i := by
      intro z hz
      refine Set.mem_iUnion.mpr ⟨(padicToTwoAdic z).approx (32 * m), ?_⟩
      have hbd : (padicToTwoAdic z).approx (32 * m) < 2 ^ (32 * m) :=
        (padicToTwoAdic z).bounded (32 * m)
      have hns : nonShrinking8m (4 * m) ((padicToTwoAdic z).approx (32 * m)) = true := by
        have h4m := hz (4 * m) (by omega)
        rwa [show 8 * (4 * m) = 32 * m by omega] at h4m
      have hcond : (padicToTwoAdic z).approx (32 * m) < 2 ^ (32 * m) ∧
          nonShrinking8m (4 * m) ((padicToTwoAdic z).approx (32 * m)) = true := ⟨hbd, hns⟩
      simp [t, hcond]
      rfl
    have hdiam : ∀ i, Metric.ediam (t i) ≤ r := by
      intro i
      dsimp [t]
      split_ifs
      · exact le_trans (ediam_padicCylinder_le (32 * m) i) hm_r
      · simp
    refine le_trans (iInf_le _ t) (le_trans (iInf_le _ hcover) (le_trans (iInf_le _ hdiam) ?_))
    have hfin_supp :
        (∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (31 / 32 : ℝ)) =
          ∑ i ∈ Finset.range (2 ^ (32 * m)),
            ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (31 / 32 : ℝ) := by
      refine tsum_eq_sum fun i hi => ?_
      have hnot : ¬ (i < 2 ^ (32 * m) ∧ nonShrinking8m (4 * m) i = true) := by
        intro h
        exact hi (Finset.mem_range.mpr h.1)
      have hti : t i = ∅ := by simp [t, hnot]
      simp [hti]
    rw [hfin_supp]
    have hrpow_eq : ((1 / 2 : ENNReal) ^ (32 * m)) ^ (31 / 32 : ℝ) = (1 / 2 : ENNReal) ^ (31 * m) := by
      calc
        ((1 / 2 : ENNReal) ^ (32 * m)) ^ (31 / 32 : ℝ)
            = ((1 / 2 : ENNReal) ^ ((32 * m : ℕ) : ℝ)) ^ (31 / 32 : ℝ) := by rw [ENNReal.rpow_natCast]
        _ = (1 / 2 : ENNReal) ^ (((32 * m : ℕ) : ℝ) * (31 / 32 : ℝ)) := by
            rw [← ENNReal.rpow_mul]
        _ = (1 / 2 : ENNReal) ^ ((31 * m : ℕ) : ℝ) := by
            congr 1
            push_cast
            ring
        _ = (1 / 2 : ENNReal) ^ (31 * m) := ENNReal.rpow_natCast _ _
    have hterm_le : ∀ i,
        (⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (31 / 32 : ℝ)) ≤
          if i ∈ (Finset.range (2 ^ (32 * m))).filter (fun j => nonShrinking8m (4 * m) j = true) then
            (1 / 2 : ENNReal) ^ (31 * m)
          else 0 := by
      intro i
      by_cases hi : i ∈ (Finset.range (2 ^ (32 * m))).filter (fun j => nonShrinking8m (4 * m) j = true)
      · simp only [hi, ↓reduceIte]
        refine iSup_le fun _ => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        have hti : t i = padicCylinder (32 * m) i := by simp [t, hi]
        rw [hti]
        calc
          Metric.ediam (padicCylinder (32 * m) i) ^ (31 / 32 : ℝ)
              ≤ ((1 / 2 : ENNReal) ^ (32 * m)) ^ (31 / 32 : ℝ) :=
            ENNReal.rpow_le_rpow (ediam_padicCylinder_le (32 * m) i) (by norm_num)
          _ = (1 / 2 : ENNReal) ^ (31 * m) := hrpow_eq
      · simp only [hi, ↓reduceIte]
        have hti : t i = ∅ := by
          dsimp [t]
          split_ifs with hcond
          · exfalso
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcond.1, hcond.2⟩)
          · rfl
        simp [hti]
    have hsum_filt :
        (∑ i ∈ Finset.range (2 ^ (32 * m)),
          (if i ∈ (Finset.range (2 ^ (32 * m))).filter (fun j => nonShrinking8m (4 * m) j = true)
            then (1 / 2 : ENNReal) ^ (31 * m) else 0)) =
        ((Finset.range (2 ^ (32 * m))).filter (fun j => nonShrinking8m (4 * m) j = true)).card *
          (1 / 2 : ENNReal) ^ (31 * m) := by
      rw [← Finset.sum_filter]
      have hfilt :
          (Finset.range (2 ^ (32 * m))).filter
            (fun j => j ∈ (Finset.range (2 ^ (32 * m))).filter (fun k => nonShrinking8m (4 * m) k = true)) =
          (Finset.range (2 ^ (32 * m))).filter (fun j => nonShrinking8m (4 * m) j = true) := by
        ext j
        simp [Finset.mem_filter]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ i ∈ Finset.range (2 ^ (32 * m)),
          ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (31 / 32 : ℝ))
          ≤ ∑ i ∈ Finset.range (2 ^ (32 * m)),
              (if i ∈ (Finset.range (2 ^ (32 * m))).filter (fun j => nonShrinking8m (4 * m) j = true)
                then (1 / 2 : ENNReal) ^ (31 * m) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
      _ = ((Finset.range (2 ^ (32 * m))).filter (fun j => nonShrinking8m (4 * m) j = true)).card *
            (1 / 2 : ENNReal) ^ (31 * m) := hsum_filt
      _ = (countBelow (nonShrinking8m (4 * m)) (2 ^ (32 * m)) : ENNReal) *
            (1 / 2 : ENNReal) ^ (31 * m) := by
            rw [← countBelow_eq_finset_card]
      _ ≤ ((2 ^ (31 * m) : ℕ) : ENNReal) * (1 / 2 : ENNReal) ^ (31 * m) := by
            gcongr
            exact countBelow_nonShrinking_32m_le m
      _ = (2 : ENNReal) ^ (31 * m) * (1 / 2 : ENNReal) ^ (31 * m) := by push_cast; rfl
      _ = ((2 : ENNReal) * (1 / 2 : ENNReal)) ^ (31 * m) := (mul_pow _ _ _).symm
      _ = 1 := by simp [ENNReal.mul_inv_cancel]
  let d : NNReal := (31 / 32 : NNReal)
  have hd_real : (d : ℝ) = 31 / 32 := by dsimp [d]
  have hne : MeasureTheory.Measure.hausdorffMeasure (d : ℝ) collatzNonShrinkingSet ≠ ⊤ := by
    rw [hd_real]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hausdorff_le
  have hdim := dimH_le_of_hausdorffMeasure_ne_top hne
  have hd_en : (d : ENNReal) = (31 / 32 : ENNReal) := by
    dsimp [d]
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rwa [hd_en] at hdim

theorem dimH_collatzNonShrinkingSet_lt_one :
    dimH collatzNonShrinkingSet < 1 := by
  have hlt_nn : (31 / 32 : NNReal) < 1 := by norm_num
  have hlt_en : ((31 / 32 : NNReal) : ENNReal) < ((1 : NNReal) : ENNReal) :=
    ENNReal.coe_lt_coe.mpr hlt_nn
  have hd_en : ((31 / 32 : NNReal) : ENNReal) = (31 / 32 : ENNReal) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [hd_en, ENNReal.coe_one] at hlt_en
  exact lt_of_le_of_lt dimH_collatzNonShrinkingSet_le hlt_en

end HausdorffDimension

section DimensionalBarrier

/-- Inside `ℤ_[2]`, the natural numbers `ℕ` have Hausdorff dimension `0` because `ℕ` is countable. -/
theorem dimH_natRange_eq_zero :
    dimH (Set.range ((↑) : ℕ → ℤ_[2])) = 0 :=
  dimH_countable (Set.countable_range _)

/-- **Formal Fractal-Dimension Barrier:** `collatzNonShrinkingSet` has Hausdorff dimension `< 1`
    and `ℕ ⊂ ℤ_[2]` has Hausdorff dimension `0`, yet having Hausdorff dimension `0` cannot alone
    prevent a subset from intersecting `ℕ` (witness `{1} ⊂ ℤ_[2]`). -/
theorem fractal_dimension_barrier :
    dimH collatzNonShrinkingSet < 1 ∧
      dimH (Set.range ((↑) : ℕ → ℤ_[2])) = 0 ∧
      ∃ S : Set ℤ_[2], dimH S = 0 ∧ (Set.range ((↑) : ℕ → ℤ_[2]) ∩ S).Nonempty := by
  refine ⟨dimH_collatzNonShrinkingSet_lt_one, dimH_natRange_eq_zero, {(1 : ℤ_[2])},
    dimH_countable (Set.countable_singleton _), ?_⟩
  exact ⟨1, ⟨1, Nat.cast_one⟩, Set.mem_singleton _⟩

end DimensionalBarrier

end

end PerfectoidBridge
