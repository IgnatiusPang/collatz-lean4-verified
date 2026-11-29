/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.MahlerTwoAdicItinerary
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wall 6, Phase 71: the `(3/2)^W` class count and a density bound for `Z`-numbers

`MahlerTwoAdicItinerary` bounds the number of classes of `⌊ξ⌋` mod `2 ^ W` met by survivors of
horizon `W + 1` by `Nat.fib (W + 2)`. This file replaces the growth rate `1.618…` by `3/2`.

**Mechanism.** For a fixed parity word of the integer parts, the reachable fractional parts
form an interval `[0, c)`. An even letter sends the cap `c` to `min (3c/2) (1/2)`; an odd letter
needs `c > 1/3` and sends it to `(3c - 1)/2`. The linear potential `1 + 6 c ((3/2)^W - 1)`
dominates the number of surviving words of length `W` started from cap `c`
(`horizon_classes_card_le`), by induction on `W`. No measure theory is used.

**Side A (slope `3/2`).**

* `horizon_classes_card_le`, `horizon_classes_card_nat`: over any ordered field with a floor,
  integer parts of survivors of horizon `W + 1`, pairwise incongruent mod `2 ^ W`, number at
  most `3 (3/2)^W - 2`; in `ℕ`: `card * 2 ^ W + 2 ^ (W + 1) ≤ 3 ^ (W + 1)`.
* `zHorizon_floor_classes_card_le_three_halves`, `zHorizon_floors_below_ncard`: the rational
  forms, for `ZHorizon`.
* `zNumber_eq_of_floor_eq`: a real `Z`-number is determined by its integer part.
* `zNumbers_below_two_pow`, `zNumbers_below_lt_rpow`: the `Z`-numbers below `2 ^ W` form a finite
  set of at most `3 (3/2)^W - 2` elements; below `X ≥ 1` there are fewer than
  `(9/2) X ^ (log₂ (3/2))` (exponent `0.585…`).

**Side B (slope `5/2`).** `fiveHalves_breaks_three_halves_count`: for `5/2` all `2 ^ W` classes
survive, and the bound fails at `W = 4` (`16 > 13.1875`).

**Scope.** This is a density bound. It does not decide whether `Z`-numbers exist: the set in
`zNumbers_below_two_pow` may be empty (Mahler's conjecture says it is), and by barrier `B-41` no
class count at a fixed horizon can exclude large survivors. The lab finds the true count is about
`1.55 (3/2)^W`, so the leading constant `3` is not sharp.

Lab: `simulations/discovery/mahler_32_count_lab.py`.
-/

namespace CollatzSynthesis

/-! ## The window condition over an ordered field -/

section Generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The first `N` window conditions `Int.fract ((3/2)^k * x) < 1/2`, over an ordered field. -/
def HorizonIn (N : ℕ) (x : K) : Prop :=
  ∀ k < N, Int.fract ((3 / 2 : K) ^ k * x) < 1 / 2

omit [IsStrictOrderedRing K] in
theorem HorizonIn.mono {N M : ℕ} {x : K} (h : HorizonIn M x) (hNM : N ≤ M) : HorizonIn N x :=
  fun k hk => h k (lt_of_lt_of_le hk hNM)

omit [IsStrictOrderedRing K] in
theorem HorizonIn.shift {N : ℕ} {x : K} (h : HorizonIn (N + 1) x) : HorizonIn N (3 / 2 * x) := by
  intro k hk
  have := h (k + 1) (by omega)
  rwa [pow_succ, mul_assoc] at this

/-- `mahler_step_core` over any ordered field with a floor. -/
theorem mahler_step_core_field (x : K) (h0 : Int.fract x < 1 / 2)
    (h1 : Int.fract (3 / 2 * x) < 1 / 2) :
    ⌊3 / 2 * x⌋ = mahlerStep ⌊x⌋ ∧
      (⌊x⌋ % 2 = 0 → Int.fract x < 1 / 3 ∧ Int.fract (3 / 2 * x) = 3 / 2 * Int.fract x) ∧
      (⌊x⌋ % 2 = 1 →
        1 / 3 ≤ Int.fract x ∧ Int.fract (3 / 2 * x) = 3 / 2 * Int.fract x - 1 / 2) := by
  unfold Int.fract at h0 h1 ⊢
  have hlo : (⌊x⌋ : K) ≤ x := Int.floor_le x
  rcases Int.emod_two_eq_zero_or_one ⌊x⌋ with he | ho
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, ⌊x⌋ = 2 * q := ⟨⌊x⌋ / 2, by omega⟩
    have hgq : (⌊x⌋ : K) = 2 * q := by exact_mod_cast congrArg (Int.cast (R := K)) hq
    have hfl : ⌊3 / 2 * x⌋ = 3 * q := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hms : mahlerStep ⌊x⌋ = 3 * q := by
      rw [hq]
      unfold mahlerStep
      omega
    rw [hfl] at h1 ⊢
    push_cast at h1 ⊢
    refine ⟨hms.symm, fun _ => ⟨by linarith, by linarith⟩, fun h => ?_⟩
    omega
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, ⌊x⌋ = 2 * q + 1 := ⟨⌊x⌋ / 2, by omega⟩
    have hgq : (⌊x⌋ : K) = 2 * q + 1 := by exact_mod_cast congrArg (Int.cast (R := K)) hq
    have hms : mahlerStep ⌊x⌋ = 3 * q + 2 := by
      rw [hq]
      unfold mahlerStep
      omega
    by_cases hc : x - ⌊x⌋ < 1 / 3
    · exfalso
      have hfl : ⌊3 / 2 * x⌋ = 3 * q + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hfl] at h1
      push_cast at h1
      linarith
    · have hc' : 1 / 3 ≤ x - ⌊x⌋ := not_lt.mp hc
      have hfl : ⌊3 / 2 * x⌋ = 3 * q + 2 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hfl]
      push_cast
      refine ⟨hms.symm, fun h => ?_, fun _ => ⟨hc', by linarith⟩⟩
      omega

omit [IsStrictOrderedRing K] in
private theorem core_at_zero {W : ℕ} {x : K} (h : HorizonIn (W + 2) x) :
    Int.fract x < 1 / 2 ∧ Int.fract (3 / 2 * x) < 1 / 2 := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  rw [pow_zero, one_mul] at h0
  rw [pow_one] at h1
  exact ⟨h0, h1⟩

/-- The itinerary law over an ordered field: the integer parts inside the horizon are the
`mahlerStep` orbit of `⌊x⌋`. -/
theorem horizonIn_floor_eq_iter (N : ℕ) (x : K) (h : HorizonIn N x) (k : ℕ) (hk : k < N) :
    ⌊(3 / 2 : K) ^ k * x⌋ = mahlerIter k ⌊x⌋ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mahlerIter_succ, ← ih (by omega)]
    have h0 := h k (by omega)
    have h1 := h (k + 1) (by omega)
    have e : (3 / 2 : K) ^ (k + 1) * x = 3 / 2 * ((3 / 2 : K) ^ k * x) := by ring
    rw [e] at h1 ⊢
    exact (mahler_step_core_field _ h0 h1).1

/-! ## Counting classes mod `2 ^ W` -/

private theorem sep_step' {W : ℕ} {a b : ℤ} (hpar : a % 2 = b % 2)
    (hdiv : (2 ^ W : ℤ) ∣ mahlerStep a - mahlerStep b) : (2 ^ (W + 1) : ℤ) ∣ a - b := by
  have h2 : (2 ^ (W + 1) : ℤ) ∣ 3 * (a - b) := by
    have e : 3 * (a - b) = 2 * (mahlerStep a - mahlerStep b) := by
      have := two_mul_mahlerStep a
      have := two_mul_mahlerStep b
      omega
    rw [e, pow_succ']
    exact mul_dvd_mul_left 2 hdiv
  have hc : IsCoprime (2 ^ (W + 1) : ℤ) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
  exact hc.dvd_of_dvd_mul_left h2

private theorem card_image_step' (W : ℕ) (e : ℤ) (S : Finset ℤ) (hpar : ∀ a ∈ S, a % 2 = e)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, (2 ^ (W + 1) : ℤ) ∣ a - b → a = b) :
    (S.image mahlerStep).card = S.card ∧
      ∀ a ∈ S.image mahlerStep, ∀ b ∈ S.image mahlerStep, (2 ^ W : ℤ) ∣ a - b → a = b := by
  refine ⟨Finset.card_image_of_injOn ?_, ?_⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    exact hsep a ha' b hb' (sep_step' (by rw [hpar a ha', hpar b hb']) (by simp [hab]))
  · intro a ha b hb hd
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [hsep a' ha' b' hb' (sep_step' (by rw [hpar a' ha', hpar b' hb']) hd)]

private theorem card_split' (S : Finset ℤ) :
    S.card = (S.filter fun a => a % 2 = 0).card + (S.filter fun a => a % 2 = 1).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases Int.emod_two_eq_zero_or_one a with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (h | h) <;> exact h.1
  · rw [Finset.disjoint_filter]
    intro a _ h0 h1
    omega

/-- **Counting lemma with a cap.** Let `S` be a set of integers, pairwise incongruent mod
`2 ^ W`, each the integer part of a survivor of horizon `W + 1` whose fractional part is below
`c`, where `0 ≤ c ≤ 1/2`. Then `S` has at most `1 + 6 c ((3/2)^W - 1)` elements. -/
theorem horizon_classes_card_le : ∀ (W : ℕ) (c : K), 0 ≤ c → c ≤ 1 / 2 → ∀ S : Finset ℤ,
    (∀ a ∈ S, ∀ b ∈ S, (2 ^ W : ℤ) ∣ a - b → a = b) →
    (∀ a ∈ S, ∃ x : K, HorizonIn (W + 1) x ∧ ⌊x⌋ = a ∧ Int.fract x < c) →
      (S.card : K) ≤ 1 + 6 * c * ((3 / 2) ^ W - 1)
  | 0, c, _, _, S, hsep, _ => by
    have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => hsep a ha b hb (by simp)
    have h2 : (S.card : K) ≤ 1 := by exact_mod_cast h1
    simpa using h2
  | W + 1, c, hc0, hc1, S, hsep, hsurv => by
    have hpow : (3 / 2 : K) ^ (W + 1) = 3 / 2 * (3 / 2) ^ W := by rw [pow_succ]; ring
    have even_bound : ∀ c' : K, 0 ≤ c' → c' ≤ 1 / 2 →
        (∀ f : K, f < c → f < 1 / 3 → 3 / 2 * f < c') →
        ((S.filter fun a => a % 2 = 0).card : K) ≤ 1 + 6 * c' * ((3 / 2) ^ W - 1) := by
      intro c' h0 h1 hf
      obtain ⟨hcard, hsep'⟩ := card_image_step' W 0 (S.filter fun a => a % 2 = 0)
        (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha b hb => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      rw [← hcard]
      refine horizon_classes_card_le W c' h0 h1 _ hsep' fun a ha => ?_
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ha'S, hpar⟩ := Finset.mem_filter.mp ha'
      obtain ⟨x, hx, hxa, hfx⟩ := hsurv a' ha'S
      obtain ⟨hf0, hf1⟩ := core_at_zero hx
      obtain ⟨hfl, hev, _⟩ := mahler_step_core_field x hf0 hf1
      obtain ⟨hlt, hfr⟩ := hev (by rw [hxa]; exact hpar)
      exact ⟨3 / 2 * x, hx.shift, by rw [hfl, hxa], by rw [hfr]; exact hf _ hfx hlt⟩
    have odd_bound : 1 / 3 < c →
        ((S.filter fun a => a % 2 = 1).card : K) ≤ 1 + 6 * ((3 * c - 1) / 2) * ((3 / 2) ^ W - 1) := by
      intro hc
      obtain ⟨hcard, hsep'⟩ := card_image_step' W 1 (S.filter fun a => a % 2 = 1)
        (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha b hb => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      rw [← hcard]
      refine horizon_classes_card_le W ((3 * c - 1) / 2) (by linarith) (by linarith) _ hsep'
        fun a ha => ?_
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨ha'S, hpar⟩ := Finset.mem_filter.mp ha'
      obtain ⟨x, hx, hxa, hfx⟩ := hsurv a' ha'S
      obtain ⟨hf0, hf1⟩ := core_at_zero hx
      obtain ⟨hfl, _, hod⟩ := mahler_step_core_field x hf0 hf1
      obtain ⟨_, hfr⟩ := hod (by rw [hxa]; exact hpar)
      exact ⟨3 / 2 * x, hx.shift, by rw [hfl, hxa], by rw [hfr]; linarith⟩
    have odd_empty : c ≤ 1 / 3 → ((S.filter fun a => a % 2 = 1).card : K) = 0 := by
      intro hc
      have : S.filter (fun a => a % 2 = 1) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun a ha hpar => ?_
        obtain ⟨x, hx, hxa, hfx⟩ := hsurv a ha
        obtain ⟨hf0, hf1⟩ := core_at_zero hx
        obtain ⟨_, _, hod⟩ := mahler_step_core_field x hf0 hf1
        obtain ⟨hge, _⟩ := hod (by rw [hxa]; exact hpar)
        linarith
      rw [this]
      simp
    have hsplit : (S.card : K) = ((S.filter fun a => a % 2 = 0).card : K)
        + ((S.filter fun a => a % 2 = 1).card : K) := by exact_mod_cast card_split' S
    rw [hsplit, hpow]
    rcases le_or_gt c (1 / 3) with hle | hgt
    · have h0 := even_bound (3 / 2 * c) (by linarith) (by linarith) (fun f hf _ => by linarith)
      have h1 := odd_empty hle
      linarith
    · have h0 := even_bound (1 / 2) (by norm_num) le_rfl (fun f _ hlt => by linarith)
      have h1 := odd_bound hgt
      linarith

/-- **Class bound, all `W`, in `ℕ`.** Integer parts of survivors of horizon `W + 1`, pairwise
incongruent mod `2 ^ W`, number at most `3 (3/2)^W - 2`. -/
theorem horizon_classes_card_nat (W : ℕ) (S : Finset ℤ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, (2 ^ W : ℤ) ∣ a - b → a = b)
    (hsurv : ∀ a ∈ S, ∃ x : K, HorizonIn (W + 1) x ∧ ⌊x⌋ = a) :
    S.card * 2 ^ W + 2 ^ (W + 1) ≤ 3 ^ (W + 1) := by
  have h := horizon_classes_card_le (K := K) W (1 / 2) (by norm_num) le_rfl S hsep (fun a ha => by
    obtain ⟨x, hx, hfl⟩ := hsurv a ha
    have h0 := hx 0 (by omega)
    rw [pow_zero, one_mul] at h0
    exact ⟨x, hx, hfl, h0⟩)
  have e : (3 / 2 : K) ^ W * 2 ^ W = 3 ^ W := by
    rw [← mul_pow]
    norm_num
  have hpos : (0 : K) < 2 ^ W := by positivity
  have h2 : (S.card : K) * 2 ^ W + 2 ^ (W + 1) ≤ 3 ^ (W + 1) := by
    have h3 := mul_le_mul_of_nonneg_right h hpos.le
    rw [pow_succ, pow_succ]
    linarith
  exact_mod_cast h2

end Generic

/-! ## Rational forms -/

theorem zHorizon_iff_horizonIn (N : ℕ) (ξ : ℚ) : ZHorizon N ξ ↔ HorizonIn N ξ := Iff.rfl

theorem zHorizonReal_iff_horizonIn (N : ℕ) (ξ : ℝ) : ZHorizonReal N ξ ↔ HorizonIn N ξ := Iff.rfl

/-- **Class bound for `ZHorizon`, all `W`.** Sharpens `zHorizon_floor_classes_card_le_fib`
from growth `1.618…` to `3/2`. -/
theorem zHorizon_floor_classes_card_le_three_halves (W : ℕ) (S : Finset ℤ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, (2 ^ W : ℤ) ∣ a - b → a = b)
    (hsurv : ∀ a ∈ S, ∃ ξ : ℚ, ZHorizon (W + 1) ξ ∧ ⌊ξ⌋ = a) :
    S.card * 2 ^ W + 2 ^ (W + 1) ≤ 3 ^ (W + 1) :=
  horizon_classes_card_nat (K := ℚ) W S hsep hsurv

private theorem eq_of_dvd_sub_of_bounds {W : ℕ} {a b : ℤ} (ha0 : 0 ≤ a) (ha : a < 2 ^ W)
    (hb0 : 0 ≤ b) (hb : b < 2 ^ W) (hd : (2 ^ W : ℤ) ∣ a - b) : a = b := by
  have h1 : a % 2 ^ W = b % 2 ^ W :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  rwa [Int.emod_eq_of_lt ha0 ha, Int.emod_eq_of_lt hb0 hb] at h1

/-- **Integer parts below `2 ^ W`.** Among `0, …, 2 ^ W - 1`, at most `3 (3/2)^W - 2` are the
integer part of a survivor of horizon `W + 1`. -/
theorem zHorizon_floors_below_ncard (W : ℕ) :
    Set.ncard {g : ℤ | 0 ≤ g ∧ g < 2 ^ W ∧ ∃ ξ : ℚ, ZHorizon (W + 1) ξ ∧ ⌊ξ⌋ = g} * 2 ^ W
      + 2 ^ (W + 1) ≤ 3 ^ (W + 1) := by
  set R : Set ℤ := {g : ℤ | 0 ≤ g ∧ g < 2 ^ W ∧ ∃ ξ : ℚ, ZHorizon (W + 1) ξ ∧ ⌊ξ⌋ = g} with hR
  have hfin : R.Finite :=
    (Finset.finite_toSet (Finset.Ico (0 : ℤ) (2 ^ W))).subset fun g hg =>
      Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hg.1, hg.2.1⟩)
  have hmem : ∀ g ∈ hfin.toFinset, g ∈ R := fun g hg => (Set.Finite.mem_toFinset hfin).mp hg
  rw [Set.ncard_eq_toFinset_card R hfin]
  refine zHorizon_floor_classes_card_le_three_halves W _ ?_ fun a ha => (hmem a ha).2.2
  intro a ha b hb hd
  exact eq_of_dvd_sub_of_bounds (hmem a ha).1 (hmem a ha).2.1 (hmem b hb).1 (hmem b hb).2.1 hd

/-! ## Real `Z`-numbers -/

/-- Two reals that meet every window condition and share an integer part are equal. -/
theorem eq_of_all_horizons_of_floor_eq (ξ η : ℝ) (hξ : ∀ N, ZHorizonReal N ξ)
    (hη : ∀ N, ZHorizonReal N η) (hfl : ⌊ξ⌋ = ⌊η⌋) : ξ = η := by
  by_contra hne
  have hd : 0 < |ξ - η| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (2 * |ξ - η|)) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := horizonIn_floor_eq_iter (k + 1) ξ (hξ (k + 1)) k (by omega)
  have h2 := horizonIn_floor_eq_iter (k + 1) η (hη (k + 1)) k (by omega)
  have hsame : ⌊(3 / 2 : ℝ) ^ k * ξ⌋ = ⌊(3 / 2 : ℝ) ^ k * η⌋ := by rw [h1, h2, hfl]
  have hf1 := hξ (k + 1) k (by omega)
  have hf2 := hη (k + 1) k (by omega)
  have a1 := Int.floor_le ((3 / 2 : ℝ) ^ k * ξ)
  have a2 := Int.floor_le ((3 / 2 : ℝ) ^ k * η)
  unfold Int.fract at hf1 hf2
  rw [hsame] at hf1 a1
  have hab : |(3 / 2 : ℝ) ^ k * ξ - (3 / 2 : ℝ) ^ k * η| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 / 2) ^ k)] at hab
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

/-- **A `Z`-number is determined by its integer part.** -/
theorem zNumber_eq_of_floor_eq {ξ η : ℝ} (hξ : IsZNumber ξ) (hη : IsZNumber η)
    (hfl : ⌊ξ⌋ = ⌊η⌋) : ξ = η :=
  eq_of_all_horizons_of_floor_eq ξ η hξ.zHorizonReal hη.zHorizonReal hfl

/-- Any finite set of `Z`-numbers below `2 ^ W` has at most `3 (3/2)^W - 2` elements. -/
theorem zNumber_finset_card (W : ℕ) (T : Finset ℝ) (hT : ∀ ξ ∈ T, IsZNumber ξ ∧ ξ < 2 ^ W) :
    T.card * 2 ^ W + 2 ^ (W + 1) ≤ 3 ^ (W + 1) := by
  have hinj : Set.InjOn (fun ξ : ℝ => ⌊ξ⌋) (T : Set ℝ) := fun a ha b hb hab =>
    zNumber_eq_of_floor_eq (hT a (Finset.mem_coe.mp ha)).1 (hT b (Finset.mem_coe.mp hb)).1 hab
  have bnd : ∀ ζ ∈ T, 0 ≤ ⌊ζ⌋ ∧ ⌊ζ⌋ < 2 ^ W := fun ζ hζ =>
    ⟨Int.floor_nonneg.mpr (hT ζ hζ).1.1.le, Int.floor_lt.mpr (by exact_mod_cast (hT ζ hζ).2)⟩
  rw [← Finset.card_image_of_injOn hinj]
  refine horizon_classes_card_nat (K := ℝ) W _ ?_ ?_
  · intro a ha b hb hd
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hb
    exact eq_of_dvd_sub_of_bounds (bnd ξ hξ).1 (bnd ξ hξ).2 (bnd η hη).1 (bnd η hη).2 hd
  · intro a ha
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨ξ, fun k _ => (hT ξ hξ).1.2 k, rfl⟩

/-- **Density bound, dyadic form.** The `Z`-numbers below `2 ^ W` form a finite set with at most
`3 (3/2)^W - 2` elements. (The set may be empty; see the module docstring.) -/
theorem zNumbers_below_two_pow (W : ℕ) :
    {ξ : ℝ | IsZNumber ξ ∧ ξ < 2 ^ W}.Finite ∧
      {ξ : ℝ | IsZNumber ξ ∧ ξ < 2 ^ W}.ncard * 2 ^ W + 2 ^ (W + 1) ≤ 3 ^ (W + 1) := by
  set Z : Set ℝ := {ξ : ℝ | IsZNumber ξ ∧ ξ < 2 ^ W} with hZ
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ :=
      Set.Infinite.exists_subset_card_eq (s := Z) hinf (3 ^ (W + 1) + 1)
    have h := zNumber_finset_card W T fun ξ hξ => hTsub (Finset.mem_coe.mpr hξ)
    rw [hTcard] at h
    have h1 := Nat.le_mul_of_pos_right (3 ^ (W + 1) + 1) (Nat.two_pow_pos W)
    exact Nat.not_succ_le_self _ (le_trans h1 (Nat.le_of_add_right_le h))
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact zNumber_finset_card W _ fun ξ hξ => (Set.Finite.mem_toFinset hfin).mp hξ

/-- **Density bound, power form.** For `X ≥ 1` there are fewer than `(9/2) X ^ (log₂ (3/2))`
`Z`-numbers below `X`. The exponent is `0.585…`. -/
theorem zNumbers_below_lt_rpow (X : ℝ) (hX : 1 ≤ X) :
    ({ξ : ℝ | IsZNumber ξ ∧ ξ < X}.ncard : ℝ) < 9 / 2 * X ^ Real.logb 2 (3 / 2) := by
  obtain ⟨n, _, hn2⟩ := exists_nat_pow_near hX (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hfin, hcard⟩ := zNumbers_below_two_pow (n + 1)
  have hsub : {ξ : ℝ | IsZNumber ξ ∧ ξ < X} ⊆ {ξ : ℝ | IsZNumber ξ ∧ ξ < 2 ^ (n + 1)} :=
    fun ξ h => ⟨h.1, lt_trans h.2 hn2⟩
  have hle := Set.ncard_le_ncard hsub hfin
  have hα : 0 < Real.logb 2 (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have h2α : (2 : ℝ) ^ Real.logb 2 (3 / 2) = 3 / 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hW : ((2 : ℝ) ^ (n + 1)) ^ Real.logb 2 (3 / 2) = (3 / 2) ^ (n + 1) := by
    rw [← Real.rpow_pow_comm (by norm_num), h2α]
  have hn1 : (2 : ℝ) ^ (n + 1) ≤ 2 * X := by
    rw [pow_succ]
    linarith
  have hmono : ((2 : ℝ) ^ (n + 1)) ^ Real.logb 2 (3 / 2) ≤ (2 * X) ^ Real.logb 2 (3 / 2) :=
    Real.rpow_le_rpow (by positivity) hn1 hα.le
  rw [Real.mul_rpow (by norm_num) (by linarith), h2α, hW] at hmono
  have hc : ({ξ : ℝ | IsZNumber ξ ∧ ξ < 2 ^ (n + 1)}.ncard : ℝ) * 2 ^ (n + 1) + 2 ^ (n + 1 + 1)
      ≤ 3 ^ (n + 1 + 1) := by exact_mod_cast hcard
  have e : (3 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 3 ^ (n + 1) := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have hM : ({ξ : ℝ | IsZNumber ξ ∧ ξ < 2 ^ (n + 1)}.ncard : ℝ) + 2 ≤ 3 * (3 / 2) ^ (n + 1) := by
    by_contra hcon
    have h3 := mul_lt_mul_of_pos_right (not_le.mp hcon) hp
    rw [pow_succ (3 : ℝ) (n + 1), pow_succ (2 : ℝ) (n + 1)] at hc
    linarith
  have hle' : ({ξ : ℝ | IsZNumber ξ ∧ ξ < X}.ncard : ℝ)
      ≤ ({ξ : ℝ | IsZNumber ξ ∧ ξ < 2 ^ (n + 1)}.ncard : ℝ) := by exact_mod_cast hle
  linarith

/-! ## Side B: slope `5/2` -/

/-- **Side B.** The `3 (3/2)^W - 2` class bound, true for slope `3/2` at every `W`, is false for
slope `5/2` at `W = 4`: all `16` classes survive and `16 * 16 + 32 > 243`. -/
theorem fiveHalves_breaks_three_halves_count :
    ¬ ∀ S : Finset ℤ, (∀ a ∈ S, ∀ b ∈ S, (2 ^ 4 : ℤ) ∣ a - b → a = b) →
      (∀ a ∈ S, ∃ ξ : ℚ, SlopeHorizon (5 / 2) 5 ξ ∧ ⌊ξ⌋ = a) →
        S.card * 2 ^ 4 + 2 ^ (4 + 1) ≤ 3 ^ (4 + 1) := by
  intro hall
  obtain ⟨S, hsep, hsurv, hcard⟩ := fiveHalves_classes_card 4 5
  have := hall S hsep hsurv
  rw [hcard] at this
  revert this
  decide

/-! ## Non-vacuity above `2^27` -/

/-- The hypotheses of the class bound are met above `2^27`: `2^28` survives horizon `29`. -/
example : ∃ S : Finset ℤ, (∀ a ∈ S, (2 : ℤ) ^ 27 < a) ∧
    (∀ a ∈ S, ∀ b ∈ S, (2 ^ 28 : ℤ) ∣ a - b → a = b) ∧
    (∀ a ∈ S, ∃ ξ : ℚ, ZHorizon (28 + 1) ξ ∧ ⌊ξ⌋ = a) ∧ S.card = 1 := by
  refine ⟨{2 ^ 28}, ?_, ?_, ?_, by simp⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    norm_num
  · intro a ha b hb _
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    refine ⟨(2 : ℚ) ^ 28, (two_pow_horizon_exact 28).1, ?_⟩
    rw [Int.floor_eq_iff]
    constructor <;> norm_num

/-- The bound is attained at `W = 0` (one class, `1 * 1 + 2 = 3`), and at `W = 2` the three
classes `0, 1, 2 (mod 4)` of `MahlerTwoAdicItinerary` sit below it (`3 * 4 + 8 ≤ 27`). -/
example : (1 : ℕ) * 2 ^ 0 + 2 ^ (0 + 1) = 3 ^ (0 + 1) ∧ 3 * 2 ^ 2 + 2 ^ (2 + 1) ≤ 3 ^ (2 + 1) := by
  decide

end CollatzSynthesis

#print axioms CollatzSynthesis.mahler_step_core_field
#print axioms CollatzSynthesis.horizonIn_floor_eq_iter
#print axioms CollatzSynthesis.horizon_classes_card_le
#print axioms CollatzSynthesis.horizon_classes_card_nat
#print axioms CollatzSynthesis.zHorizon_floor_classes_card_le_three_halves
#print axioms CollatzSynthesis.zHorizon_floors_below_ncard
#print axioms CollatzSynthesis.eq_of_all_horizons_of_floor_eq
#print axioms CollatzSynthesis.zNumber_eq_of_floor_eq
#print axioms CollatzSynthesis.zNumber_finset_card
#print axioms CollatzSynthesis.zNumbers_below_two_pow
#print axioms CollatzSynthesis.zNumbers_below_lt_rpow
#print axioms CollatzSynthesis.fiveHalves_breaks_three_halves_count
