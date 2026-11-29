import CollatzSynthesis.MahlerFiniteHorizonBarrier

/-!
# Wall 6, Phase 70: the `2`-adic parity itinerary of Mahler's `Z`-number problem

Let `ξ` meet the first `N` window conditions `Int.fract ((3/2)^k * ξ) < 1/2` (`ZHorizon N ξ`) and
write `g_k = ⌊(3/2)^k * ξ⌋`. This file records what those finitely many conditions force on the
integer parts, generalising `zHorizon_three_floor_mod_four`.

**Scope.** Nothing here decides whether `Z`-numbers exist. Every statement is finite-horizon
information, and the last section proves that information of this kind cannot exclude large `ξ`.

**Side A (holds for slope `3/2`).**

* `zHorizon_floor_succ`, `zHorizon_floor_eq_iter`: the integer part follows the deterministic map
  `mahlerStep g = (3 g + g % 2) / 2` (Mahler's recursion), for every `k` inside the horizon.
* `zHorizon_fract_of_even`, `zHorizon_fract_of_odd`: the companion law for the fractional part.
* `zHorizon_no_consecutive_odd`: two consecutive odd integer parts never occur; `k = 0` is the
  class `3 (mod 4)` lemma (`zHorizon_floor_mod_four_ne_three`).
* `zHorizon_floor_classes_card_le_fib`, `zHorizon_residue_ncard_le_fib`: for every `W`, at most
  `Nat.fib (W + 2)` of the `2 ^ W` classes of `⌊ξ⌋` mod `2 ^ W` are met by survivors of horizon
  `W + 1` (or more). The lab finds the true count grows like `(3/2)^W`, so this bound (growth
  `1.618...`) is sharp only for `W ≤ 4`; the exact count is not formalised.
* `zHorizon_pair_compat`: a pairwise integer inequality between any two steps, and its
  kernel-checked consequence `no_zHorizon_26_of_one_le_of_lt_64`: no `ξ` with `1 ≤ ξ < 64` meets
  `26` conditions. This is a bounded-range fact (the reachable horizon grows with `log ξ`).

**Side B (the same statements fail for slope `5/2`).** `fiveHalves_every_floor_survives`: every
integer is the integer part of a survivor of every horizon, so no class mod `2 ^ W` is ever
pruned (`fiveHalves_classes_card`), class `3 (mod 4)` survives
(`fiveHalves_three_mod_four_survives`) and the Fibonacci bound is false
(`fiveHalves_fib_bound_fails`).

**Barrier.** `zHorizon_add_two_pow_mul`: the horizon-`N` condition is invariant under
`ξ ↦ ξ + 2^N * j`. Hence every class of `⌊ξ⌋` mod `2 ^ W` met at horizon `N` is met above every
bound (`zHorizon_class_unbounded`), and a class filter that holds for all large survivors holds
for all survivors (`no_twoAdic_class_filter_separates`): counting or weighing classes mod `2 ^ W`
at a fixed horizon cannot show that large survivors are absent.

Lab: `simulations/discovery/mahler_2adic_itinerary_lab.py`.
-/

namespace CollatzSynthesis

/-! ## The integer map -/

/-- Mahler's forced integer map: `3 g / 2` for even `g`, `(3 g + 1) / 2` for odd `g`. -/
def mahlerStep (g : ℤ) : ℤ := (3 * g + g % 2) / 2

/-- Iterates of `mahlerStep`. -/
def mahlerIter (k : ℕ) (g : ℤ) : ℤ := mahlerStep^[k] g

@[simp] theorem mahlerIter_zero (g : ℤ) : mahlerIter 0 g = g := rfl

theorem mahlerIter_succ (k : ℕ) (g : ℤ) : mahlerIter (k + 1) g = mahlerStep (mahlerIter k g) :=
  Function.iterate_succ_apply' _ _ _

theorem mahlerIter_succ' (k : ℕ) (g : ℤ) : mahlerIter (k + 1) g = mahlerIter k (mahlerStep g) :=
  Function.iterate_succ_apply _ _ _

theorem two_mul_mahlerStep (g : ℤ) : 2 * mahlerStep g = 3 * g + g % 2 := by
  unfold mahlerStep
  omega

/-! ## Side A: the transition law -/

/-- One step, for any rational `x`: if `x` and `(3/2) x` both have fractional part below `1/2`,
the integer part moves by `mahlerStep` and the fractional part by the matching affine branch. -/
theorem mahler_step_core (x : ℚ) (h0 : Int.fract x < 1 / 2) (h1 : Int.fract (3 / 2 * x) < 1 / 2) :
    ⌊3 / 2 * x⌋ = mahlerStep ⌊x⌋ ∧
      (⌊x⌋ % 2 = 0 → Int.fract x < 1 / 3 ∧ Int.fract (3 / 2 * x) = 3 / 2 * Int.fract x) ∧
      (⌊x⌋ % 2 = 1 →
        1 / 3 ≤ Int.fract x ∧ Int.fract (3 / 2 * x) = 3 / 2 * Int.fract x - 1 / 2) := by
  unfold Int.fract at h0 h1 ⊢
  have hlo : (⌊x⌋ : ℚ) ≤ x := Int.floor_le x
  rcases Int.emod_two_eq_zero_or_one ⌊x⌋ with he | ho
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, ⌊x⌋ = 2 * q := ⟨⌊x⌋ / 2, by omega⟩
    have hgq : (⌊x⌋ : ℚ) = 2 * q := by exact_mod_cast hq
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
    have hgq : (⌊x⌋ : ℚ) = 2 * q + 1 := by exact_mod_cast hq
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

private theorem pow_succ_mul (k : ℕ) (ξ : ℚ) :
    (3 / 2 : ℚ) ^ (k + 1) * ξ = 3 / 2 * ((3 / 2 : ℚ) ^ k * ξ) := by ring

/-- **Transition law.** Inside the horizon the integer part follows `mahlerStep`, for every `k`. -/
theorem zHorizon_floor_succ (k : ℕ) (ξ : ℚ) (h : ZHorizon (k + 2) ξ) :
    ⌊(3 / 2 : ℚ) ^ (k + 1) * ξ⌋ = mahlerStep ⌊(3 / 2 : ℚ) ^ k * ξ⌋ := by
  have h0 := h k (by omega)
  have h1 := h (k + 1) (by omega)
  rw [pow_succ_mul] at h1 ⊢
  exact (mahler_step_core _ h0 h1).1

/-- Fractional-part law at an even integer part: `f_k < 1/3` and `f_{k+1} = (3/2) f_k`. -/
theorem zHorizon_fract_of_even (k : ℕ) (ξ : ℚ) (h : ZHorizon (k + 2) ξ)
    (he : ⌊(3 / 2 : ℚ) ^ k * ξ⌋ % 2 = 0) :
    Int.fract ((3 / 2 : ℚ) ^ k * ξ) < 1 / 3 ∧
      Int.fract ((3 / 2 : ℚ) ^ (k + 1) * ξ) = 3 / 2 * Int.fract ((3 / 2 : ℚ) ^ k * ξ) := by
  have h0 := h k (by omega)
  have h1 := h (k + 1) (by omega)
  rw [pow_succ_mul] at h1 ⊢
  exact (mahler_step_core _ h0 h1).2.1 he

/-- Fractional-part law at an odd integer part: `f_k ≥ 1/3` and `f_{k+1} = (3/2) f_k - 1/2`
(so `f_{k+1} < 1/4`). -/
theorem zHorizon_fract_of_odd (k : ℕ) (ξ : ℚ) (h : ZHorizon (k + 2) ξ)
    (ho : ⌊(3 / 2 : ℚ) ^ k * ξ⌋ % 2 = 1) :
    1 / 3 ≤ Int.fract ((3 / 2 : ℚ) ^ k * ξ) ∧
      Int.fract ((3 / 2 : ℚ) ^ (k + 1) * ξ)
        = 3 / 2 * Int.fract ((3 / 2 : ℚ) ^ k * ξ) - 1 / 2 := by
  have h0 := h k (by omega)
  have h1 := h (k + 1) (by omega)
  rw [pow_succ_mul] at h1 ⊢
  exact (mahler_step_core _ h0 h1).2.2 ho

/-- **Itinerary law.** The whole integer-part sequence inside the horizon is the `mahlerStep`
orbit of `⌊ξ⌋`. -/
theorem zHorizon_floor_eq_iter (N : ℕ) (ξ : ℚ) (h : ZHorizon N ξ) (k : ℕ) (hk : k < N) :
    ⌊(3 / 2 : ℚ) ^ k * ξ⌋ = mahlerIter k ⌊ξ⌋ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mahlerIter_succ, ← ih (by omega)]
    exact zHorizon_floor_succ k ξ (h.mono (by omega))

/-- **No two consecutive odd integer parts**, at any position `k` with `k + 2` inside the
horizon. -/
theorem zHorizon_no_consecutive_odd (k : ℕ) (ξ : ℚ) (h : ZHorizon (k + 3) ξ) :
    ¬ (⌊(3 / 2 : ℚ) ^ k * ξ⌋ % 2 = 1 ∧ ⌊(3 / 2 : ℚ) ^ (k + 1) * ξ⌋ % 2 = 1) := by
  rintro ⟨ha, hb⟩
  have h0 := h k (by omega)
  have A := zHorizon_fract_of_odd k ξ (h.mono (by omega)) ha
  have B := zHorizon_fract_of_odd (k + 1) ξ h hb
  linarith [A.1, A.2, B.1]

/-- The same in terms of the integer orbit of `⌊ξ⌋`. -/
theorem zHorizon_iter_no_consecutive_odd (N : ℕ) (ξ : ℚ) (h : ZHorizon N ξ) (k : ℕ)
    (hk : k + 2 < N) : ¬ (mahlerIter k ⌊ξ⌋ % 2 = 1 ∧ mahlerIter (k + 1) ⌊ξ⌋ % 2 = 1) := by
  rw [← zHorizon_floor_eq_iter N ξ h k (by omega), ← zHorizon_floor_eq_iter N ξ h (k + 1) (by omega)]
  exact zHorizon_no_consecutive_odd k ξ (h.mono (by omega))

/-- The mod-`4` lemma of `MahlerFiniteHorizonBarrier` is the case `k = 0` of the itinerary law. -/
theorem zHorizon_floor_mod_four_ne_three (ξ : ℚ) (h : ZHorizon 3 ξ) : ⌊ξ⌋ % 4 ≠ 3 := by
  intro hmod
  have h2 := zHorizon_iter_no_consecutive_odd 3 ξ h 0 (by omega)
  rw [mahlerIter_succ, mahlerIter_zero] at h2
  apply h2
  have := two_mul_mahlerStep ⌊ξ⌋
  constructor <;> omega

/-! ## Side A: how many classes mod `2 ^ W` survive -/

/-- The parity word of the `mahlerStep` orbit of `g`, of length `W`, has no two consecutive odd
letters. -/
def NoOddPair (W : ℕ) (g : ℤ) : Prop :=
  ∀ k, k + 1 < W → ¬ (mahlerIter k g % 2 = 1 ∧ mahlerIter (k + 1) g % 2 = 1)

theorem zHorizon_noOddPair (W : ℕ) (ξ : ℚ) (h : ZHorizon (W + 1) ξ) : NoOddPair W ⌊ξ⌋ :=
  fun k hk => zHorizon_iter_no_consecutive_odd (W + 1) ξ h k (by omega)

theorem NoOddPair.step {W : ℕ} {g : ℤ} (h : NoOddPair (W + 1) g) : NoOddPair W (mahlerStep g) := by
  intro k hk
  have := h (k + 1) (by omega)
  rwa [mahlerIter_succ' k, mahlerIter_succ' (k + 1)] at this

/-- Two integers of the same parity whose images agree mod `2 ^ W` agree mod `2 ^ (W + 1)`. -/
private theorem sep_step {W : ℕ} {a b : ℤ} (hpar : a % 2 = b % 2)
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

private theorem card_image_step (W : ℕ) (e : ℤ) (S : Finset ℤ) (hpar : ∀ a ∈ S, a % 2 = e)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, (2 ^ (W + 1) : ℤ) ∣ a - b → a = b) :
    (S.image mahlerStep).card = S.card ∧
      ∀ a ∈ S.image mahlerStep, ∀ b ∈ S.image mahlerStep, (2 ^ W : ℤ) ∣ a - b → a = b := by
  refine ⟨Finset.card_image_of_injOn ?_, ?_⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    exact hsep a ha' b hb' (sep_step (by rw [hpar a ha', hpar b hb']) (by simp [hab]))
  · intro a ha b hb hd
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [hsep a' ha' b' hb' (sep_step (by rw [hpar a' ha', hpar b' hb']) hd)]

private theorem card_le_of_step (W : ℕ) (e : ℤ) (B : ℕ) (S : Finset ℤ)
    (hpar : ∀ a ∈ S, a % 2 = e)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, (2 ^ (W + 1) : ℤ) ∣ a - b → a = b)
    (hno : ∀ a ∈ S, NoOddPair W (mahlerStep a))
    (ih : ∀ T : Finset ℤ, (∀ a ∈ T, ∀ b ∈ T, (2 ^ W : ℤ) ∣ a - b → a = b) →
      (∀ a ∈ T, NoOddPair W a) → T.card ≤ B) : S.card ≤ B := by
  obtain ⟨hcard, hsep'⟩ := card_image_step W e S hpar hsep
  rw [← hcard]
  refine ih _ hsep' fun a ha => ?_
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  exact hno a' ha'

private theorem card_split (S : Finset ℤ) :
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

/-- **Counting lemma.** A set of integers, pairwise incongruent mod `2 ^ W`, whose `mahlerStep`
parity words of length `W` avoid two consecutive odd letters, has at most `Nat.fib (W + 2)`
elements. -/
theorem noOddPair_card_le_fib : ∀ (W : ℕ) (S : Finset ℤ),
    (∀ a ∈ S, ∀ b ∈ S, (2 ^ W : ℤ) ∣ a - b → a = b) → (∀ a ∈ S, NoOddPair W a) →
      S.card ≤ Nat.fib (W + 2)
  | 0, S, hsep, _ => by
    have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => hsep a ha b hb (by simp)
    simpa using h1
  | 1, S, hsep, _ => by
    have triv : ∀ T : Finset ℤ, ∀ a ∈ T, NoOddPair 0 a := fun _ _ _ k hk => by omega
    have part : ∀ e : ℤ, (S.filter fun a => a % 2 = e).card ≤ Nat.fib 2 := fun e =>
      card_le_of_step 0 e _ _ (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha b hb => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
        (fun a _ k hk => by omega) (fun T hT _ => noOddPair_card_le_fib 0 T hT (triv T))
    have h0 := part 0
    have h1 := part 1
    rw [card_split S]
    have e2 : Nat.fib 2 = 1 := by decide
    have e3 : Nat.fib (1 + 2) = 2 := by decide
    omega
  | W + 2, S, hsep, hno => by
    have h0 : (S.filter fun a => a % 2 = 0).card ≤ Nat.fib (W + 2 + 1) :=
      card_le_of_step (W + 1) 0 _ _ (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha b hb => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
        (fun a ha => (hno a (Finset.mem_filter.mp ha).1).step)
        (fun T hT hT' => noOddPair_card_le_fib (W + 1) T hT hT')
    have h1 : (S.filter fun a => a % 2 = 1).card ≤ Nat.fib (W + 2) := by
      set S1 := S.filter fun a => a % 2 = 1 with hS1
      have hpar1 : ∀ a ∈ S1, a % 2 = 1 := fun a ha => (Finset.mem_filter.mp ha).2
      have hsep1 : ∀ a ∈ S1, ∀ b ∈ S1, (2 ^ (W + 1 + 1) : ℤ) ∣ a - b → a = b :=
        fun a ha b hb => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      obtain ⟨hcard, hsepT⟩ := card_image_step (W + 1) 1 S1 hpar1 hsep1
      rw [← hcard]
      refine card_le_of_step W 0 _ _ ?_ hsepT ?_
        (fun T hT hT' => noOddPair_card_le_fib W T hT hT')
      · intro a ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        have hodd := hpar1 a' ha'
        have hn := hno a' (Finset.mem_filter.mp ha').1 0 (by omega)
        rw [mahlerIter_succ, mahlerIter_zero] at hn
        rcases Int.emod_two_eq_zero_or_one (mahlerStep a') with h | h
        · exact h
        · exact absurd ⟨hodd, h⟩ hn
      · intro a ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        exact (hno a' (Finset.mem_filter.mp ha').1).step.step
    rw [card_split S, show W + 2 + 2 = (W + 2) + 2 from rfl, Nat.fib_add_two]
    omega

/-- **Class bound, all `W`.** Integer parts of survivors of horizon `W + 1` that are pairwise
incongruent mod `2 ^ W` number at most `Nat.fib (W + 2)`. -/
theorem zHorizon_floor_classes_card_le_fib (W : ℕ) (S : Finset ℤ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, (2 ^ W : ℤ) ∣ a - b → a = b)
    (hsurv : ∀ a ∈ S, ∃ ξ : ℚ, ZHorizon (W + 1) ξ ∧ ⌊ξ⌋ = a) : S.card ≤ Nat.fib (W + 2) := by
  refine noOddPair_card_le_fib W S hsep fun a ha => ?_
  obtain ⟨ξ, hξ, rfl⟩ := hsurv a ha
  exact zHorizon_noOddPair W ξ hξ

/-- **Residue form, all `W` and all `N ≥ W + 1`.** The set of residues of `⌊ξ⌋` mod `2 ^ W` over
all survivors of horizon `N` has at most `Nat.fib (W + 2)` elements (out of `2 ^ W`). -/
theorem zHorizon_residue_ncard_le_fib (W N : ℕ) (hN : W + 1 ≤ N) :
    Set.ncard {r : ℤ | ∃ ξ : ℚ, ZHorizon N ξ ∧ ⌊ξ⌋ % 2 ^ W = r} ≤ Nat.fib (W + 2) := by
  set R : Set ℤ := {r : ℤ | ∃ ξ : ℚ, ZHorizon N ξ ∧ ⌊ξ⌋ % 2 ^ W = r} with hR
  have hpos : (0 : ℤ) < 2 ^ W := by positivity
  have hfin : R.Finite := by
    refine (Finset.finite_toSet (Finset.Ico (0 : ℤ) (2 ^ W))).subset fun r hr => ?_
    obtain ⟨ξ, _, rfl⟩ := hr
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩)
  have hch : ∀ r, r ∈ R → ∃ ξ : ℚ, ZHorizon N ξ ∧ ⌊ξ⌋ % 2 ^ W = r := fun r hr => hr
  choose! f hf using hch
  rw [Set.ncard_eq_toFinset_card R hfin]
  have hmem : ∀ r ∈ hfin.toFinset, r ∈ R := fun r hr => (Set.Finite.mem_toFinset hfin).mp hr
  have hinj : Set.InjOn (fun r => ⌊f r⌋) (hfin.toFinset : Set ℤ) := by
    intro r hr s hs hrs
    have h1 := (hf r (hmem r (Finset.mem_coe.mp hr))).2
    have h2 := (hf s (hmem s (Finset.mem_coe.mp hs))).2
    simp only at hrs
    rw [← h1, ← h2, hrs]
  rw [← Finset.card_image_of_injOn hinj]
  refine zHorizon_floor_classes_card_le_fib W _ ?_ ?_
  · intro a ha b hb hd
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    have h1 := (hf r (hmem r hr)).2
    have h2 := (hf s (hmem s hs)).2
    have hmod : ⌊f r⌋ % 2 ^ W = ⌊f s⌋ % 2 ^ W := 
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
    have hrs : r = s := by rw [← h1, ← h2, hmod]
    rw [hrs]
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨f r, (hf r (hmem r hr)).1.mono hN, rfl⟩

/-! ## Side A: pairwise compatibility and a bounded range -/

/-- **Pairwise compatibility.** For a survivor of horizon `N` and any two steps `k, j < N`, the
lower end of the `k`-th condition lies below the upper end of the `j`-th one; cleared of
denominators this is an integer inequality on the `mahlerStep` orbit of `⌊ξ⌋`. -/
theorem zHorizon_pair_compat (N : ℕ) (ξ : ℚ) (h : ZHorizon N ξ) (k j : ℕ) (hk : k < N)
    (hj : j < N) :
    2 * mahlerIter k ⌊ξ⌋ * 2 ^ k * 3 ^ j < (2 * mahlerIter j ⌊ξ⌋ + 1) * 2 ^ j * 3 ^ k := by
  rw [← zHorizon_floor_eq_iter N ξ h k hk, ← zHorizon_floor_eq_iter N ξ h j hj]
  have hk1 : (⌊(3 / 2 : ℚ) ^ k * ξ⌋ : ℚ) ≤ (3 / 2) ^ k * ξ := Int.floor_le _
  have hj1 := h j hj
  unfold Int.fract at hj1
  have ek : (3 / 2 : ℚ) ^ k * 2 ^ k = 3 ^ k := by
    rw [← mul_pow]
    norm_num
  have ej : (3 / 2 : ℚ) ^ j * 2 ^ j = 3 ^ j := by
    rw [← mul_pow]
    norm_num
  have a : (⌊(3 / 2 : ℚ) ^ k * ξ⌋ : ℚ) * 2 ^ k ≤ 3 ^ k * ξ := by
    calc (⌊(3 / 2 : ℚ) ^ k * ξ⌋ : ℚ) * 2 ^ k ≤ (3 / 2) ^ k * ξ * 2 ^ k :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = 3 ^ k * ξ := by linear_combination ξ * ek
  have b : (3 : ℚ) ^ j * ξ * 2 < (2 * (⌊(3 / 2 : ℚ) ^ j * ξ⌋ : ℚ) + 1) * 2 ^ j := by
    have hlt : (3 / 2 : ℚ) ^ j * ξ < (⌊(3 / 2 : ℚ) ^ j * ξ⌋ : ℚ) + 1 / 2 := by linarith
    calc (3 : ℚ) ^ j * ξ * 2 = (3 / 2) ^ j * ξ * (2 * 2 ^ j) := by linear_combination -2 * ξ * ej
      _ < ((⌊(3 / 2 : ℚ) ^ j * ξ⌋ : ℚ) + 1 / 2) * (2 * 2 ^ j) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (2 * (⌊(3 / 2 : ℚ) ^ j * ξ⌋ : ℚ) + 1) * 2 ^ j := by ring
  have c : 2 * (⌊(3 / 2 : ℚ) ^ k * ξ⌋ : ℚ) * 2 ^ k * 3 ^ j
      < (2 * (⌊(3 / 2 : ℚ) ^ j * ξ⌋ : ℚ) + 1) * 2 ^ j * 3 ^ k := by
    calc 2 * (⌊(3 / 2 : ℚ) ^ k * ξ⌋ : ℚ) * 2 ^ k * 3 ^ j
        = (⌊(3 / 2 : ℚ) ^ k * ξ⌋ : ℚ) * 2 ^ k * (2 * 3 ^ j) := by ring
      _ ≤ 3 ^ k * ξ * (2 * 3 ^ j) := mul_le_mul_of_nonneg_right a (by positivity)
      _ = 3 ^ j * ξ * 2 * 3 ^ k := by ring
      _ < (2 * (⌊(3 / 2 : ℚ) ^ j * ξ⌋ : ℚ) + 1) * 2 ^ j * 3 ^ k :=
          mul_lt_mul_of_pos_right b (by positivity)
  exact_mod_cast c

/-- For each integer part `g = 1, …, 63`, a pair `(k, j)` of steps below `26` whose conditions
are incompatible (found by the lab). -/
def mahlerDeathCert : List (ℕ × ℕ) :=
  [(4, 0), (3, 1), (2, 0), (12, 2), (6, 4), (11, 1), (2, 0), (5, 3), (10, 0), (3, 1), (2, 0),
   (4, 2), (11, 6), (9, 7), (2, 0), (8, 4), (4, 0), (3, 1), (2, 0), (10, 5), (8, 6), (5, 1),
   (2, 0), (7, 3), (5, 0), (3, 1), (2, 0), (4, 2), (5, 3), (9, 4), (2, 0), (7, 5), (4, 0),
   (3, 1), (2, 0), (6, 2), (9, 7), (6, 1), (2, 0), (5, 3), (6, 0), (3, 1), (2, 0), (4, 2),
   (8, 3), (7, 5), (2, 0), (6, 4), (4, 0), (3, 1), (2, 0), (9, 7), (25, 23), (5, 1), (2, 0),
   (8, 6), (5, 0), (3, 1), (2, 0), (4, 2), (5, 3), (6, 4), (2, 0)]

/-- The pair `kj` violates `zHorizon_pair_compat` at integer part `g`, with both steps `< 26`. -/
def mahlerDeathCheck (g : ℤ) (kj : ℕ × ℕ) : Bool :=
  decide (kj.1 < 26) && decide (kj.2 < 26) &&
    decide ((2 * mahlerIter kj.2 g + 1) * 2 ^ kj.2 * 3 ^ kj.1
      ≤ 2 * mahlerIter kj.1 g * 2 ^ kj.1 * 3 ^ kj.2)

set_option maxRecDepth 100000 in
theorem mahlerDeathCert_ok :
    ∀ i : Fin 63, mahlerDeathCheck ((i : ℕ) + 1 : ℤ) (mahlerDeathCert.getD i (0, 0)) = true := by
  decide

/-- **Bounded range.** No `ξ` with `1 ≤ ξ < 64` meets the first `26` conditions. (The bound `26`
is sharp: the lab finds a survivor of horizon `25` over integer part `53`. Below `1` the claim is
false: small `ξ > 0` meet any fixed horizon.) -/
theorem no_zHorizon_26_of_one_le_of_lt_64 (ξ : ℚ) (h1 : 1 ≤ ξ) (h64 : ξ < 64) :
    ¬ ZHorizon 26 ξ := by
  intro h
  have hg1 : (1 : ℤ) ≤ ⌊ξ⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have hg2 : ⌊ξ⌋ < 64 := Int.floor_lt.mpr (by exact_mod_cast h64)
  have hi : (⌊ξ⌋ - 1).toNat < 63 := by omega
  have hc := mahlerDeathCert_ok ⟨(⌊ξ⌋ - 1).toNat, hi⟩
  have hgi : (((⌊ξ⌋ - 1).toNat : ℕ) + 1 : ℤ) = ⌊ξ⌋ := by omega
  simp only [hgi, mahlerDeathCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hk, hj⟩, hle⟩ := hc
  exact absurd (zHorizon_pair_compat 26 ξ h _ _ hk hj) (not_lt.mpr hle)

/-! ## Barrier: classes mod `2 ^ W` cannot exclude large survivors -/

private theorem pow_mul_two_pow_int (N k : ℕ) (hk : k ≤ N) (j : ℤ) :
    (3 / 2 : ℚ) ^ k * ((2 : ℚ) ^ N * j) = ((3 ^ k * 2 ^ (N - k) * j : ℤ) : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, div_pow, pow_add]
  push_cast
  field_simp

/-- **Translation invariance.** The horizon-`N` condition does not change under
`ξ ↦ ξ + 2^N * j`. -/
theorem zHorizon_add_two_pow_mul (N : ℕ) (ξ : ℚ) (j : ℤ) :
    ZHorizon N (ξ + (2 : ℚ) ^ N * j) ↔ ZHorizon N ξ := by
  unfold ZHorizon
  refine forall₂_congr fun k hk => ?_
  rw [mul_add, pow_mul_two_pow_int N k hk.le j, Int.fract_add_intCast]

/-- **Barrier.** Every survivor of horizon `N` has translates above any bound with the same
horizon, the same class of `⌊ξ⌋` mod `2 ^ W` and the same fractional part, for every `W`. -/
theorem zHorizon_class_unbounded (N W : ℕ) (ξ : ℚ) (h : ZHorizon N ξ) (X₀ : ℚ) :
    ∃ ξ' : ℚ, X₀ < ξ' ∧ ZHorizon N ξ' ∧ ⌊ξ'⌋ % 2 ^ W = ⌊ξ⌋ % 2 ^ W ∧
      Int.fract ξ' = Int.fract ξ := by
  obtain ⟨j, hj⟩ := exists_nat_gt (X₀ - ξ)
  have hint : ξ + (2 : ℚ) ^ N * ((2 ^ W * (j : ℤ) : ℤ) : ℚ)
      = ξ + ((2 ^ W * (2 ^ N * (j : ℤ)) : ℤ) : ℚ) := by
    push_cast
    ring
  refine ⟨ξ + (2 : ℚ) ^ N * ((2 ^ W * (j : ℤ) : ℤ) : ℚ), ?_,
    (zHorizon_add_two_pow_mul N ξ _).mpr h, ?_, ?_⟩
  · have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ N * 2 ^ W :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have hj0 : (0 : ℚ) ≤ j := by positivity
    have h2 : (j : ℚ) ≤ (2 : ℚ) ^ N * 2 ^ W * j := le_mul_of_one_le_left hj0 h1
    push_cast
    linarith
  · rw [hint, Int.floor_add_intCast, Int.add_mul_emod_self_left]
  · rw [hint, Int.fract_add_intCast]

/-- **Barrier, filter form.** If a property `C` of the class of `⌊ξ⌋` mod `2 ^ W` holds for every
survivor of horizon `N` above `X₀`, it holds for every survivor of horizon `N`. So the set of
surviving classes seen above any threshold is the full set of surviving classes: a count or
density of classes mod `2 ^ W` at a fixed horizon carries no information about large `ξ` that it
does not already carry about all `ξ`. -/
theorem no_twoAdic_class_filter_separates (N W : ℕ) (X₀ : ℚ) (C : ℤ → Prop)
    (hC : ∀ ξ : ℚ, X₀ < ξ → ZHorizon N ξ → C (⌊ξ⌋ % 2 ^ W)) :
    ∀ ξ : ℚ, ZHorizon N ξ → C (⌊ξ⌋ % 2 ^ W) := by
  intro ξ h
  obtain ⟨ξ', hX, hZ, hcl, _⟩ := zHorizon_class_unbounded N W ξ h X₀
  rw [← hcl]
  exact hC ξ' hX hZ

/-! ## Side B: slope `5/2` -/

/-- **Slope foil.** For slope `5/2` every integer is the integer part of a survivor of every
horizon. -/
theorem fiveHalves_every_floor_survives (N : ℕ) :
    ∀ g : ℤ, ∃ ξ : ℚ, ⌊ξ⌋ = g ∧ Int.fract ξ < 1 / 2 ∧ SlopeHorizon (5 / 2) N ξ := by
  induction N with
  | zero =>
    intro g
    exact ⟨g, by simp, by simp, fun k hk => absurd hk (by omega)⟩
  | succ N ih =>
    intro g
    obtain ⟨η, hη, hηf, hH⟩ := ih ((5 * g + 1) / 2)
    unfold Int.fract at hηf
    rw [hη] at hηf
    have hlo : (((5 * g + 1) / 2 : ℤ) : ℚ) ≤ η := hη ▸ Int.floor_le η
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (5 * g + 1) / 2 := ⟨_, rfl⟩
    rw [← hm] at hlo hηf
    have hm1 : 5 * g ≤ 2 * m := by omega
    have hm2 : 2 * m ≤ 5 * g + 1 := by omega
    have hm1' : (5 * g : ℚ) ≤ 2 * m := by exact_mod_cast hm1
    have hm2' : (2 * m : ℚ) ≤ 5 * g + 1 := by exact_mod_cast hm2
    have hfl : ⌊2 / 5 * η⌋ = g := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hfr : Int.fract (2 / 5 * η) < 1 / 2 := by
      unfold Int.fract
      rw [hfl]
      linarith
    refine ⟨2 / 5 * η, hfl, hfr, fun k hk => ?_⟩
    cases k with
    | zero => simpa using hfr
    | succ k =>
      have := hH k (by omega)
      rwa [show (5 / 2 : ℚ) ^ (k + 1) * (2 / 5 * η) = (5 / 2) ^ k * η by ring]

/-- For `5/2` the class `3 (mod 4)` survives every horizon, above `2^27`: the mod-`4` lemma and
the itinerary law fail for the foil. -/
theorem fiveHalves_three_mod_four_survives (N : ℕ) :
    ∃ ξ : ℚ, (2 : ℚ) ^ 27 < ξ ∧ SlopeHorizon (5 / 2) N ξ ∧ ⌊ξ⌋ % 4 = 3 := by
  obtain ⟨ξ, hfl, _, hH⟩ := fiveHalves_every_floor_survives N (2 ^ 28 + 3)
  refine ⟨ξ, ?_, hH, by rw [hfl]; norm_num⟩
  have h := Int.floor_le ξ
  rw [hfl] at h
  push_cast at h
  linarith

/-- For `5/2`, all `2 ^ W` classes mod `2 ^ W` are met at every horizon. -/
theorem fiveHalves_classes_card (W N : ℕ) :
    ∃ S : Finset ℤ, (∀ a ∈ S, ∀ b ∈ S, (2 ^ W : ℤ) ∣ a - b → a = b) ∧
      (∀ a ∈ S, ∃ ξ : ℚ, SlopeHorizon (5 / 2) N ξ ∧ ⌊ξ⌋ = a) ∧ S.card = 2 ^ W := by
  refine ⟨Finset.Ico 0 (2 ^ W), ?_, fun a _ => ?_, ?_⟩
  · intro a ha b hb hd
    rw [Finset.mem_Ico] at ha hb
    obtain ⟨c, hc⟩ := hd
    have hP : (0 : ℤ) < 2 ^ W := by positivity
    have hc0 : c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · nlinarith
      · nlinarith
    rw [hc0, mul_zero] at hc
    omega
  · obtain ⟨ξ, hfl, _, hH⟩ := fiveHalves_every_floor_survives N a
    exact ⟨ξ, hH, hfl⟩
  · rw [Int.card_Ico, sub_zero, show (2 : ℤ) ^ W = ((2 ^ W : ℕ) : ℤ) by norm_cast,
      Int.toNat_natCast]

/-- **Side B.** The Fibonacci class bound, true for `3/2` at every `W`, is false for `5/2`
already at `W = 2`. -/
theorem fiveHalves_fib_bound_fails :
    ¬ ∀ S : Finset ℤ, (∀ a ∈ S, ∀ b ∈ S, (2 ^ 2 : ℤ) ∣ a - b → a = b) →
      (∀ a ∈ S, ∃ ξ : ℚ, SlopeHorizon (5 / 2) 3 ξ ∧ ⌊ξ⌋ = a) → S.card ≤ Nat.fib (2 + 2) := by
  intro hall
  obtain ⟨S, hsep, hsurv, hcard⟩ := fiveHalves_classes_card 2 3
  have := hall S hsep hsurv
  rw [hcard] at this
  revert this
  decide

/-! ## Non-vacuity above `2^27` -/

private theorem fract_lt_half_of (x : ℚ) (z : ℤ) (h1 : (z : ℚ) ≤ x) (h2 : x < z + 1 / 2) :
    Int.fract x < 1 / 2 := by
  have hfl : ⌊x⌋ = z := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  unfold Int.fract
  rw [hfl]
  linarith

private theorem zHorizon_three_of (ξ : ℚ) (z0 z1 z2 : ℤ) (a0 : (z0 : ℚ) ≤ ξ)
    (b0 : ξ < z0 + 1 / 2) (a1 : (z1 : ℚ) ≤ 3 / 2 * ξ) (b1 : 3 / 2 * ξ < z1 + 1 / 2)
    (a2 : (z2 : ℚ) ≤ 9 / 4 * ξ) (b2 : 9 / 4 * ξ < z2 + 1 / 2) : ZHorizon 3 ξ := by
  intro k hk
  interval_cases k
  · simpa using fract_lt_half_of ξ z0 a0 b0
  · simpa using fract_lt_half_of _ z1 a1 b1
  · have e : (3 / 2 : ℚ) ^ 2 * ξ = 9 / 4 * ξ := by ring
    rw [e]
    exact fract_lt_half_of _ z2 a2 b2

/-- A survivor of horizon `3` above `2^27` with an ODD integer part (`2^28 + 1`, fractional part
`1/3`): the odd branch of the transition law is realised. -/
theorem zHorizon_three_odd_witness : ZHorizon 3 ((2 : ℚ) ^ 28 + 4 / 3) :=
  zHorizon_three_of _ (2 ^ 28 + 1) (3 * 2 ^ 27 + 2) (9 * 2 ^ 26 + 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity of the transition and itinerary laws above `2^27`, with an odd integer part. -/
example : ∃ ξ : ℚ, (2 : ℚ) ^ 27 < ξ ∧ ZHorizon 3 ξ ∧ ⌊ξ⌋ % 2 = 1 := by
  refine ⟨(2 : ℚ) ^ 28 + 4 / 3, by norm_num, zHorizon_three_odd_witness, ?_⟩
  have hfl : ⌊(2 : ℚ) ^ 28 + 4 / 3⌋ = 2 ^ 28 + 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  rw [hfl]
  norm_num

/-- Non-vacuity of `zHorizon_floor_eq_iter` and `zHorizon_pair_compat` at a long horizon above
`2^27`. -/
example : ∃ ξ : ℚ, (2 : ℚ) ^ 27 < ξ ∧ ZHorizon 40 ξ :=
  ⟨(2 : ℚ) ^ 40, by norm_num, (two_pow_horizon_exact 40).1.mono (by norm_num)⟩

/-- Non-vacuity and sharpness of the class bound at `W = 2`, above `2^27`: the three classes
`0, 1, 2 (mod 4)` are met at horizon `3`, and `Nat.fib 4 = 3`. -/
example : ∃ S : Finset ℤ, (∀ a ∈ S, (2 : ℤ) ^ 27 < a) ∧
    (∀ a ∈ S, ∀ b ∈ S, (2 ^ 2 : ℤ) ∣ a - b → a = b) ∧
    (∀ a ∈ S, ∃ ξ : ℚ, ZHorizon (2 + 1) ξ ∧ ⌊ξ⌋ = a) ∧ S.card = Nat.fib (2 + 2) := by
  have w0 : ZHorizon 3 ((2 : ℚ) ^ 28) := (two_pow_horizon_exact 28).1.mono (by norm_num)
  have w2 : ZHorizon 3 ((2 : ℚ) ^ 28 + 9 / 4) :=
    zHorizon_three_of _ (2 ^ 28 + 2) (3 * 2 ^ 27 + 3) (9 * 2 ^ 26 + 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f0 : ⌊(2 : ℚ) ^ 28⌋ = 2 ^ 28 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have f1 : ⌊(2 : ℚ) ^ 28 + 4 / 3⌋ = 2 ^ 28 + 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have f2 : ⌊(2 : ℚ) ^ 28 + 9 / 4⌋ = 2 ^ 28 + 2 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  refine ⟨{2 ^ 28, 2 ^ 28 + 1, 2 ^ 28 + 2}, ?_, ?_, ?_, by decide⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num
  · intro a ha b hb hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | rfl | omega
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, w0, f0⟩
    · exact ⟨_, zHorizon_three_odd_witness, f1⟩
    · exact ⟨_, w2, f2⟩

/-- Non-vacuity of the barrier hypothesis: a survivor exists at every horizon, so
`zHorizon_class_unbounded` is not empty, and it produces survivors above `2^27`. -/
example (N W : ℕ) : ∃ ξ' : ℚ, (2 : ℚ) ^ 27 < ξ' ∧ ZHorizon N ξ' ∧ ⌊ξ'⌋ % 2 ^ W = 0 := by
  obtain ⟨ξ', hX, hZ, hcl, _⟩ :=
    zHorizon_class_unbounded N W 0 (fun k _ => by simp) ((2 : ℚ) ^ 27)
  exact ⟨ξ', hX, hZ, by simpa using hcl⟩

end CollatzSynthesis

#print axioms CollatzSynthesis.mahler_step_core
#print axioms CollatzSynthesis.zHorizon_floor_succ
#print axioms CollatzSynthesis.zHorizon_fract_of_even
#print axioms CollatzSynthesis.zHorizon_fract_of_odd
#print axioms CollatzSynthesis.zHorizon_floor_eq_iter
#print axioms CollatzSynthesis.zHorizon_no_consecutive_odd
#print axioms CollatzSynthesis.zHorizon_floor_mod_four_ne_three
#print axioms CollatzSynthesis.noOddPair_card_le_fib
#print axioms CollatzSynthesis.zHorizon_floor_classes_card_le_fib
#print axioms CollatzSynthesis.zHorizon_residue_ncard_le_fib
#print axioms CollatzSynthesis.zHorizon_pair_compat
#print axioms CollatzSynthesis.mahlerDeathCert_ok
#print axioms CollatzSynthesis.no_zHorizon_26_of_one_le_of_lt_64
#print axioms CollatzSynthesis.zHorizon_add_two_pow_mul
#print axioms CollatzSynthesis.zHorizon_class_unbounded
#print axioms CollatzSynthesis.no_twoAdic_class_filter_separates
#print axioms CollatzSynthesis.fiveHalves_every_floor_survives
#print axioms CollatzSynthesis.fiveHalves_three_mod_four_survives
#print axioms CollatzSynthesis.fiveHalves_classes_card
#print axioms CollatzSynthesis.fiveHalves_fib_bound_fails
#print axioms CollatzSynthesis.zHorizon_three_odd_witness
