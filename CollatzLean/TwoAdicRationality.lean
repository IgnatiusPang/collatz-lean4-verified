import CollatzLean.TwoAdicConjugacy
import CollatzLean.ParityAperiodicity
import CollatzLean.TagSystem
import CollatzLean.SimonsDeWeger

/-!
# Phase 37B: The Conjecture as Rationality of the Bernstein–Lagarias Image

`TwoAdicConjugacy.lean` constructs the conjugacy `Φ = parityMap` between the shortcut map and
the shift on `ℤ₂`. This module restates the open problems in terms of the binary digits of
`Φ(n)` for natural `n`:

1. `twoAdicDigit_collatzPhi`: digit `k` of `Φ(n)` is the parity of `T^k(n)`.
2. `eq_of_all_shortcut_parities`: `Φ` is injective on `ℕ` at the level of parities.
3. `noDivergentOrbits_iff_phi_eventually_periodic`: no orbit diverges iff every `Φ(n)` has an
   eventually periodic digit sequence (that is, `Φ(n)` is a rational 2-adic integer).
4. `collatz_iff_phi_eventually_two_periodic`: the Collatz conjecture holds iff every `Φ(n)` has
   eventually 2-periodic digits.
5. `digits_two_periodic_iff_three_mul_integer`: a 2-adic integer has eventually 2-periodic
   digits iff three times it is an ordinary integer.
6. `collatz_iff_three_phi_is_integer`: the Collatz conjecture holds iff `3 Φ(n) ∈ ℤ` for all
   `n ≥ 1`.

These are equivalent restatements; none of them is progress on the conjecture itself.
-/

namespace CollatzLean

/-- Binary digit `k` of a 2-adic integer. -/
def twoAdicDigit (k : Nat) (y : TwoAdicInt) : Nat := y.approx (k + 1) / 2 ^ k

/-- The Bernstein–Lagarias image of a natural number. -/
def collatzPhi (n : Nat) : TwoAdicInt := parityMap (TwoAdicInt.ofNat n)

theorem collatzPhi_approx (k n : Nat) :
    (collatzPhi n).approx k = encodeBits (parityVec k n) := by
  show encodeBits (parityVec k (n % 2 ^ k)) = _
  rw [terras_parity_periodicity k (n % 2 ^ k) n (Nat.mod_mod _ _)]

/-- Digit `k` of `Φ(n)` is the parity of the `k`-th shortcut iterate. -/
theorem twoAdicDigit_collatzPhi (k n : Nat) :
    twoAdicDigit k (collatzPhi n) = iterShortcut k n % 2 := by
  unfold twoAdicDigit
  rw [collatzPhi_approx, parityVec_snoc, encodeBits_snoc, parityVec_length]
  have hlt : encodeBits (parityVec k n) < 2 ^ k := by
    have h := encodeBits_lt (parityVec k n)
    rw [parityVec_length] at h
    exact h
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hb : (if (iterShortcut k n % 2 == 1) then 1 else 0 : Nat) = iterShortcut k n % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (iterShortcut k n) with h | h <;> simp [h]
  rw [hb, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem parityVec_eq_of_parities (a b : Nat)
    (h : ∀ k, iterShortcut k a % 2 = iterShortcut k b % 2) :
    ∀ k, parityVec k a = parityVec k b := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [parityVec_snoc, parityVec_snoc, ih, h k]

/-- Two naturals whose shortcut orbits have the same parities forever are equal. -/
theorem eq_of_all_shortcut_parities (a b : Nat)
    (h : ∀ k, iterShortcut k a % 2 = iterShortcut k b % 2) : a = b := by
  have ha : a < 2 ^ (a + b) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : b < 2 ^ (a + b) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  exact terras_parity_injective (a + b) a b ha hb (parityVec_eq_of_parities a b h (a + b))

/-- Eventually `p`-periodic shortcut parities force the shortcut orbit to close. -/
theorem shortcut_parity_period_forces_cycle (n N p : Nat)
    (h : ∀ k, N ≤ k → iterShortcut (k + p) n % 2 = iterShortcut k n % 2) :
    iterShortcut (N + p) n = iterShortcut N n := by
  apply eq_of_all_shortcut_parities
  intro k
  rw [← iterShortcut_add, ← iterShortcut_add]
  have e : N + p + k = (N + k) + p := by omega
  rw [e]
  exact h (N + k) (by omega)

theorem shortcut_cycle_tail (n N p : Nat) (h : iterShortcut (N + p) n = iterShortcut N n) :
    ∀ k, N ≤ k → iterShortcut (k + p) n = iterShortcut k n := by
  intro k hk
  have e1 : k + p = (N + p) + (k - N) := by omega
  have e2 : k = N + (k - N) := by omega
  rw [e1, iterShortcut_add, h, ← iterShortcut_add, ← e2]

theorem shortcutStep_embeds_pos (z : Nat) : ∃ j, 1 ≤ j ∧ iterCollatz j z = shortcutStep z := by
  rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
  · exact ⟨1, by omega, by simp [iterCollatz, collatzStep, shortcutStep, h0]⟩
  · have hne : z % 2 ≠ 0 := by omega
    have h3 : (3 * z + 1) % 2 = 0 := by omega
    exact ⟨2, by omega, by simp [iterCollatz, collatzStep, shortcutStep, hne, h3]⟩

/-- A closed shortcut orbit gives an eventually cyclic Collatz orbit. -/
theorem eventuallyCyclic_of_shortcut_cycle (n N p : Nat) (hp : 1 ≤ p)
    (h : iterShortcut (N + p) n = iterShortcut N n) : EventuallyCyclic n := by
  obtain ⟨k1, hk1⟩ := iterShortcut_embeds N n
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j, hj1, hj⟩ := shortcutStep_embeds_pos (iterShortcut N n)
  obtain ⟨k', hk'⟩ := iterShortcut_embeds p' (shortcutStep (iterShortcut N n))
  refine ⟨k1, j + k', by omega, ?_⟩
  rw [iterCollatz_add, hk1, iterCollatz_add, hj, hk']
  rw [iterShortcut_add] at h
  have e : p' + 1 = 1 + p' := by omega
  rw [e, iterShortcut_add] at h
  exact h

/-- A bounded Collatz orbit has a closing shortcut orbit. -/
theorem shortcut_cycle_of_bounded (n B : Nat) (hB : ∀ k, iterCollatz k n ≤ B) :
    ∃ N p, 1 ≤ p ∧ iterShortcut (N + p) n = iterShortcut N n := by
  have hb : ∀ k, iterShortcut k n ≤ B := by
    intro k
    obtain ⟨j, hj⟩ := iterShortcut_embeds k n
    rw [← hj]; exact hB j
  obtain ⟨i, j, hij, he⟩ := bounded_seq_repeats B (fun k => iterShortcut k n) hb
  refine ⟨i, j - i, by omega, ?_⟩
  have e : i + (j - i) = j := by omega
  rw [e]; exact he.symm

/-- **No divergent orbits iff every `Φ(n)` is rational** (eventually periodic digits). -/
theorem noDivergentOrbits_iff_phi_eventually_periodic :
    NoDivergentOrbits ↔
      ∀ n, 1 ≤ n → ∃ N p, 1 ≤ p ∧ ∀ k, N ≤ k →
        twoAdicDigit (k + p) (collatzPhi n) = twoAdicDigit k (collatzPhi n) := by
  constructor
  · intro h n hn
    obtain ⟨B, hB⟩ := h n hn
    obtain ⟨N, p, hp, hc⟩ := shortcut_cycle_of_bounded n B hB
    refine ⟨N, p, hp, fun k hk => ?_⟩
    rw [twoAdicDigit_collatzPhi, twoAdicDigit_collatzPhi, shortcut_cycle_tail n N p hc k hk]
  · intro h n hn
    obtain ⟨N, p, hp, hd⟩ := h n hn
    have hc := shortcut_parity_period_forces_cycle n N p (fun k hk => by
      have := hd k hk
      rw [twoAdicDigit_collatzPhi, twoAdicDigit_collatzPhi] at this
      exact this)
    exact (eventuallyCyclic_iff_bounded n).mp (eventuallyCyclic_of_shortcut_cycle n N p hp hc)

theorem shortcut_two_cycle (a : Nat) (ha : 1 ≤ a) (h : iterShortcut 2 a = a) : a = 1 ∨ a = 2 := by
  simp only [iterShortcut] at h
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · have e1 : shortcutStep a = a / 2 := by simp [shortcutStep, h0]
    rw [e1] at h
    rcases Nat.mod_two_eq_zero_or_one (a / 2) with g0 | g1
    · have e2 : shortcutStep (a / 2) = a / 2 / 2 := by simp [shortcutStep, g0]
      omega
    · have e2 : shortcutStep (a / 2) = (3 * (a / 2) + 1) / 2 := by simp [shortcutStep, g1]
      omega
  · have e1 : shortcutStep a = (3 * a + 1) / 2 := by simp [shortcutStep, h1]
    rw [e1] at h
    rcases Nat.mod_two_eq_zero_or_one ((3 * a + 1) / 2) with g0 | g1
    · have e2 : shortcutStep ((3 * a + 1) / 2) = (3 * a + 1) / 2 / 2 := by
        simp [shortcutStep, g0]
      omega
    · have e2 : shortcutStep ((3 * a + 1) / 2) = (3 * ((3 * a + 1) / 2) + 1) / 2 := by
        simp [shortcutStep, g1]
      omega

/-- **Collatz iff every `Φ(n)` has eventually 2-periodic digits.** -/
theorem collatz_iff_phi_eventually_two_periodic :
    CollatzConjecture ↔
      ∀ n, 1 ≤ n → ∃ N, ∀ k, N ≤ k →
        twoAdicDigit (k + 2) (collatzPhi n) = twoAdicDigit k (collatzPhi n) := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    obtain ⟨m, hm⟩ := collatz_reaches_one_implies_shortcut k n hn hk
    have hc : iterShortcut (m + 2) n = iterShortcut m n := by
      rw [iterShortcut_add, hm]; rfl
    refine ⟨m, fun k hk => ?_⟩
    rw [twoAdicDigit_collatzPhi, twoAdicDigit_collatzPhi, shortcut_cycle_tail n m 2 hc k hk]
  · intro h n hn
    obtain ⟨N, hd⟩ := h n hn
    have hc := shortcut_parity_period_forces_cycle n N 2 (fun k hk => by
      have := hd k hk
      rw [twoAdicDigit_collatzPhi, twoAdicDigit_collatzPhi] at this
      exact this)
    rw [iterShortcut_add] at hc
    obtain ⟨k1, hk1⟩ := iterShortcut_embeds N n
    rcases shortcut_two_cycle _ (iterShortcut_pos N n hn) hc with h1 | h2
    · exact ⟨k1, by rw [hk1, h1]⟩
    · refine ⟨k1 + 1, ?_⟩
      rw [iterCollatz_add, hk1, h2]; rfl

/-! ## Eventually 2-periodic digits iff three times the number is an integer -/

theorem twoAdicDigit_le_one (k : Nat) (y : TwoAdicInt) : twoAdicDigit k y ≤ 1 := by
  unfold twoAdicDigit
  have h := y.bounded (k + 1)
  have e : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  rw [e] at h
  have := Nat.div_lt_of_lt_mul h
  omega

theorem approx_succ_eq (y : TwoAdicInt) (k : Nat) :
    y.approx (k + 1) = y.approx k + 2 ^ k * twoAdicDigit k y := by
  unfold twoAdicDigit
  have h := y.coherent k
  have h2 := Nat.div_add_mod (y.approx (k + 1)) (2 ^ k)
  rw [h] at h2
  generalize 2 ^ k * (y.approx (k + 1) / 2 ^ k) = t at h2 ⊢
  omega

theorem approx_succ_int (y : TwoAdicInt) (k : Nat) :
    (y.approx (k + 1) : Int) = (y.approx k : Int) + 2 ^ k * (twoAdicDigit k y : Int) := by
  have := congrArg (fun t : Nat => (t : Int)) (approx_succ_eq y k)
  push_cast at this
  exact this

theorem approx_sub_dvd (y : TwoAdicInt) (k j : Nat) :
    (2 : Int) ^ k ∣ (y.approx (k + j) : Int) - (y.approx k : Int) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : (y.approx (k + (j + 1)) : Int)
        = (y.approx (k + j) : Int) + 2 ^ (k + j) * (twoAdicDigit (k + j) y : Int) :=
      approx_succ_int y (k + j)
    have e : (y.approx (k + (j + 1)) : Int) - (y.approx k : Int)
        = ((y.approx (k + j) : Int) - (y.approx k : Int))
          + 2 ^ k * (2 ^ j * (twoAdicDigit (k + j) y : Int)) := by
      rw [hs, Int.pow_add, Int.mul_assoc]; omega
    rw [e]
    exact Int.dvd_add ih (Int.dvd_mul_right _ _)

theorem periodic_step_algebra (A A' P b b' p : Int) (hs : A' = A + P * b)
    (ih : 3 * A - p = P * (b + 2 * b')) : 3 * A' - p = P * 2 * (b' + 2 * b) := by
  subst hs
  have e1 : P * (b + 2 * b') = P * b + 2 * (P * b') := by
    rw [Int.mul_add, Int.mul_left_comm]
  have e2 : P * 2 * (b' + 2 * b) = 2 * (P * b') + 4 * (P * b) := by
    rw [Int.mul_assoc, Int.mul_left_comm, Int.mul_add, Int.mul_left_comm P 2 b]; omega
  have e3 : 3 * (A + P * b) = 3 * A + 3 * (P * b) := by omega
  omega

/-- Eventually 2-periodic digits make three times the number an integer. -/
theorem three_mul_integer_of_digits_two_periodic (y : TwoAdicInt) (N : Nat)
    (h : ∀ k, N ≤ k → twoAdicDigit (k + 2) y = twoAdicDigit k y) :
    ∃ p : Int, ∀ k, (2 : Int) ^ k ∣ 3 * (y.approx k : Int) - p := by
  obtain ⟨p, hp⟩ : ∃ p : Int, p = 3 * (y.approx N : Int)
      - 2 ^ N * ((twoAdicDigit N y : Int) + 2 * (twoAdicDigit (N + 1) y : Int)) := ⟨_, rfl⟩
  have hkey : ∀ j, 3 * (y.approx (N + j) : Int) - p
      = 2 ^ (N + j) * ((twoAdicDigit (N + j) y : Int) + 2 * (twoAdicDigit (N + j + 1) y : Int)) := by
    intro j
    induction j with
    | zero => rw [hp]; simp only [Nat.add_zero]; omega
    | succ j ih =>
      have hs : (y.approx (N + (j + 1)) : Int)
          = (y.approx (N + j) : Int) + 2 ^ (N + j) * (twoAdicDigit (N + j) y : Int) :=
        approx_succ_int y (N + j)
      have hper : twoAdicDigit (N + (j + 1) + 1) y = twoAdicDigit (N + j) y :=
        h (N + j) (by omega)
      have hpow : (2 : Int) ^ (N + (j + 1)) = 2 ^ (N + j) * 2 := Int.pow_succ _ _
      rw [hper, hpow]
      exact periodic_step_algebra _ _ _ _ _ p hs ih
  refine ⟨p, fun k => ?_⟩
  rcases Nat.le_total N k with hNk | hkN
  · obtain ⟨j, rfl⟩ : ∃ j, k = N + j := ⟨k - N, by omega⟩
    rw [hkey j]; exact Int.dvd_mul_right _ _
  · obtain ⟨j, rfl⟩ : ∃ j, N = k + j := ⟨N - k, by omega⟩
    have h0 := hkey 0
    simp only [Nat.add_zero] at h0
    have hd1 : (2 : Int) ^ k ∣ 3 * (y.approx (k + j) : Int) - p := by
      rw [h0, Int.pow_add, Int.mul_assoc]; exact Int.dvd_mul_right _ _
    have hd2 := approx_sub_dvd y k j
    have e : 3 * (y.approx k : Int) - p
        = (3 * (y.approx (k + j) : Int) - p)
          - ((y.approx (k + j) : Int) - (y.approx k : Int)) * 3 := by omega
    rw [e]
    exact Int.dvd_sub hd1 (Int.dvd_trans hd2 (Int.dvd_mul_right _ _))

/-- If three times a 2-adic integer is an ordinary integer, its digits are eventually
    2-periodic. -/
theorem digits_two_periodic_of_three_mul_integer (y : TwoAdicInt) (p : Int)
    (hp : ∀ k, (2 : Int) ^ k ∣ 3 * (y.approx k : Int) - p) :
    ∃ N, ∀ k, N ≤ k → twoAdicDigit (k + 2) y = twoAdicDigit k y := by
  obtain ⟨q, hq⟩ : ∃ q : Nat → Int, ∀ k, 2 ^ k * q k = 3 * (y.approx k : Int) - p :=
    ⟨fun k => (3 * (y.approx k : Int) - p) / 2 ^ k, fun k => Int.mul_ediv_cancel' (hp k)⟩
  have hd : ∀ k, twoAdicDigit k y ≤ 1 := fun k => twoAdicDigit_le_one k y
  have hrec : ∀ k, 2 * q (k + 1) = q k + 3 * (twoAdicDigit k y : Int) := by
    intro k
    have h1 := hq (k + 1)
    have h0 := hq k
    have hs := approx_succ_int y k
    rw [Int.pow_succ] at h1
    have hne : (2 : Int) ^ k ≠ 0 := Int.pow_ne_zero (by omega)
    apply Int.eq_of_mul_eq_mul_left hne
    generalize (2 : Int) ^ k = P at h1 h0 hs ⊢
    have e1 : P * (2 * q (k + 1)) = P * 2 * q (k + 1) := by rw [Int.mul_assoc]
    have e2 : P * (q k + 3 * (twoAdicDigit k y : Int))
        = P * q k + 3 * (P * (twoAdicDigit k y : Int)) := by
      rw [Int.mul_add, Int.mul_left_comm]
    omega
  have hreach : ∀ m : Nat, ∀ k, -(m : Int) ≤ q k → q k ≤ m → ∃ K, 0 ≤ q K ∧ q K ≤ 3 := by
    intro m
    induction m with
    | zero => intro k h1 h2; exact ⟨k, by omega, by omega⟩
    | succ m ih =>
      intro k h1 h2
      rcases Classical.em (0 ≤ q k ∧ q k ≤ 3) with hin | hout
      · exact ⟨k, hin⟩
      · have hr := hrec k
        have hdk := hd k
        have hcase : (-(m : Int) ≤ q (k + 1) ∧ q (k + 1) ≤ m)
            ∨ (0 ≤ q (k + 1) ∧ q (k + 1) ≤ 3) := by omega
        rcases hcase with ⟨g1, g2⟩ | hin
        · exact ih (k + 1) g1 g2
        · exact ⟨k + 1, hin⟩
  obtain ⟨K, hK⟩ := hreach (q 0).natAbs 0 (by omega) (by omega)
  have hinv : ∀ k, K ≤ k → 0 ≤ q k ∧ q k ≤ 3 := by
    intro k
    induction k with
    | zero => intro hk; have e : K = 0 := by omega
              rw [← e]; exact hK
    | succ k ih =>
      intro hk
      rcases Nat.lt_or_ge k K with hlt | hge
      · have e : K = k + 1 := by omega
        rw [← e]; exact hK
      · have := ih hge
        have hr := hrec k
        have hdk := hd k
        omega
  refine ⟨K, fun k hk => ?_⟩
  have i0 := hinv k hk
  have i1 := hinv (k + 1) (by omega)
  have i2 := hinv (k + 2) (by omega)
  have i3 := hinv (k + 2 + 1) (by omega)
  have r0 := hrec k
  have r1 := hrec (k + 1)
  have r2 := hrec (k + 2)
  have d0 := hd k
  have d1 := hd (k + 1)
  have d2 := hd (k + 2)
  have e : k + 1 + 1 = k + 2 := rfl
  rw [e] at r1
  have c0 : twoAdicDigit k y = 0 ∨ twoAdicDigit k y = 1 := by omega
  have c1 : twoAdicDigit (k + 1) y = 0 ∨ twoAdicDigit (k + 1) y = 1 := by omega
  have c2 : twoAdicDigit (k + 2) y = 0 ∨ twoAdicDigit (k + 2) y = 1 := by omega
  rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;>
    rw [c0, c2] <;> rw [c0] at r0 <;> rw [c1] at r1 <;> rw [c2] at r2 <;> omega

/-- **A 2-adic integer has eventually 2-periodic digits iff three times it is an integer.** -/
theorem digits_two_periodic_iff_three_mul_integer (y : TwoAdicInt) :
    (∃ N, ∀ k, N ≤ k → twoAdicDigit (k + 2) y = twoAdicDigit k y) ↔
      ∃ p : Int, ∀ k, (2 : Int) ^ k ∣ 3 * (y.approx k : Int) - p :=
  ⟨fun ⟨N, h⟩ => three_mul_integer_of_digits_two_periodic y N h,
   fun ⟨p, hp⟩ => digits_two_periodic_of_three_mul_integer y p hp⟩

/-- **Collatz iff `3 Φ(n)` is an ordinary integer for every `n ≥ 1`**, that is,
    `Φ(ℕ₊) ⊆ (1/3) ℤ`. -/
theorem collatz_iff_three_phi_is_integer :
    CollatzConjecture ↔
      ∀ n, 1 ≤ n → ∃ p : Int, ∀ k, (2 : Int) ^ k ∣ 3 * ((collatzPhi n).approx k : Int) - p := by
  rw [collatz_iff_phi_eventually_two_periodic]
  constructor
  · intro h n hn
    exact (digits_two_periodic_iff_three_mul_integer _).mp (h n hn)
  · intro h n hn
    exact (digits_two_periodic_iff_three_mul_integer _).mpr (h n hn)

end CollatzLean
