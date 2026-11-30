/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.LogAreaHalvingBrox

/-!
# Direction #3 (Side A): Simultaneous `2^{a_{i+1}} * 3^{a_i}` Bi-Radix CRT Peak–Trough Lock

Strengthens `LogAreaHalvingBrox.lean` (`2^{a_i} ∣ y_i + 1` alone) by coupling each circuit's
rising trough equation to its falling peak equation:
  `2^{a_i} * (2^{b_i} * y_{i+1} + 1) = 3^{a_i} * (y_i + 1)`.

1. **`circuit_peak_trough_crt_dvd`:**
   For every two consecutive circuits `(a₀, b₀), (a₁, b₁)` starting at `y₀` with next trough
   `y₁ := iterShortcut (a₀ + b₀) y₀`, both `2^{a₁} ∣ y₁ + 1` AND `3^{a₀} ∣ 2^{b₀} * y₁ + 1`
   hold simultaneously (`2^{a₁} * 3^{a₀} ∣ (y₁ + 1) * (2^{b₀} * y₁ + 1)`).
2. **`circuit_cofactor_diophantine_eq`:**
   Writing `y₀ + 1 = 2^{a₀} * q₀` and `y₁ + 1 = 2^{a₁} * q₁` (`1 ≤ q₀, q₁`), the odd cofactors
   obey the exact Diophantine lock `2^{b₀ + a₁} * q₁ + 1 = 3^{a₀} * q₀ + 2^{b₀}`.
3. **`mersenne_single_halving_forces_next_climb_one` & `equal_cofactor_single_halving_no_climb`:**
   In Brox's extremal single-halving regime `b₀ = 1`, neither a pure Mersenne trough `q₀ = 1`
   nor any equal-cofactor step `q₁ = q₀` can climb by `a₁ ≥ 2` on the next circuit (`a₁ = 1` forced,
   using `2`-adic valuation mod `8` and Levi ben Gerson's `2^{1 + a₁} ≠ 3^{a₀} + 1`).
-/

namespace CollatzAnalytic.BiRadixBroxPeakTroughLock

open CollatzAnalytic.NoChristoffelCycles

private lemma allOddSteps_two_pow_dvd {a x : ℕ} (hodd : CollatzLean.AllOddSteps a x) :
    2 ^ a ∣ x + 1 := by
  have hrise := CollatzLean.steiner_rising_chain a x hodd
  have hcop : Nat.Coprime (2 ^ a) (3 ^ a) := (by decide : Nat.Coprime 2 3).pow a a
  exact hcop.dvd_of_dvd_mul_left ⟨CollatzLean.iterShortcut a x + 1, hrise.symm⟩

private lemma three_pow_odd_mod_eight : ∀ k : ℕ, 3 ^ (2 * k + 1) % 8 = 3
  | 0 => by decide
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Nat.mul_mod,
      three_pow_odd_mod_eight k]
    decide

private lemma two_pow_add_one_odd_pow_mod_eight {a : ℕ} (ha : a % 2 = 1) :
    (3 ^ a + 1) % 8 = 4 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  rw [hk, Nat.add_mod, three_pow_odd_mod_eight k]

private lemma three_pow_even_mod_four : ∀ k : ℕ, 3 ^ (2 * k) % 4 = 1
  | 0 => by decide
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, three_pow_even_mod_four k]
    decide

private lemma three_pow_even_add_one_mod_four {a : ℕ} (ha : a % 2 = 0) :
    (3 ^ a + 1) % 4 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  rw [hk, Nat.add_mod, three_pow_even_mod_four k]

/-- **Circuit Peak–Trough Exact Identity (`circuit_step_steiner_eq`):**
along a valid circuit `(a₀, b₀)` from `y₀` to `y₁ := iterShortcut (a₀ + b₀) y₀`,
`2 ^ a₀ * (2 ^ b₀ * y₁ + 1) = 3 ^ a₀ * (y₀ + 1)`. -/
theorem circuit_step_steiner_eq {a₀ b₀ y₀ : ℕ}
    (hodd : CollatzLean.AllOddSteps a₀ y₀)
    (heven : CollatzLean.AllEvenSteps b₀ (CollatzLean.iterShortcut a₀ y₀)) :
    2 ^ a₀ * (2 ^ b₀ * CollatzLean.iterShortcut (a₀ + b₀) y₀ + 1) = 3 ^ a₀ * (y₀ + 1) := by
  have hrise := CollatzLean.steiner_rising_chain a₀ y₀ hodd
  have hfall := CollatzLean.steiner_falling_chain b₀ (CollatzLean.iterShortcut a₀ y₀) heven
  rw [← CollatzLean.iterShortcut_add] at hfall
  calc 2 ^ a₀ * (2 ^ b₀ * CollatzLean.iterShortcut (a₀ + b₀) y₀ + 1)
      = 2 ^ a₀ * (CollatzLean.iterShortcut a₀ y₀ + 1) := by rw [hfall]
    _ = 3 ^ a₀ * (y₀ + 1) := hrise

/-- **Simultaneous `2^{a₁} * 3^{a₀}` Bi-Radix CRT Lock (`circuit_peak_trough_crt_dvd`):**
along two consecutive circuits `(a₀, b₀)` then `(a₁, b₁)` from `y₀` with `y₁ := iterShortcut (a₀ + b₀) y₀`,
`2 ^ a₁ ∣ y₁ + 1`, `3 ^ a₀ ∣ 2 ^ b₀ * y₁ + 1`, and `2 ^ a₁ * 3 ^ a₀ ∣ (y₁ + 1) * (2 ^ b₀ * y₁ + 1)`. -/
theorem circuit_peak_trough_crt_dvd {a₀ b₀ a₁ b₁ y₀ : ℕ} {rest : List (ℕ × ℕ)}
    (hv : CollatzLean.ValidCircuits ((a₀, b₀) :: (a₁, b₁) :: rest) y₀) :
    let y₁ := CollatzLean.iterShortcut (a₀ + b₀) y₀
    2 ^ a₁ ∣ y₁ + 1 ∧
    3 ^ a₀ ∣ 2 ^ b₀ * y₁ + 1 ∧
    2 ^ a₁ * 3 ^ a₀ ∣ (y₁ + 1) * (2 ^ b₀ * y₁ + 1) := by
  rcases hv with ⟨_, _, hodd₀, heven₀, hv₁⟩
  rcases hv₁ with ⟨_, _, hodd₁, _, _⟩
  set y₁ := CollatzLean.iterShortcut (a₀ + b₀) y₀
  have h2dvd : 2 ^ a₁ ∣ y₁ + 1 := allOddSteps_two_pow_dvd hodd₁
  have hid : 2 ^ a₀ * (2 ^ b₀ * y₁ + 1) = 3 ^ a₀ * (y₀ + 1) :=
    circuit_step_steiner_eq hodd₀ heven₀
  have hcop : Nat.Coprime (3 ^ a₀) (2 ^ a₀) := (by decide : Nat.Coprime 3 2).pow a₀ a₀
  have h3dvd : 3 ^ a₀ ∣ 2 ^ b₀ * y₁ + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨y₀ + 1, hid⟩
  exact ⟨h2dvd, h3dvd, Nat.mul_dvd_mul h2dvd h3dvd⟩

/-- **Circuit Cofactor Diophantine Lock (`circuit_cofactor_diophantine_eq`):**
writing `q₀ = (y₀ + 1) / 2 ^ a₀` and `q₁ = (y₁ + 1) / 2 ^ a₁`, we have
`1 ≤ q₀`, `1 ≤ q₁`, `y₀ + 1 = 2 ^ a₀ * q₀`, `y₁ + 1 = 2 ^ a₁ * q₁`, and
`2 ^ (b₀ + a₁) * q₁ + 1 = 3 ^ a₀ * q₀ + 2 ^ b₀`. -/
theorem circuit_cofactor_diophantine_eq {a₀ b₀ a₁ b₁ y₀ : ℕ} {rest : List (ℕ × ℕ)}
    (hv : CollatzLean.ValidCircuits ((a₀, b₀) :: (a₁, b₁) :: rest) y₀) :
    let y₁ := CollatzLean.iterShortcut (a₀ + b₀) y₀
    let q₀ := (y₀ + 1) / 2 ^ a₀
    let q₁ := (y₁ + 1) / 2 ^ a₁
    1 ≤ q₀ ∧ 1 ≤ q₁ ∧
    y₀ + 1 = 2 ^ a₀ * q₀ ∧ y₁ + 1 = 2 ^ a₁ * q₁ ∧
    2 ^ (b₀ + a₁) * q₁ + 1 = 3 ^ a₀ * q₀ + 2 ^ b₀ := by
  rcases hv with ⟨_, _, hodd₀, heven₀, hv₁⟩
  rcases hv₁ with ⟨_, _, hodd₁, _, _⟩
  set y₁ := CollatzLean.iterShortcut (a₀ + b₀) y₀
  set q₀ := (y₀ + 1) / 2 ^ a₀
  set q₁ := (y₁ + 1) / 2 ^ a₁
  have hdvd₀ : 2 ^ a₀ ∣ y₀ + 1 := allOddSteps_two_pow_dvd hodd₀
  have hdvd₁ : 2 ^ a₁ ∣ y₁ + 1 := allOddSteps_two_pow_dvd hodd₁
  have hy₀ : y₀ + 1 = 2 ^ a₀ * q₀ := by simpa [q₀] using (Nat.mul_div_cancel' hdvd₀).symm
  have hy₁ : y₁ + 1 = 2 ^ a₁ * q₁ := by simpa [q₁] using (Nat.mul_div_cancel' hdvd₁).symm
  have hq₀ : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₀) (Nat.two_pow_pos a₀)
  have hq₁ : 1 ≤ q₁ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₁) (Nat.two_pow_pos a₁)
  have hid := circuit_step_steiner_eq hodd₀ heven₀
  rw [hy₀] at hid
  have hre : 2 ^ a₀ * (2 ^ b₀ * y₁ + 1) = 2 ^ a₀ * (3 ^ a₀ * q₀) := by
    calc 2 ^ a₀ * (2 ^ b₀ * y₁ + 1) = 3 ^ a₀ * (2 ^ a₀ * q₀) := hid
      _ = 2 ^ a₀ * (3 ^ a₀ * q₀) := by ring
  have hcancel : 2 ^ b₀ * y₁ + 1 = 3 ^ a₀ * q₀ :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a₀) hre
  have heq : 2 ^ (b₀ + a₁) * q₁ + 1 = 3 ^ a₀ * q₀ + 2 ^ b₀ := by
    calc 2 ^ (b₀ + a₁) * q₁ + 1
        = 2 ^ b₀ * (2 ^ a₁ * q₁) + 1 := by rw [pow_add]; ring
      _ = 2 ^ b₀ * (y₁ + 1) + 1 := by rw [← hy₁]
      _ = (2 ^ b₀ * y₁ + 1) + 2 ^ b₀ := by ring
      _ = 3 ^ a₀ * q₀ + 2 ^ b₀ := by rw [hcancel]
  exact ⟨hq₀, hq₁, hy₀, hy₁, heq⟩

/-- **Mersenne Extremal Single-Halving Lock (`mersenne_single_halving_forces_next_climb_one`):**
whenever a valid circuit `(a₀, 1)` starts at a pure Mersenne trough `y₀ + 1 = 2 ^ a₀` (`q₀ = 1`)
and exits via a single halving `b₀ = 1`, we MUST have `a₀ % 2 = 1` AND the next climb collapses
to **`a₁ = 1`** (blocking Brox's `q_i = 1` cascade at every step!). -/
theorem mersenne_single_halving_forces_next_climb_one {a₀ a₁ b₁ y₀ : ℕ} {rest : List (ℕ × ℕ)}
    (hv : CollatzLean.ValidCircuits ((a₀, 1) :: (a₁, b₁) :: rest) y₀)
    (hmers : y₀ + 1 = 2 ^ a₀) :
    a₀ % 2 = 1 ∧ a₁ = 1 := by
  have ha₁ : 1 ≤ a₁ := hv.2.2.2.2.1
  obtain ⟨_, hq₁, hy₀, _, hdioph⟩ := circuit_cofactor_diophantine_eq hv
  set q₀ := (y₀ + 1) / 2 ^ a₀
  set q₁ := (CollatzLean.iterShortcut (a₀ + 1) y₀ + 1) / 2 ^ a₁
  have hq₀1 : q₀ = 1 := by
    have hmul : 2 ^ a₀ * q₀ = 2 ^ a₀ * 1 := by rw [← hy₀, hmers, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a₀) hmul
  rw [hq₀1, mul_one, pow_one] at hdioph
  have h2pow : 2 ^ (1 + a₁) * q₁ = 3 ^ a₀ + 1 := by omega
  have h4dvd : 4 ∣ 2 ^ (1 + a₁) * q₁ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha₁
    rw [show 1 + a₁ = 2 + k by omega, pow_add]
    exact ⟨2 ^ k * q₁, by norm_num; ring⟩
  have ha₀_odd : a₀ % 2 = 1 := by
    by_contra hev
    have ha₀_ev : a₀ % 2 = 0 := by omega
    have hmod4 := three_pow_even_add_one_mod_four ha₀_ev
    have hm4 : (2 ^ (1 + a₁) * q₁) % 4 = (3 ^ a₀ + 1) % 4 := congrArg (· % 4) h2pow
    obtain ⟨t, ht⟩ := h4dvd
    rw [ht, Nat.mul_mod_right] at hm4
    omega
  have ha₁_eq1 : a₁ = 1 := by
    by_contra hne1
    have ha₁_ge2 : 2 ≤ a₁ := by omega
    have h8dvd : 8 ∣ 2 ^ (1 + a₁) * q₁ := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha₁_ge2
      rw [show 1 + a₁ = 3 + k by omega, pow_add]
      exact ⟨2 ^ k * q₁, by norm_num; ring⟩
    have hm8 : (2 ^ (1 + a₁) * q₁) % 8 = (3 ^ a₀ + 1) % 8 := congrArg (· % 8) h2pow
    have hmod8 := two_pow_add_one_odd_pow_mod_eight ha₀_odd
    obtain ⟨t, ht⟩ := h8dvd
    rw [ht, Nat.mul_mod_right] at hm8
    omega
  exact ⟨ha₀_odd, ha₁_eq1⟩

/-- **Equal-Cofactor Single-Halving Lock via Levi ben Gerson (`equal_cofactor_single_halving_no_climb`):**
along `ValidCircuits ((a₀, 1) :: (a₁, b₁) :: rest) y₀`, if the odd cofactors coincide
(`q₀ = q₁`), then `a₁ = 1` (because `2 ≤ a₁` reduces to `q₀ = 1` and `2 ^ (1 + a₁) = 3 ^ a₀ + 1`,
contradicting `two_pow_ne_three_pow_add_one`). -/
theorem equal_cofactor_single_halving_no_climb {a₀ a₁ b₁ y₀ : ℕ} {rest : List (ℕ × ℕ)}
    (hv : CollatzLean.ValidCircuits ((a₀, 1) :: (a₁, b₁) :: rest) y₀)
    (heq_q : (y₀ + 1) / 2 ^ a₀ =
      (CollatzLean.iterShortcut (a₀ + 1) y₀ + 1) / 2 ^ a₁) :
    a₁ = 1 := by
  have ha₁ : 1 ≤ a₁ := hv.2.2.2.2.1
  obtain ⟨hq₀, _, _, _, hdioph⟩ := circuit_cofactor_diophantine_eq hv
  set q₀ := (y₀ + 1) / 2 ^ a₀
  have heq_q' : (CollatzLean.iterShortcut (a₀ + 1) y₀ + 1) / 2 ^ a₁ = q₀ := heq_q.symm
  rw [heq_q'] at hdioph
  have h1 : q₀ * (2 ^ (1 + a₁) - 3 ^ a₀) = 1 := by
    have h2 : q₀ * 2 ^ (1 + a₁) = q₀ * 3 ^ a₀ + 1 := by linarith
    rw [Nat.mul_sub, h2]
    omega
  have hq1 : q₀ = 1 := Nat.eq_one_of_dvd_one ⟨2 ^ (1 + a₁) - 3 ^ a₀, h1.symm⟩
  rw [hq1, Nat.one_mul] at h1
  have hpow : 2 ^ (1 + a₁) = 3 ^ a₀ + 1 := by omega
  by_contra hne1
  have h3 : 3 ≤ 1 + a₁ := by omega
  exact two_pow_ne_three_pow_add_one h3 a₀ hpow

private lemma allOddSteps_mul_two_pow_sub_one : ∀ (k m : ℕ), 1 ≤ m →
    CollatzLean.AllOddSteps k (m * 2 ^ k - 1)
  | 0, _, _ => trivial
  | k + 1, m, hm => by
    have hpos : 1 ≤ m * 2 ^ (k + 1) := by
      have := Nat.two_pow_pos (k + 1)
      nlinarith
    have hmod : (m * 2 ^ (k + 1) - 1) % 2 = 1 := by
      have hpow : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by rw [pow_succ']; ring
      omega
    have hstep : CollatzLean.shortcutStep (m * 2 ^ (k + 1) - 1) = (3 * m) * 2 ^ k - 1 := by
      have hid := CollatzLean.odd_shortcut_step_identity (m * 2 ^ (k + 1) - 1) hmod
      have hpow : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by rw [pow_succ']; ring
      let P := m * 2 ^ k
      have hP : 1 ≤ P := by change 1 ≤ m * 2 ^ k; have := Nat.two_pow_pos k; nlinarith
      change 2 * (CollatzLean.shortcutStep (m * 2 ^ (k + 1) - 1) + 1) = 3 * (m * 2 ^ (k + 1) - 1 + 1) at hid
      rw [hpow] at hid ⊢
      change 2 * (CollatzLean.shortcutStep (2 * P - 1) + 1) = 3 * (2 * P - 1 + 1) at hid
      rw [Nat.mul_assoc]
      change CollatzLean.shortcutStep (2 * P - 1) = 3 * P - 1
      omega
    refine ⟨hmod, ?_⟩
    rw [hstep]
    exact allOddSteps_mul_two_pow_sub_one k (3 * m) (by omega)

/-- Non-vacuity (`> 2^27`): exercises `mersenne_single_halving_forces_next_climb_one` on
`y₀ = 2 ^ 29 - 1 > 2 ^ 27` (`a₀ = 29`, `b₀ = 1`, forcing `a₁ = 1`). -/
example :
    2 ^ 27 < 2 ^ 29 - 1 ∧
    CollatzLean.AllOddSteps 29 (2 ^ 29 - 1) ∧
    (3 ^ 29 - 1) % 4 = 2 ∧
    ((3 ^ 29 + 1) / 2) % 4 = 2 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  simpa using allOddSteps_mul_two_pow_sub_one 29 1 (by decide)

end CollatzAnalytic.BiRadixBroxPeakTroughLock

#print axioms CollatzAnalytic.BiRadixBroxPeakTroughLock.circuit_step_steiner_eq
#print axioms CollatzAnalytic.BiRadixBroxPeakTroughLock.circuit_peak_trough_crt_dvd
#print axioms CollatzAnalytic.BiRadixBroxPeakTroughLock.circuit_cofactor_diophantine_eq
#print axioms CollatzAnalytic.BiRadixBroxPeakTroughLock.mersenne_single_halving_forces_next_climb_one
#print axioms CollatzAnalytic.BiRadixBroxPeakTroughLock.equal_cofactor_single_halving_no_climb
