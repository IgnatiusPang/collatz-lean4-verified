import CollatzSynthesis.ErdosBase3MomentBarrier
import CollatzSynthesis.OverflowOutputSurjectivityBarrier

/-!
# Wall 1: fixed-depth trit barrier for Erdős's `2^H` base-3 problem

Erdős (1979) asked whether `2^H` is free of the digit `2` in base `3` only for `H ∈ {0, 2, 8}`.
Odd `H` is closed in this repository (`erdos_two_pow_odd_H_digit_two_via_stokes_neg_one`); even
`H` is open.  This module proves that **no analysis of a fixed number `k` of low trits** — the tree
of residues `2^H mod 3^k` whose low `k` trits lie in `{0, 1}` — can decide the even case, for any
`k` (lab `simulations/discovery/erdos_mod3k_even_H_lab.py`).

* **`two_pow_window_recurs`:** the low-`k` window of `2^h` recurs at arbitrarily large exponents of
  the same parity (`H = h + 2·φ(3^k)·m`).
* **`erdos_fixed_depth_trit_barrier`:** for every depth `k` and bound `H₀` there is an even
  `H ≥ H₀` whose low `k` trits avoid the digit `2` (they are `1, 0, …, 0`).
* **`erdos_fixed_depth_every_pattern_realised`:** every trit pattern `d` with `d 0 = 1` and
  `d i ≤ 1` is the low-`k` window of `2^H` for arbitrarily large even `H` (uses that `2` is a
  primitive root modulo `3^k`).  Distinct patterns have distinct residues, so at depth `k` at least
  `2^(k-1)` classes of `H` survive, each unbounded: the survivor tree never dies.
* **`erdos_window_predicate_blind`:** a predicate on `H` that factors through `2^H mod 3^k` and
  holds at some `h` (e.g. `h ∈ {0, 2, 8}`) holds at arbitrarily large `H` of the same parity; it
  cannot separate `{0, 2, 8}` from the rest.
* **`erdos_fixed_depth_window_insufficient`:** `H = 6` passes the depth-`3` test (`2^6 = 2101₃`,
  low trits `1, 0, 1`) and still has a digit `2` at position `3`.
* **`erdos_fixed_depth_trit_barrier_above_two_pow_27`:** explicit instance `H = 2·3^17 > 2^27` at
  depth `18`.
* **`four_pow_base4_digit_ne_two`:** `(2, 4)` foil — every digit of `4^j = 2^(2j)` in base `4` is
  `0` or `1`, so the base-`4` analogue of Erdős's statement is false.

**Difference from `B-32` and `B-31`.**  `B-32` (`erdos_base3_stokes_moment_barrier`) is about
arguments that ignore the south boundary: its fake witnesses `repunit3 (2^j)` are *not* powers of
two.  Here every witness is a genuine power `2^H` with `H` even, so the south boundary and the
`X = -1` datum `lowest trit = (-1)^H` are fully respected; what is blind is the truncation to a
fixed depth.  `B-31` (`overflow_output_surjective`) applies the same primitive-root lemma to the
Collatz overflow hand-off `iterSyracuse t (2^W u + r₀)`, a statement about Syracuse orbits, not
about trits of `2^H`.  The `B-32` ledger row mentions the `2^(k-1)` surviving classes only as a lab
count for small `k`; the statements below are the `∀ k` theorems.

**Foils.**  `(2, 4)`: `four_pow_base4_digit_ne_two`.  The `+1`/`-1`, `ℤ[1/6]` ghost and `5n + 1`
foils do not apply (no `+1` term, no orbit).  Density: the survivor density
`(1/2)(2/3)^(k-1) → 0` is not emptiness — at every `k` the survivor set is unbounded.

**Escape direction.**  Couple the low window with the top (archimedean) trits: `2^H < 3^L` fixes
the leading trits through `H·log 2 / log 3`, a constraint no residue modulo `3^k` sees; or prove a
lifting statement uniform in `k` (depth growing with `H`).
-/

namespace CollatzSynthesis

open CollatzLean

/-! ### 1. Trits below position `k` depend only on the residue modulo `3^k` -/

/-- The trit at position `i < k` is a function of the residue modulo `3 ^ k`. -/
theorem trit_eq_of_mod_three_pow_eq {a b k i : ℕ} (h : a % 3 ^ k = b % 3 ^ k) (hi : i < k) :
    a / 3 ^ i % 3 = b / 3 ^ i % 3 := by
  have key : ∀ n : ℕ, n / 3 ^ i % 3 = n % 3 ^ k / 3 ^ i % 3 := by
    intro n
    have hk : 3 ^ k = 3 ^ i * 3 ^ (k - i) := by rw [← pow_add]; congr 1; omega
    have h3 : 3 ∣ 3 ^ (k - i) := dvd_pow_self 3 (by omega)
    rw [hk, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h3]
  rw [key a, key b, h]

private theorem two_pow_totient_mul_mod (k m : ℕ) :
    2 ^ (Nat.totient (3 ^ k) * m) % 3 ^ k = 1 % 3 ^ k := by
  have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by decide)
  have h := (Nat.ModEq.pow_totient hcop).pow m
  rw [one_pow, ← pow_mul] at h
  exact h

private theorem even_of_two_pow_mod_three {H : ℕ} (h : 2 ^ H % 3 = 1) : Even H := by
  rcases Nat.even_or_odd H with he | ⟨m, rfl⟩
  · exact he
  · exfalso
    have h4 : 4 ^ m % 3 = 1 := by rw [Nat.pow_mod]; simp
    rw [pow_succ, pow_mul, Nat.mul_mod] at h
    norm_num [h4] at h

/-! ### 2. Recurrence of every low-`k` window -/

/-- **Window recurrence.**  For every depth `k`, exponent `h` and bound `H₀` there is `H ≥ H₀` of
the same parity as `h` with `2 ^ H ≡ 2 ^ h (mod 3 ^ k)`. -/
theorem two_pow_window_recurs (k h H₀ : ℕ) :
    ∃ H : ℕ, H₀ ≤ H ∧ H % 2 = h % 2 ∧ 2 ^ H % 3 ^ k = 2 ^ h % 3 ^ k := by
  have hφ : 0 < Nat.totient (3 ^ k) := Nat.totient_pos.mpr (by positivity)
  refine ⟨h + Nat.totient (3 ^ k) * (2 * H₀), ?_, ?_, ?_⟩
  · have : H₀ ≤ Nat.totient (3 ^ k) * (2 * H₀) := by nlinarith
    omega
  · have : Nat.totient (3 ^ k) * (2 * H₀) = 2 * (Nat.totient (3 ^ k) * H₀) := by ring
    omega
  · rw [pow_add, Nat.mul_mod, two_pow_totient_mul_mod, ← Nat.mul_mod, mul_one]

/-- **Fixed-depth trit barrier.**  For every depth `k` and every bound `H₀` there is an even
`H ≥ H₀` such that none of the `k` lowest trits of `2 ^ H` is the digit `2`.  Hence the set of even
`H` passing any fixed-depth `{0, 1}`-trit test is unbounded, while the conjectured true set is
`{0, 2, 8}`. -/
theorem erdos_fixed_depth_trit_barrier (k H₀ : ℕ) :
    ∃ H : ℕ, H₀ ≤ H ∧ Even H ∧ ∀ i < k, 2 ^ H / 3 ^ i % 3 ≠ 2 := by
  obtain ⟨H, hH, hpar, hmod⟩ := two_pow_window_recurs k 0 H₀
  refine ⟨H, hH, Nat.even_iff.mpr (by simpa using hpar), fun i hi => ?_⟩
  rw [trit_eq_of_mod_three_pow_eq hmod hi, pow_zero]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · rw [Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]
    simp

/-- **Window-predicate blindness.**  A predicate `P` on exponents that depends only on
`2 ^ H mod 3 ^ k` and holds at one exponent `h` holds at arbitrarily large exponents of the same
parity.  With `h ∈ {0, 2, 8}`: no such predicate separates the digit-`2`-free exponents from
arbitrarily large even `H`. -/
theorem erdos_window_predicate_blind (k : ℕ) (P : ℕ → Prop)
    (hP : ∀ H H' : ℕ, 2 ^ H % 3 ^ k = 2 ^ H' % 3 ^ k → (P H ↔ P H'))
    (h : ℕ) (hh : P h) (H₀ : ℕ) :
    ∃ H : ℕ, H₀ ≤ H ∧ H % 2 = h % 2 ∧ P H := by
  obtain ⟨H, hH, hpar, hmod⟩ := two_pow_window_recurs k h H₀
  exact ⟨H, hH, hpar, (hP H h hmod).mpr hh⟩

/-- The three sporadic exponents: a window predicate true at `0`, `2` or `8` is true at
arbitrarily large even exponents. -/
theorem erdos_window_predicate_blind_sporadic (k : ℕ) (P : ℕ → Prop)
    (hP : ∀ H H' : ℕ, 2 ^ H % 3 ^ k = 2 ^ H' % 3 ^ k → (P H ↔ P H'))
    (hh : P 0 ∨ P 2 ∨ P 8) (H₀ : ℕ) :
    ∃ H : ℕ, H₀ ≤ H ∧ Even H ∧ P H := by
  rcases hh with h | h | h
  · obtain ⟨H, h1, h2, h3⟩ := erdos_window_predicate_blind k P hP 0 h H₀
    exact ⟨H, h1, Nat.even_iff.mpr (by simpa using h2), h3⟩
  · obtain ⟨H, h1, h2, h3⟩ := erdos_window_predicate_blind k P hP 2 h H₀
    exact ⟨H, h1, Nat.even_iff.mpr (by simpa using h2), h3⟩
  · obtain ⟨H, h1, h2, h3⟩ := erdos_window_predicate_blind k P hP 8 h H₀
    exact ⟨H, h1, Nat.even_iff.mpr (by simpa using h2), h3⟩

/-! ### 3. Every `{0, 1}` pattern with lowest trit `1` is realised -/

/-- Any prescribed sequence of trits is the low-`k` window of some natural number. -/
private theorem exists_nat_with_trits (d : ℕ → ℕ) (hd : ∀ i, d i < 3) (k : ℕ) :
    ∃ b : ℕ, ∀ i < k, b / 3 ^ i % 3 = d i := by
  induction k with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    have hpos : 0 < 3 ^ k := by positivity
    refine ⟨b % 3 ^ k + 3 ^ k * d k, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hmod : (b % 3 ^ k + 3 ^ k * d k) % 3 ^ k = b % 3 ^ k := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      rw [trit_eq_of_mod_three_pow_eq hmod hlt]
      exact hb i hlt
    · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt _ hpos), zero_add]
      exact Nat.mod_eq_of_lt (hd i)

/-- **Every unit residue is a window of `2 ^ H` for arbitrarily large `H`.**  Restatement of the
primitive-root lemma `two_pow_mul_hits_every_unit_class_mod_three_pow` for trits, with the parity
of `H` read off from `b mod 3`. -/
theorem two_pow_hits_every_window (k b : ℕ) (hb : b % 3 = 1) (H₀ : ℕ) :
    ∃ H : ℕ, H₀ ≤ H ∧ Even H ∧ ∀ i < k, 2 ^ H / 3 ^ i % 3 = b / 3 ^ i % 3 := by
  obtain ⟨H, hH, hmod⟩ :=
    two_pow_mul_hits_every_unit_class_mod_three_pow (k + 1) 1 b (by decide) (by omega) H₀
  rw [mul_one] at hmod
  have h0 := trit_eq_of_mod_three_pow_eq hmod (Nat.succ_pos k)
  simp only [pow_zero, Nat.div_one] at h0
  exact ⟨H, hH, even_of_two_pow_mod_three (h0.trans hb),
    fun i hi => trit_eq_of_mod_three_pow_eq hmod (Nat.lt_succ_of_lt hi)⟩

/-- **Every admissible pattern survives at every depth.**  For every depth `k`, every digit
pattern `d` with lowest trit `d 0 = 1` and all trits in `{0, 1}`, and every bound `H₀`, there is an
even `H ≥ H₀` whose `k` lowest trits are exactly `d 0, …, d (k - 1)`.  The `2 ^ (k - 1)` patterns
give `2 ^ (k - 1)` pairwise distinct residues `2 ^ H mod 3 ^ k`, so that many classes of `H`
survive the depth-`k` test, each unbounded; in particular no class dies at any deeper level. -/
theorem erdos_fixed_depth_every_pattern_realised (k : ℕ) (d : ℕ → ℕ) (h0 : d 0 = 1)
    (hd : ∀ i, d i ≤ 1) (H₀ : ℕ) :
    ∃ H : ℕ, H₀ ≤ H ∧ Even H ∧ (∀ i < k, 2 ^ H / 3 ^ i % 3 = d i) ∧
      ∀ i < k, 2 ^ H / 3 ^ i % 3 ≠ 2 := by
  obtain ⟨b, hb⟩ := exists_nat_with_trits d (fun i => by have := hd i; omega) (k + 1)
  have hb0 : b % 3 = 1 := by
    have := hb 0 (Nat.succ_pos k)
    simpa [h0] using this
  obtain ⟨H, hH, hev, htr⟩ := two_pow_hits_every_window k b hb0 H₀
  have hpat : ∀ i < k, 2 ^ H / 3 ^ i % 3 = d i := fun i hi =>
    (htr i hi).trans (hb i (Nat.lt_succ_of_lt hi))
  exact ⟨H, hH, hev, hpat, fun i hi => by have := hpat i hi; have := hd i; omega⟩

/-! ### 4. The window is genuinely insufficient, and non-vacuity above `2 ^ 27` -/

/-- **The fixed-depth test has false positives.**  `2 ^ 6 = 64 = 2101₃`: the three lowest trits
`1, 0, 1` avoid the digit `2` (so `H = 6` survives depth `3`, as does every `H ≡ 6 (mod 18)`), but
the trit at position `3` is `2`. -/
theorem erdos_fixed_depth_window_insufficient :
    (∀ i < 3, 2 ^ 6 / 3 ^ i % 3 ≠ 2) ∧ 2 ^ 6 / 3 ^ 3 % 3 = 2 ∧ 1 ≤ base3Count2 (2 ^ 6) :=
  ⟨by decide, by decide, base3Count2_pos_of_digit 3 (2 ^ 6) (by decide)⟩

example : ∃ H : ℕ, Even H ∧ (∀ i < 3, 2 ^ H / 3 ^ i % 3 ≠ 2) ∧ ∃ j, 2 ^ H / 3 ^ j % 3 = 2 :=
  ⟨6, by decide, by decide, 3, by decide⟩

/-- `2 ^ (2 * 3 ^ n) ≡ 1 (mod 3 ^ (n + 1))`: the explicit period of the window. -/
theorem two_pow_two_mul_three_pow_mod (n : ℕ) :
    2 ^ (2 * 3 ^ n) % 3 ^ (n + 1) = 1 % 3 ^ (n + 1) := by
  have h := two_pow_totient_mul_mod (n + 1) 1
  rwa [mul_one, Nat.totient_prime_pow_succ Nat.prime_three, mul_comm] at h

/-- The pure-period family: the `n + 1` lowest trits of `2 ^ (2 * 3 ^ n)` are `1, 0, …, 0`. -/
theorem two_pow_two_mul_three_pow_trits (n i : ℕ) (hi : i < n + 1) :
    2 ^ (2 * 3 ^ n) / 3 ^ i % 3 ≠ 2 := by
  have hmod : 2 ^ (2 * 3 ^ n) % 3 ^ (n + 1) = 2 ^ 0 % 3 ^ (n + 1) :=
    two_pow_two_mul_three_pow_mod n
  rw [trit_eq_of_mod_three_pow_eq hmod hi, pow_zero]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · rw [Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]
    simp

/-- **Non-vacuity above `2 ^ 27`.**  The explicit even exponent `H = 2 * 3 ^ 17 = 258280326`
exceeds `2 ^ 27 = 134217728` and its `18` lowest trits avoid the digit `2` (`2 ^ H` itself is never
evaluated). -/
theorem erdos_fixed_depth_trit_barrier_above_two_pow_27 :
    2 ^ 27 < 2 * 3 ^ 17 ∧ Even (2 * 3 ^ 17) ∧
      ∀ i < 18, 2 ^ (2 * 3 ^ 17) / 3 ^ i % 3 ≠ 2 :=
  ⟨by decide, even_two_mul _, fun i hi => two_pow_two_mul_three_pow_trits 17 i hi⟩

example : ∃ H : ℕ, 2 ^ 27 < H ∧ Even H ∧ ∀ i < 18, 2 ^ H / 3 ^ i % 3 ≠ 2 :=
  ⟨2 * 3 ^ 17, erdos_fixed_depth_trit_barrier_above_two_pow_27⟩

/-! ### 5. The `(2, 4)` foil -/

/-- **`(2, 4)` foil.**  Every base-`4` digit of `4 ^ j = 2 ^ (2 * j)` is `0` or `1` (never `2`), at
every position and for every `j`: the base-`4` analogue of Erdős's statement fails for all even
exponents.  A proof of the base-`3` statement must therefore use `3`, not merely "a base coprime
to nothing"; the fixed-depth window is uninformative in both bases. -/
theorem four_pow_base4_digit_ne_two (j i : ℕ) : 2 ^ (2 * j) / 4 ^ i % 4 ≠ 2 := by
  have h4 : (2 : ℕ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  rw [h4]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [Nat.pow_div hlt.le (by decide)]
    obtain ⟨c, hc⟩ : ∃ c, j - i = c + 1 := ⟨j - i - 1, by omega⟩
    rw [hc, pow_succ, Nat.mul_mod_left]
    decide
  · rw [Nat.div_self (by positivity)]
    decide
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hgt)]
    decide

end CollatzSynthesis

#print axioms CollatzSynthesis.trit_eq_of_mod_three_pow_eq
#print axioms CollatzSynthesis.two_pow_window_recurs
#print axioms CollatzSynthesis.erdos_fixed_depth_trit_barrier
#print axioms CollatzSynthesis.erdos_window_predicate_blind
#print axioms CollatzSynthesis.erdos_window_predicate_blind_sporadic
#print axioms CollatzSynthesis.two_pow_hits_every_window
#print axioms CollatzSynthesis.erdos_fixed_depth_every_pattern_realised
#print axioms CollatzSynthesis.erdos_fixed_depth_window_insufficient
#print axioms CollatzSynthesis.two_pow_two_mul_three_pow_mod
#print axioms CollatzSynthesis.two_pow_two_mul_three_pow_trits
#print axioms CollatzSynthesis.erdos_fixed_depth_trit_barrier_above_two_pow_27
#print axioms CollatzSynthesis.four_pow_base4_digit_ne_two
