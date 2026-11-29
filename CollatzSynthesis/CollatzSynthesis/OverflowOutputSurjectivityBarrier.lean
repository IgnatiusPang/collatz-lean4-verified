import CollatzLean.OverflowCarryTransducer
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# Phase 65 Wall 3: Barrier `B-31` — overflow-output surjectivity

The overflow carry transducer (`CollatzLean.overflow_carry_transfer`) writes the post-overflow
state of `n = 2 ^ W * u + r0` at the first overflow step `t` of the window residue `r0` as
`oddPart (3 ^ t * u + q)` with `q = 2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (…)`, `3 ∤ q`.
A bidirectional `(2, 3)` automaton couples the forward `mod 2 ^ W` window with a backward
`3 ^ k`-adic ancestor filter on that output.  This file proves that such a coupling is blind:

* **`two_pow_mul_hits_every_unit_class_mod_three_pow`:** `2` is a primitive root modulo `3 ^ t`,
  so for `3 ∤ a`, `3 ∤ b` there are arbitrarily large `e` with `2 ^ e * a ≡ b (mod 3 ^ t)`.
* **`overflow_output_surjective` (`B-31`):** for every window `W`, every residue `r0` at its first
  overflow step `t`, every odd target `N` prime to `3` and every bound `B` there is an upper block
  `u ≥ B` with `iterSyracuse t (2 ^ W * u + r0) = N`.
* **`overflow_output_reaches_every_odd_mersenne`:** in particular every odd-exponent Mersenne
  number `2 ^ (2 * k + 1) - 1` is a post-overflow state of every odd window residue, from a start
  above `2 ^ 27`.

**Foils.** The proof uses exactly the `3n + 1` structure: the upper term `3 ^ t * u` vanishes
modulo `3 ^ t`, so only the unit class of `q` has to be matched by `2 ^ e * N`.  For `5n + 1` the
upper term is `5 ^ t * u`, which does not vanish modulo `3 ^ t` (the relevant modulus becomes
`5 ^ t`, where `2` is again a primitive root but the admissible targets are those prime to `5`);
for `3n - 1` the sign of `q` flips (`3 ^ t * u - q`), changing which `e` realise a target.  The
statement is an existence result over unboundedly large `u`; it says nothing about density
(Density-`1` foil) and is realised by genuine `u : ℕ`, not by `ℤ[1/6]` ghosts.
-/

namespace CollatzSynthesis

open CollatzLean

/-- The multiplicative order of `2` modulo `3 ^ (n + 1)` is `2 * 3 ^ n = φ (3 ^ (n + 1))`. -/
private theorem orderOf_two_zmod_three_pow (n : ℕ) :
    orderOf (2 : ZMod (3 ^ (n + 1))) = 2 * 3 ^ n := by
  have h4 : orderOf ((2 : ZMod (3 ^ (n + 1))) ^ 2) = 3 ^ n := by
    have h := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) n
    have e : (1 + ((3 : ℕ) : ZMod (3 ^ (n + 1)))) = (2 : ZMod (3 ^ (n + 1))) ^ 2 := by
      push_cast; norm_num
    rwa [e] at h
  have hdvd1 : 3 ^ n ∣ orderOf (2 : ZMod (3 ^ (n + 1))) := h4 ▸ orderOf_pow_dvd 2
  have hdvd2 : orderOf (2 : ZMod (3 ^ (n + 1))) ∣ 2 * 3 ^ n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, ← h4]
    exact pow_orderOf_eq_one _
  obtain ⟨c, hc⟩ := hdvd1
  have hc2 : c ∣ 2 := by
    rw [hc, mul_comm 2] at hdvd2
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd2
  rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with rfl | rfl
  · exfalso
    have h1 : (2 : ZMod (3 ^ (n + 1))) ^ (3 ^ n) = 1 := by
      have h := pow_orderOf_eq_one (2 : ZMod (3 ^ (n + 1)))
      rwa [hc, mul_one] at h
    have h2 := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)) h1
    simp only [map_pow, map_one, map_ofNat] at h2
    have h3 : (2 : ZMod 3) = -1 := by decide
    rw [h3, Odd.neg_one_pow (Odd.pow (by decide))] at h2
    exact absurd h2 (by decide)
  · rw [hc, mul_comm]

private theorem coprime_three_pow_of_mod (t a : ℕ) (ha : a % 3 ≠ 0) : Nat.Coprime a (3 ^ t) :=
  Nat.Coprime.pow_right t
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm

/-- Existence form of the primitive-root lemma (no lower bound on the exponent). -/
private theorem exists_two_pow_mul_modEq (t a b : ℕ) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ∃ e : ℕ, (2 ^ e * a) % 3 ^ t = b % 3 ^ t := by
  rcases t with _ | n
  · exact ⟨0, by simp [Nat.mod_one]⟩
  · set g : (ZMod (3 ^ (n + 1)))ˣ :=
      ZMod.unitOfCoprime 2 (coprime_three_pow_of_mod (n + 1) 2 (by norm_num)) with hg
    set ua : (ZMod (3 ^ (n + 1)))ˣ :=
      ZMod.unitOfCoprime a (coprime_three_pow_of_mod (n + 1) a ha) with hua
    set ub : (ZMod (3 ^ (n + 1)))ˣ :=
      ZMod.unitOfCoprime b (coprime_three_pow_of_mod (n + 1) b hb) with hub
    have hord : orderOf g = Nat.card (ZMod (3 ^ (n + 1)))ˣ := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ Nat.prime_three, ← orderOf_units, hg,
        ZMod.coe_unitOfCoprime]
      simpa [mul_comm] using orderOf_two_zmod_three_pow n
    have htop : Subgroup.zpowers g = ⊤ := by
      rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hord]
    have hmem : ub * ua⁻¹ ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top _
    rw [← mem_powers_iff_mem_zpowers] at hmem
    obtain ⟨e, he⟩ := hmem
    refine ⟨e, ?_⟩
    have he' : g ^ e * ua = ub := by
      change g ^ e = ub * ua⁻¹ at he
      rw [he, inv_mul_cancel_right]
    have hcoe := congrArg (fun x : (ZMod (3 ^ (n + 1)))ˣ => (x : ZMod (3 ^ (n + 1)))) he'
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hg, hua, hub,
      ZMod.coe_unitOfCoprime] at hcoe
    have hcast : ((2 ^ e * a : ℕ) : ZMod (3 ^ (n + 1))) = ((b : ℕ) : ZMod (3 ^ (n + 1))) := by
      push_cast
      exact hcoe
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

/-- **`2` is a primitive root modulo every power of `3`.**  For `a`, `b` prime to `3` and every
bound `E` there is an exponent `e ≥ E` with `2 ^ e * a ≡ b (mod 3 ^ t)`. -/
theorem two_pow_mul_hits_every_unit_class_mod_three_pow (t a b : ℕ)
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (E : ℕ) :
    ∃ e : ℕ, E ≤ e ∧ (2 ^ e * a) % 3 ^ t = b % 3 ^ t := by
  obtain ⟨e0, he0⟩ := exists_two_pow_mul_modEq t a b ha hb
  have hφ : 0 < Nat.totient (3 ^ t) := Nat.totient_pos.mpr (by positivity)
  have hper : 2 ^ Nat.totient (3 ^ t) ≡ 1 [MOD 3 ^ t] :=
    Nat.ModEq.pow_totient (coprime_three_pow_of_mod t 2 (by norm_num))
  refine ⟨e0 + Nat.totient (3 ^ t) * E, ?_, ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_left E hφ) (Nat.le_add_left _ _)
  · have h1 : (2 ^ Nat.totient (3 ^ t)) ^ E ≡ 1 [MOD 3 ^ t] := by
      simpa using hper.pow E
    have h2 : 2 ^ (e0 + Nat.totient (3 ^ t) * E) * a ≡ 2 ^ e0 * a [MOD 3 ^ t] := by
      have h3 : 2 ^ (e0 + Nat.totient (3 ^ t) * E) * a =
          (2 ^ Nat.totient (3 ^ t)) ^ E * (2 ^ e0 * a) := by
        rw [pow_add, pow_mul]
        ring
      rw [h3]
      simpa using h1.mul_right (2 ^ e0 * a)
    exact h2.trans he0

/-- **Barrier `B-31` (`overflow_output_surjective`).**  For every window `W`, every residue `r0`
at its first overflow step `t`, and every odd target `N` prime to `3` (in particular every
Mersenne number `2 ^ B - 1` with `B` odd and every Pre-Mersenne Whip seed), there are arbitrarily
large upper blocks `u` whose post-overflow state `iterSyracuse t (2 ^ W * u + r0)` is exactly `N`.

Hence no potential or pruning rule that depends only on the pair
`(r0 mod 2 ^ W, output mod 3 ^ k)` — the forward `mod 2 ^ W` window coupled with the backward
`3 ^ k`-adic ancestor filter — can exclude any such target for all `u`.

**Minimum escape direction.**  Constrain the joint pair `(e, u mod 2 ^ (e + 1))` where
`e = v₂ (3 ^ t * u + q)` and `q = 2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (…)`, i.e. track
the `2`-adic valuation of the carry transfer, not residues alone.

**Honest scale caveat.**  The realising `u = (2 ^ e * N - q) / 3 ^ t` are typically astronomically
large: e.g. for `r0 = 27`, `W = 16` and target `2 ^ 29 - 1` the least admissible exponent is
`e = 231445`.  The barrier kills residue-only rules uniformly in `u`; it does not bound small `u`.

**Foils.**  For `5n + 1` the upper term is `5 ^ t * u`, which does not vanish modulo `3 ^ t`; for
`3n - 1` the sign of `q` flips. -/
theorem overflow_output_surjective (W t r0 : ℕ) (ht : 1 ≤ t)
    (hprev : sumSyracuseVal (t - 1) r0 < W) (hover : W ≤ sumSyracuseVal t r0)
    (N : ℕ) (hodd : N % 2 = 1) (h3 : N % 3 ≠ 0) (B : ℕ) :
    ∃ u : ℕ, B ≤ u ∧ iterSyracuse t (2 ^ W * u + r0) = N := by
  set q : ℕ := 2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0) with hq
  have hq3 : q % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ 2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0) :=
      Nat.dvd_of_mod_eq_zero h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd with h2 | hs
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
      omega
    · exact syracuseStep_coprime_three _ (Nat.mod_eq_zero_of_dvd hs)
  obtain ⟨e, heE, hmod⟩ :=
    two_pow_mul_hits_every_unit_class_mod_three_pow t N q h3 hq3 (q + 3 ^ t * B)
  have hpow : e < 2 ^ e := Nat.lt_two_pow_self
  have hN : 1 ≤ N := by omega
  have hbig : q + 3 ^ t * B ≤ 2 ^ e * N :=
    le_trans (le_trans heE hpow.le) (Nat.le_mul_of_pos_right _ hN)
  have hdvd : 3 ^ t ∣ 2 ^ e * N - q :=
    (Nat.modEq_iff_dvd' (by omega)).mp (Nat.ModEq.symm hmod)
  obtain ⟨u, hu⟩ := hdvd
  have hsum : 3 ^ t * u + q = 2 ^ e * N := by omega
  refine ⟨u, ?_, ?_⟩
  · have h3pos : 0 < 3 ^ t := by positivity
    have hle : 3 ^ t * B ≤ 3 ^ t * u := by omega
    exact Nat.le_of_mul_le_mul_left hle h3pos
  · rw [overflow_carry_transfer W t r0 u ht hprev hover, ← hq, hsum]
    exact oddPart_two_pow_mul_odd_62 e N hodd

/-- **Every odd-exponent Mersenne number is a post-overflow state of every odd window residue.**
For every window `W ≥ 1`, odd residue `r0` and `k`, some start `n = 2 ^ W * u + r0 > 2 ^ 27`
reaches `2 ^ (2 * k + 1) - 1` exactly at the first overflow step `t ≤ W` of `r0`. -/
theorem overflow_output_reaches_every_odd_mersenne (W r0 : ℕ) (hW : 1 ≤ W) (hr : r0 % 2 = 1)
    (k : ℕ) :
    ∃ t, 1 ≤ t ∧ t ≤ W ∧ ∃ u, 134217728 < 2 ^ W * u + r0 ∧
      iterSyracuse t (2 ^ W * u + r0) = 2 ^ (2 * k + 1) - 1 := by
  obtain ⟨t, ht1, htW, hprev, hover⟩ := exists_first_overflow r0 W hW hr
  have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h4mod : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    simp
  have hexp : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num [mul_comm]
  obtain ⟨u, hu, hiter⟩ := overflow_output_surjective W t r0 ht1 hprev hover
    (2 ^ (2 * k + 1) - 1) (by omega) (by omega) 134217729
  refine ⟨t, ht1, htW, u, ?_, hiter⟩
  have h2W : 0 < 2 ^ W := by positivity
  have hle : u ≤ 2 ^ W * u := Nat.le_mul_of_pos_left u h2W
  omega

/-- **Non-vacuity witness.**  At `W = 16`, `r0 = 27`, `k = 14` the corollary produces a start
above `2 ^ 27` whose first-overflow state is the Mersenne number `2 ^ 29 - 1 = 536870911 > 2 ^ 27`
(the hypotheses `1 ≤ W`, `r0 % 2 = 1` are satisfiable and the target lies above the sieve floor). -/
example :
    (∃ t, 1 ≤ t ∧ t ≤ 16 ∧ ∃ u, 134217728 < 2 ^ 16 * u + 27 ∧
      iterSyracuse t (2 ^ 16 * u + 27) = 2 ^ (2 * 14 + 1) - 1) ∧
    2 ^ (2 * 14 + 1) - 1 = 536870911 ∧ 134217728 < 536870911 :=
  ⟨overflow_output_reaches_every_odd_mersenne 16 27 (by norm_num) (by norm_num) 14,
    by norm_num, by norm_num⟩

end CollatzSynthesis
