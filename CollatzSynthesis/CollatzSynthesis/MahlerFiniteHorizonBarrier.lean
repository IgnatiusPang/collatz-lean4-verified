import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Wall 6: finite-horizon barrier for Mahler's `Z`-numbers

A `Z`-number (Mahler 1968) is a real `ξ > 0` with `Int.fract ((3/2)^k * ξ) < 1/2` for every `k`.
Mahler's conjecture says none exist. This file records what a *bounded* window can and cannot
see.

**Barrier (Side B).** For every horizon `N` and every threshold `X₀` there is `ξ > X₀` meeting
the first `N` conditions (`zHorizon_unbounded`). Consequently any statement that follows from the
first `N` conditions alone is satisfied by arbitrarily large `ξ` and so cannot be contradictory
(`no_finite_horizon_consequence_refutes`, `no_finite_horizon_refutation`).

**Honesty about depth.** The witness is `ξ = 2^N * j`, for which `(3/2)^k * ξ` is an integer for
`k ≤ N`. This is an elementary observation, recorded only to close off bounded-window attacks; it
is not a deep result. The family says nothing about the conjecture itself: `2^N` fails at the
explicit later step `k = N + 1`, where the fractional part is exactly `1/2`
(`two_pow_fract_at_succ`). A non-integer variant with non-zero fractional parts
(`zHorizon_nonInteger_unbounded`) and an opposite-window variant (`oppositeWindow_unbounded`) are
equally elementary.

**What the barrier does not say (Side A is not empty).** The lab
`simulations/discovery/mahler_z_number_window_lab.py` shows that fixed windows *do* prune:

* on a bounded range the survivors die at a finite horizon (`ξ ∈ [1, 64)`: empty from `N = 26`);
  the barrier needs `ξ` unbounded, with reachable horizon growing about like `log ξ`;
* residues of `⌊ξ⌋` mod `2^W` are restricted (about `(3/2)^N` of the `2^(N-1)` classes survive
  `N` steps); the smallest instance is proved here: `zHorizon_three_floor_mod_four`
  (`⌊ξ⌋ ≡ 3 (mod 4)` is impossible already at horizon `3`);
* residues mod `3^t` are completely free (`zHorizon_floor_mod_three_pow_free`).

So "every residue pair `(mod 2^W, mod 3^t)` is realised" is false on the `2`-adic side and true
on the `3`-adic side; only "no finite window excludes every `ξ`" is a barrier.

**Foil check.** The trivial family works verbatim for every slope `p / q` (`slopeHorizon_unbounded`,
`fiveHalves_horizon_unbounded`) and for the opposite window, so this barrier is slope-blind and
sign-blind: a finite-horizon argument cannot tell `3/2` (conjecturally no `Z`-numbers) from `5/2`
(where the lab finds the survivor components growing like `(5/4)^N`). Any real attack must use
`3/2 < 2` and an unbounded horizon.

**Relation to `B-13` / `B-31` / `B-34`.** Those concern the Syracuse map on `ℕ`: `B-13` kills
potentials on `ZMod (2^L)` by residue self-loops, `B-31` / `B-34` show the overflow hand-off graph
on `(mod 2^W, mod 3^t, valuation)` is complete. Here the object is the fractional-part orbit of
`(3/2)^k ξ` (no `+1` shift), the window is in time (`N` steps) rather than in the modulus, and the
residue graph is *not* complete (see the mod-`4` lemma), so this is not an instance of those rows.
-/

namespace CollatzSynthesis

/-- Finite-horizon window condition for a general slope `a`:
`Int.fract (a^k * ξ) < 1/2` for all `k < N`. -/
def SlopeHorizon (a : ℚ) (N : ℕ) (ξ : ℚ) : Prop :=
  ∀ k < N, Int.fract (a ^ k * ξ) < 1 / 2

/-- Mahler's `Z`-number condition truncated to the first `N` steps. -/
def ZHorizon (N : ℕ) (ξ : ℚ) : Prop :=
  ∀ k < N, Int.fract ((3 / 2 : ℚ) ^ k * ξ) < 1 / 2

/-- The real-variable finite-horizon condition. -/
def ZHorizonReal (N : ℕ) (ξ : ℝ) : Prop :=
  ∀ k < N, Int.fract ((3 / 2 : ℝ) ^ k * ξ) < 1 / 2

/-- Mahler's `Z`-numbers. -/
def IsZNumber (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ k : ℕ, Int.fract ((3 / 2 : ℝ) ^ k * ξ) < 1 / 2

theorem zHorizon_iff_slopeHorizon (N : ℕ) (ξ : ℚ) : ZHorizon N ξ ↔ SlopeHorizon (3 / 2) N ξ :=
  Iff.rfl

theorem ZHorizon.mono {N M : ℕ} {ξ : ℚ} (h : ZHorizon M ξ) (hNM : N ≤ M) : ZHorizon N ξ :=
  fun k hk => h k (lt_of_lt_of_le hk hNM)

theorem zHorizonReal_ratCast (N : ℕ) (ξ : ℚ) : ZHorizonReal N (ξ : ℝ) ↔ ZHorizon N ξ := by
  unfold ZHorizonReal ZHorizon
  refine forall₂_congr fun k _ => ?_
  have h : (3 / 2 : ℝ) ^ k * (ξ : ℝ) = (((3 / 2 : ℚ) ^ k * ξ : ℚ) : ℝ) := by push_cast; ring
  rw [h, ← Rat.cast_fract, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, Rat.cast_lt]

theorem IsZNumber.zHorizonReal {ξ : ℝ} (h : IsZNumber ξ) (N : ℕ) : ZHorizonReal N ξ :=
  fun k _ => h.2 k

/-! ## The trivial family, for every slope -/

/-- `(p/q)^k * (q^N * j)` is an integer for `k ≤ N`. -/
theorem slope_pow_mul_trivial (p q : ℕ) (hq : 0 < q) (N j k : ℕ) (hk : k ≤ N) :
    ((p : ℚ) / q) ^ k * ((q : ℚ) ^ N * j) = ((p ^ k * q ^ (N - k) * j : ℤ) : ℚ) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, div_pow, pow_add]
  push_cast
  field_simp

/-- The trivial family passes `N + 1` steps for any slope `p / q`. -/
theorem slopeHorizon_trivial (p q : ℕ) (hq : 0 < q) (N j : ℕ) :
    SlopeHorizon ((p : ℚ) / q) (N + 1) ((q : ℚ) ^ N * j) := by
  intro k hk
  rw [slope_pow_mul_trivial p q hq N j k (by omega), Int.fract_intCast]
  norm_num

/-- **Slope-blind barrier.** For every slope `p / q`, horizon `N` and threshold `X₀`, some
`ξ > X₀` meets the first `N` window conditions. -/
theorem slopeHorizon_unbounded (p q : ℕ) (hq : 0 < q) (N : ℕ) (X₀ : ℚ) :
    ∃ ξ : ℚ, X₀ < ξ ∧ SlopeHorizon ((p : ℚ) / q) N ξ := by
  obtain ⟨j, hj⟩ := exists_nat_gt X₀
  refine ⟨(q : ℚ) ^ N * j, ?_, fun k hk => slopeHorizon_trivial p q hq N j k (by omega)⟩
  have h1 : (1 : ℚ) ≤ (q : ℚ) ^ N := one_le_pow₀ (by exact_mod_cast hq)
  have hj0 : (0 : ℚ) ≤ j := by positivity
  nlinarith

/-- The trivial family for `3/2`: `2^N * j` passes `N + 1` steps. -/
theorem zHorizon_two_pow_mul (N j : ℕ) : ZHorizon (N + 1) ((2 : ℚ) ^ N * j) := by
  have h := slopeHorizon_trivial 3 2 (by norm_num) N j
  intro k hk
  have := h k hk
  norm_num at this ⊢
  exact this

/-- **Finite-horizon barrier (trivial family).** Every finite horizon is met by arbitrarily
large `ξ`. -/
theorem zHorizon_unbounded (N : ℕ) (X₀ : ℚ) : ∃ ξ : ℚ, X₀ < ξ ∧ ZHorizon N ξ := by
  obtain ⟨ξ, hξ, h⟩ := slopeHorizon_unbounded 3 2 (by norm_num) N X₀
  refine ⟨ξ, hξ, fun k hk => ?_⟩
  have := h k hk
  norm_num at this ⊢
  exact this

/-- Real-variable form of the barrier. -/
theorem zHorizonReal_unbounded (N : ℕ) (X₀ : ℝ) : ∃ ξ : ℝ, X₀ < ξ ∧ ZHorizonReal N ξ := by
  obtain ⟨j, hj⟩ := exists_rat_gt X₀
  obtain ⟨ξ, hξ, h⟩ := zHorizon_unbounded N j
  exact ⟨(ξ : ℝ), lt_trans hj (by exact_mod_cast hξ), (zHorizonReal_ratCast N ξ).mpr h⟩

/-- **Slope foil.** The same family passes for `5/2`, so the barrier does not see the slope. -/
theorem fiveHalves_horizon_unbounded (N : ℕ) (X₀ : ℚ) :
    ∃ ξ : ℚ, X₀ < ξ ∧ SlopeHorizon (5 / 2) N ξ := by
  obtain ⟨ξ, hξ, h⟩ := slopeHorizon_unbounded 5 2 (by norm_num) N X₀
  refine ⟨ξ, hξ, fun k hk => ?_⟩
  have := h k hk
  norm_num at this ⊢
  exact this

/-! ## Barrier form -/

/-- **Barrier.** Any statement `R` that follows from the first `N` window conditions holds for
arbitrarily large `ξ`. -/
theorem no_finite_horizon_consequence_refutes (N : ℕ) (X₀ : ℝ) (R : ℝ → Prop)
    (hR : ∀ ξ : ℝ, ZHorizonReal N ξ → R ξ) : ∃ ξ : ℝ, X₀ < ξ ∧ R ξ := by
  obtain ⟨ξ, hξ, h⟩ := zHorizonReal_unbounded N X₀
  exact ⟨ξ, hξ, hR ξ h⟩

/-- **Barrier, refutation form.** No finite horizon `N` and threshold `X₀` make the first `N`
conditions contradictory above `X₀`: a refutation of `Z`-numbers that only uses `k < N` does not
exist, uniformly in `N` and `X₀`. -/
theorem no_finite_horizon_refutation :
    ¬ ∃ (N : ℕ) (X₀ : ℝ), ∀ ξ : ℝ, X₀ < ξ → ¬ ZHorizonReal N ξ := by
  rintro ⟨N, X₀, h⟩
  obtain ⟨ξ, hξ, hZ⟩ := zHorizonReal_unbounded N X₀
  exact h ξ hξ hZ

/-- Anything true of all `Z`-numbers because of the first `N` conditions is true of some
arbitrarily large non-`Z`-number candidates as well; in particular the pair "`R` holds for every
`N`-step survivor" and "`R` is never satisfied above `X₀`" is inconsistent. -/
theorem finite_horizon_predicate_not_false (N : ℕ) (X₀ : ℝ) (R : ℝ → Prop)
    (hR : ∀ ξ : ℝ, ZHorizonReal N ξ → R ξ) : ¬ ∀ ξ : ℝ, X₀ < ξ → ¬ R ξ := by
  intro h
  obtain ⟨ξ, hξ, hRξ⟩ := no_finite_horizon_consequence_refutes N X₀ R hR
  exact h ξ hξ hRξ

/-! ## The family is about the horizon, not about the conjecture -/

/-- `2^N` fails at the explicit step `k = N + 1`: the fractional part is exactly `1/2`. -/
theorem two_pow_fract_at_succ (N : ℕ) :
    Int.fract ((3 / 2 : ℚ) ^ (N + 1) * (2 : ℚ) ^ N) = 1 / 2 := by
  obtain ⟨m, hm⟩ : Odd (3 ^ (N + 1)) := Odd.pow (by decide)
  rw [Int.fract_eq_iff]
  refine ⟨by norm_num, by norm_num, (m : ℤ), ?_⟩
  have hm' : (3 : ℚ) ^ (N + 1) = 2 * m + 1 := by exact_mod_cast hm
  rw [div_pow, pow_succ (2 : ℚ) N]
  have h2 : (2 : ℚ) ^ N ≠ 0 := by positivity
  field_simp
  push_cast
  linarith

/-- `2^N` passes `N + 1` steps but not `N + 2`. -/
theorem two_pow_horizon_exact (N : ℕ) :
    ZHorizon (N + 1) ((2 : ℚ) ^ N) ∧ ¬ ZHorizon (N + 2) ((2 : ℚ) ^ N) := by
  refine ⟨by simpa using zHorizon_two_pow_mul N 1, fun h => ?_⟩
  have := h (N + 1) (by omega)
  rw [two_pow_fract_at_succ] at this
  exact lt_irrefl _ this

/-- Concrete instance: `ξ = 2^5 = 32` passes the steps `k < 6` and fails at `k = 6`, where
`(3/2)^6 * 32 = 729/2`. -/
example : ZHorizon 6 32 ∧ Int.fract ((3 / 2 : ℚ) ^ 6 * 32) = 1 / 2 := by
  have h := (two_pow_horizon_exact 5).1
  norm_num at h
  exact ⟨h, by norm_num⟩

/-! ## Non-integer survivors and the opposite window -/

private theorem eps_bound (N k : ℕ) (hk : k ≤ N) :
    0 < (3 / 2 : ℚ) ^ k * (1 / 3) ^ (N + 1) ∧ (3 / 2 : ℚ) ^ k * (1 / 3) ^ (N + 1) ≤ 1 / 3 := by
  refine ⟨by positivity, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : (3 / 2 : ℚ) ^ k * (1 / 3) ^ (k + d + 1) = (1 / 2) ^ k * (1 / 3) ^ d * (1 / 3) := by
    have e : (3 / 2 : ℚ) ^ k * (1 / 3) ^ k = (1 / 2) ^ k := by
      rw [← mul_pow]
      norm_num
    rw [pow_succ, pow_add]
    linear_combination (1 / 3 : ℚ) ^ d * (1 / 3) * e
  rw [h1]
  have ha : (1 / 2 : ℚ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : (1 / 3 : ℚ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha0 : (0 : ℚ) < (1 / 2) ^ k := by positivity
  have hb0 : (0 : ℚ) < (1 / 3) ^ d := by positivity
  nlinarith

private theorem trivial_int (N j k : ℕ) (hk : k ≤ N) :
    (3 / 2 : ℚ) ^ k * ((2 : ℚ) ^ N * j) = ((3 ^ k * 2 ^ (N - k) * j : ℤ) : ℚ) := by
  have h := slope_pow_mul_trivial 3 2 (by norm_num) N j k hk
  norm_num at h ⊢
  exact h

/-- The orbit of `2^N * j + 3^-(N+1)` has fractional part exactly `(3/2)^k * 3^-(N+1)`, which is
non-zero and at most `1/3`, for every `k ≤ N`. -/
theorem nonInteger_fract (N j k : ℕ) (hk : k ≤ N) :
    Int.fract ((3 / 2 : ℚ) ^ k * ((2 : ℚ) ^ N * j + (1 / 3) ^ (N + 1)))
      = (3 / 2 : ℚ) ^ k * (1 / 3) ^ (N + 1) := by
  obtain ⟨h0, h1⟩ := eps_bound N k hk
  rw [mul_add, trivial_int N j k hk, Int.fract_intCast_add, Int.fract_eq_self]
  exact ⟨h0.le, by linarith⟩

/-- **Non-trivial variant.** Arbitrarily large `ξ` pass `N` steps with all fractional parts
non-zero (so no `(3/2)^k * ξ`, `k < N`, is an integer; in particular `ξ` is not an integer when
`N ≥ 1`). Still elementary: a small perturbation of the trivial family. -/
theorem zHorizon_nonInteger_unbounded (N : ℕ) (X₀ : ℚ) :
    ∃ ξ : ℚ, X₀ < ξ ∧ ZHorizon N ξ ∧ ∀ k < N, Int.fract ((3 / 2 : ℚ) ^ k * ξ) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_nat_gt X₀
  refine ⟨(2 : ℚ) ^ N * j + (1 / 3) ^ (N + 1), ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ N := one_le_pow₀ (by norm_num)
    have hj0 : (0 : ℚ) ≤ j := by positivity
    have he : (0 : ℚ) < (1 / 3) ^ (N + 1) := by positivity
    nlinarith
  · rw [nonInteger_fract N j k hk.le]
    linarith [(eps_bound N k hk.le).2]
  · rw [nonInteger_fract N j k hk.le]
    exact (eps_bound N k hk.le).1.ne'

/-- **Sign analogue.** The opposite window `[1/2, 1)` is also met for `N` steps by arbitrarily
large `ξ` (`ξ = 2^N * j - 3^-(N+1)`), so the barrier does not see which half is chosen. -/
theorem oppositeWindow_unbounded (N : ℕ) (X₀ : ℚ) :
    ∃ ξ : ℚ, X₀ < ξ ∧ ∀ k < N, 1 / 2 ≤ Int.fract ((3 / 2 : ℚ) ^ k * ξ) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (X₀ + 1)
  refine ⟨(2 : ℚ) ^ N * j - (1 / 3) ^ (N + 1), ?_, fun k hk => ?_⟩
  · have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ N := one_le_pow₀ (by norm_num)
    have hj0 : (0 : ℚ) ≤ j := by positivity
    have he : (1 / 3 : ℚ) ^ (N + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  · obtain ⟨h0, h1⟩ := eps_bound N k hk.le
    have hfr : Int.fract ((3 / 2 : ℚ) ^ k * ((2 : ℚ) ^ N * j - (1 / 3) ^ (N + 1)))
        = 1 - (3 / 2 : ℚ) ^ k * (1 / 3) ^ (N + 1) := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, (3 ^ k * 2 ^ (N - k) * j : ℤ) - 1, ?_⟩
      rw [mul_sub, trivial_int N j k hk.le]
      push_cast
      ring
    rw [hfr]
    linarith

/-! ## What finite windows *do* see: the `2`-adic side prunes, the `3`-adic side does not -/

/-- **Limit of the barrier (Side A lemma).** Three steps already exclude the class
`⌊ξ⌋ ≡ 3 (mod 4)`: the residue graph mod `2^W` is *not* complete, unlike `B-31` / `B-34`. -/
theorem zHorizon_three_floor_mod_four (ξ : ℚ) (h : ZHorizon 3 ξ) : ⌊ξ⌋ % 4 ≠ 3 := by
  intro hmod
  obtain ⟨q, hq⟩ : ∃ q : ℤ, ⌊ξ⌋ = 4 * q + 3 := ⟨⌊ξ⌋ / 4, by omega⟩
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  rw [Int.fract] at h0 h1 h2
  have hg : (⌊ξ⌋ : ℚ) = 4 * q + 3 := by exact_mod_cast hq
  have hlo : (⌊ξ⌋ : ℚ) ≤ ξ := Int.floor_le ξ
  -- step 1: `(3/2) ξ ∈ [6q + 9/2, 6q + 21/4)` and fractional part `< 1/2` force `≥ 6q + 5`
  have hf1 : (6 * q + 5 : ℤ) ≤ ⌊3 / 2 * ξ⌋ := by
    by_contra hc
    have hc' : ⌊3 / 2 * ξ⌋ ≤ 6 * q + 4 := by omega
    have : ((⌊3 / 2 * ξ⌋ : ℤ) : ℚ) ≤ 6 * q + 4 := by exact_mod_cast hc'
    linarith
  have hx1 : (6 * q + 5 : ℚ) ≤ 3 / 2 * ξ := by
    have : ((6 * q + 5 : ℤ) : ℚ) ≤ 3 / 2 * ξ := le_trans (by exact_mod_cast hf1) (Int.floor_le _)
    push_cast at this
    exact this
  -- step 2: `(9/4) ξ ∈ [9q + 15/2, 9q + 63/8)` has fractional part `≥ 1/2`
  have hfl : ⌊(3 / 2 : ℚ) ^ 2 * ξ⌋ = 9 * q + 7 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith
  rw [hfl] at h2
  push_cast at h2
  nlinarith

/-- **`3`-adic freedom.** Every residue class of the integer part mod `3^t` is realised by
arbitrarily large `N`-step survivors (integers `2^M * c`). -/
theorem zHorizon_floor_mod_three_pow_free (N t r X₀ : ℕ) :
    ∃ g : ℕ, X₀ < g ∧ g % 3 ^ t = r % 3 ^ t ∧ ZHorizon N (g : ℚ) := by
  set M := Nat.totient (3 ^ t) * (N + 1) with hM
  have hcop : Nat.Coprime 2 (3 ^ t) := Nat.Coprime.pow_right t (by decide)
  have h1 : 2 ^ M ≡ 1 [MOD 3 ^ t] := by
    have := (Nat.ModEq.pow_totient hcop).pow (N + 1)
    rwa [← pow_mul, one_pow] at this
  have hMN : N ≤ M := by
    have : 0 < Nat.totient (3 ^ t) := Nat.totient_pos.mpr (by positivity)
    nlinarith
  refine ⟨2 ^ M * (r + 3 ^ t * (X₀ + 1)), ?_, ?_, ?_⟩
  · have a : X₀ + 1 ≤ 3 ^ t * (X₀ + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    have b : r + 3 ^ t * (X₀ + 1) ≤ 2 ^ M * (r + 3 ^ t * (X₀ + 1)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · have : 2 ^ M * (r + 3 ^ t * (X₀ + 1)) ≡ 1 * r [MOD 3 ^ t] :=
      h1.mul (by simp [Nat.ModEq])
    simpa [Nat.ModEq] using this
  · have h := (zHorizon_two_pow_mul M (r + 3 ^ t * (X₀ + 1))).mono (N := N) (by omega)
    push_cast at h ⊢
    exact h

/-! ## Non-vacuity above `2^27` -/

/-- Non-vacuity: an explicit survivor of horizon `40` above `2^27` (namely `2^40`). -/
example : ∃ ξ : ℚ, (2 : ℚ) ^ 27 < ξ ∧ ZHorizon 40 ξ :=
  ⟨(2 : ℚ) ^ 40, by norm_num, (two_pow_horizon_exact 40).1.mono (by norm_num)⟩

/-- Non-vacuity of the barrier at threshold `X₀ = 2^27`, for every horizon. -/
theorem zHorizon_above_two_pow_27 (N : ℕ) : ∃ ξ : ℚ, (2 : ℚ) ^ 27 < ξ ∧ ZHorizon N ξ :=
  zHorizon_unbounded N ((2 : ℚ) ^ 27)

/-- Non-vacuity of the hypothesis of the mod-`4` lemma above `2^27`: `2^28` passes three steps
(and its integer part is `0 (mod 4)`, consistent with the lemma). -/
example : ∃ ξ : ℚ, (2 : ℚ) ^ 27 < ξ ∧ ZHorizon 3 ξ :=
  ⟨(2 : ℚ) ^ 28, by norm_num, (two_pow_horizon_exact 28).1.mono (by norm_num)⟩

end CollatzSynthesis

#print axioms CollatzSynthesis.slopeHorizon_unbounded
#print axioms CollatzSynthesis.zHorizon_unbounded
#print axioms CollatzSynthesis.zHorizonReal_unbounded
#print axioms CollatzSynthesis.fiveHalves_horizon_unbounded
#print axioms CollatzSynthesis.no_finite_horizon_consequence_refutes
#print axioms CollatzSynthesis.no_finite_horizon_refutation
#print axioms CollatzSynthesis.finite_horizon_predicate_not_false
#print axioms CollatzSynthesis.two_pow_fract_at_succ
#print axioms CollatzSynthesis.two_pow_horizon_exact
#print axioms CollatzSynthesis.zHorizon_nonInteger_unbounded
#print axioms CollatzSynthesis.oppositeWindow_unbounded
#print axioms CollatzSynthesis.zHorizon_three_floor_mod_four
#print axioms CollatzSynthesis.zHorizon_floor_mod_three_pow_free
#print axioms CollatzSynthesis.zHorizon_above_two_pow_27
