import CollatzLean.CircuitInternalCarries
import CollatzLean.HigherConvergentC16C21
import CollatzAnalytic.UnconditionalCycles
import CollatzAnalytic.CyclicShiftHornerResultant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Phase 57 (Frontier 3): Koopman Power-Moment Hierarchy, `23/895` Odd Variance Floor & Rational-Ghost SOS Barrier (`B-18`)

Explores polynomial Koopman operators `∑ (P(x_{k+1}) - P(x_k)) = 0` (`d = 1, 2, ...`) and
sum-of-squares / Cauchy–Schwarz constraints on Collatz cycles:

1. **All-Degree Koopman Power-Moment Identity (`cycle_koopman_power_moment`):**
   Every closed `S`-periodic trajectory `(x, w)` satisfies for every degree `d : ℕ`:
   `∑_{w_k = 0} (2^d - 1) x_k^d = ∑_{w_k = 1} ((3 x_k + 1)^d - 2^d x_k^d)`.
2. **Universal Numerator Quadratic Syzygy & 4-Foil Separation (`wordC_quadratic_koopman_syzygy`,
   `integer_cycle_wordC_quadratic_sq_dvd`, `quadratic_koopman_breaks_ghostWord57`,
   `quadratic_koopman_breaks_minusCycle5`):**
   Over `wordC` numerators, `3 ∑_E C_k^2 - 5 ∑_O C_k^2 = 6 D ∑_O C_k + A D^2` holds universally,
   with `D^2 ∣ LHS` separating true integer cycles from both `5/7` (`ghostWord57`) and `3n - 1`
   at `5` (`minusCycle5Word`).
3. **Unconditional Non-Flatness / `23/895` Odd Cycle Variance Floor
   (`cycle_odd_second_moment_variance_bound`, `nontrivial_collatz_cycle_odd_variance_premise`):**
   Combining `d = 1`, `d = 2`, Cauchy–Schwarz on even steps, and the global upper slope
   `306 * S + 1 ≤ 485 * A` (`nontrivial_cycle_upper_even_odd_slope`) proves:
   `918 * (∑_O x_k)^2 < 895 * A * ∑_O x_k^2`, forcing strict odd-step relative variance
   `Var(x_O) / Mean(x_O)^2 > 23 / 895 > 2.56%` for ALL nontrivial cycles and ALL circuit counts `m`.
4. **Barrier `B-18` — Closed-Form `c[19]` Rational Ghost & Real Koopman/SOS Blindness
   (`c19GhostOrbit`, `c19_rational_koopman_ghost_barrier`):**
   Uses `convergent_c18_c19` (`conv_225644606_357638239`, `conv_397573379_630138897`) and
   `no_nontrivial_one_circuit_cycles` to construct an explicit 1-circuit periodic positive rational
   orbit `c19GhostOrbit : ℕ → ℚ` (`S₁₉ = 630,138,897`) staying strictly above `2^27 = 134,217,728`
   and strictly outside `ℤ` at every step, on which **every** real function `F : ℝ → ℝ` (arbitrary
   degree polynomials, SOS certificates, convex Lyapunov functions) satisfies
   `∑_{k < S₁₉} (F(x_{k+1}) - F(x_k)) = 0`.
-/

namespace CollatzAnalytic.KoopmanMomentBarrier

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant

/-! ### 1. All-Degree Koopman Cycle Power-Moment Identity -/

/-- **All-Degree Koopman Power-Moment Identity:**
    for any `S`-periodic trajectory (`x S = x 0`) obeying `IsCollatzStep (w k) (x k) (x (k + 1))`
    for `k < S`, and any degree `d : ℕ`:
    `∑_{w_k = 0} (2^d - 1) x_k^d = ∑_{w_k = 1} ((3 x_k + 1)^d - 2^d x_k^d)`. -/
theorem cycle_koopman_power_moment (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (hstep : ∀ k < S, IsCollatzStep (w k) (x k) (x (k + 1))) (d : ℕ) :
    ∑ k ∈ (Finset.range S).filter (fun k => w k = false), ((2 : ℤ) ^ d - 1) * (x k : ℤ) ^ d =
      ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
        ((3 * (x k : ℤ) + 1) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d) := by
  have htel :
      ∑ k ∈ Finset.range S,
          ((2 : ℤ) ^ d * (x (k + 1) : ℤ) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d) = 0 := by
    rw [Finset.sum_range_sub (fun k => (2 : ℤ) ^ d * (x k : ℤ) ^ d) S, hcyc, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range S)
    (p := fun k => w k = false)
    (f := fun k => (2 : ℤ) ^ d * (x (k + 1) : ℤ) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d)
  rw [htel] at hsplit
  have h_even :
      ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
          ((2 : ℤ) ^ d * (x (k + 1) : ℤ) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d) =
        - ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
            ((2 : ℤ) ^ d - 1) * (x k : ℤ) ^ d := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    have hst := hstep k (Finset.mem_range.mp hk.1)
    unfold IsCollatzStep at hst
    simp only [hk.2, Bool.false_eq_true, ↓reduceIte] at hst
    have hxz : (2 : ℤ) * (x (k + 1) : ℤ) = (x k : ℤ) := by exact_mod_cast hst.2
    calc
      (2 : ℤ) ^ d * (x (k + 1) : ℤ) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d
          = ((2 : ℤ) * (x (k + 1) : ℤ)) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d := by rw [mul_pow]
      _ = (x k : ℤ) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d := by rw [hxz]
      _ = - (((2 : ℤ) ^ d - 1) * (x k : ℤ) ^ d) := by ring
  have h_odd :
      ∑ k ∈ (Finset.range S).filter (fun k => ¬ w k = false),
          ((2 : ℤ) ^ d * (x (k + 1) : ℤ) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d) =
        ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
          ((3 * (x k : ℤ) + 1) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d) := by
    have hf_eq :
        (Finset.range S).filter (fun k => ¬ w k = false) =
          (Finset.range S).filter (fun k => w k = true) := by
      ext k
      simp [Bool.not_eq_false]
    rw [hf_eq]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    have hst := hstep k (Finset.mem_range.mp hk.1)
    unfold IsCollatzStep at hst
    simp only [hk.2, ↓reduceIte] at hst
    have hxz : (2 : ℤ) * (x (k + 1) : ℤ) = 3 * (x k : ℤ) + 1 := by exact_mod_cast hst.2
    calc
      (2 : ℤ) ^ d * (x (k + 1) : ℤ) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d
          = ((2 : ℤ) * (x (k + 1) : ℤ)) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d := by rw [mul_pow]
      _ = (3 * (x k : ℤ) + 1) ^ d - (2 : ℤ) ^ d * (x k : ℤ) ^ d := by rw [hxz]
  rw [h_even, h_odd] at hsplit
  linarith

/-! ### 2. Universal `wordC` Quadratic Koopman Syzygy & 4-Foil Separation -/

/-- **Universal `wordC` Quadratic Koopman Syzygy:**
    on EVERY `S`-periodic parity word `w`, the cyclic-shift numerators `C_k = wordC S (rotateWord k w)`
    satisfy `3 ∑_E C_k^2 - 5 ∑_O C_k^2 = 6 D ∑_O C_k + A D^2` where `D = 2^S - 3^A`. -/
theorem wordC_quadratic_koopman_syzygy {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k) :
    3 * ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
          (wordC S (rotateWord k w) : ℤ) ^ 2 -
      5 * ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
          (wordC S (rotateWord k w) : ℤ) ^ 2 =
    6 * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) *
        ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
          (wordC S (rotateWord k w) : ℤ) +
      (onesTotal S w : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 2 := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hrotS : rotateWord S w = w := by
    funext k
    exact h_per k
  have htel :
      ∑ k ∈ Finset.range S,
          (4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 -
            4 * (wordC S (rotateWord k w) : ℤ) ^ 2) = 0 := by
    rw [Finset.sum_range_sub (fun k => 4 * (wordC S (rotateWord k w) : ℤ) ^ 2) S]
    simp only [rotateWord_zero, hrotS, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range S)
    (p := fun k => w k = false)
    (f := fun k => 4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 -
      4 * (wordC S (rotateWord k w) : ℤ) ^ 2)
  rw [htel] at hsplit
  have h_even :
      ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
          (4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 -
            4 * (wordC S (rotateWord k w) : ℤ) ^ 2) =
        (-3 : ℤ) * ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
            (wordC S (rotateWord k w) : ℤ) ^ 2 := by
    have hpt :
        ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
            (4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 -
              4 * (wordC S (rotateWord k w) : ℤ) ^ 2) =
          ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
            (-3 : ℤ) * (wordC S (rotateWord k w) : ℤ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      have hst := wordC_rotate_step w h_per k
      simp only [hk.2, Bool.false_eq_true, ↓reduceIte, add_zero, one_mul] at hst
      calc
        4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 - 4 * (wordC S (rotateWord k w) : ℤ) ^ 2
            = (2 * (wordC S (rotateWord (k + 1) w) : ℤ)) ^ 2 - 4 * (wordC S (rotateWord k w) : ℤ) ^ 2 := by ring
        _ = (wordC S (rotateWord k w) : ℤ) ^ 2 - 4 * (wordC S (rotateWord k w) : ℤ) ^ 2 := by rw [hst]
        _ = (-3 : ℤ) * (wordC S (rotateWord k w) : ℤ) ^ 2 := by ring
    rw [hpt, ← Finset.mul_sum]
  have hf_eq :
      (Finset.range S).filter (fun k => ¬ w k = false) =
        (Finset.range S).filter (fun k => w k = true) := by
    ext k
    simp [Bool.not_eq_false]
  have h_odd :
      ∑ k ∈ (Finset.range S).filter (fun k => ¬ w k = false),
          (4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 -
            4 * (wordC S (rotateWord k w) : ℤ) ^ 2) =
        5 * ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
            (wordC S (rotateWord k w) : ℤ) ^ 2 +
          6 * D * ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
            (wordC S (rotateWord k w) : ℤ) +
          (onesTotal S w : ℤ) * D ^ 2 := by
    rw [hf_eq]
    have hsum_rewrite :
        ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
            (4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 -
              4 * (wordC S (rotateWord k w) : ℤ) ^ 2) =
          ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
            (5 * (wordC S (rotateWord k w) : ℤ) ^ 2 +
              6 * D * (wordC S (rotateWord k w) : ℤ) + D ^ 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      have hst := wordC_rotate_step w h_per k
      simp only [hk.2, ↓reduceIte] at hst
      calc
        4 * (wordC S (rotateWord (k + 1) w) : ℤ) ^ 2 - 4 * (wordC S (rotateWord k w) : ℤ) ^ 2
            = (2 * (wordC S (rotateWord (k + 1) w) : ℤ)) ^ 2 - 4 * (wordC S (rotateWord k w) : ℤ) ^ 2 := by ring
        _ = (3 * (wordC S (rotateWord k w) : ℤ) + D) ^ 2 - 4 * (wordC S (rotateWord k w) : ℤ) ^ 2 := by rw [hst]
        _ = 5 * (wordC S (rotateWord k w) : ℤ) ^ 2 + 6 * D * (wordC S (rotateWord k w) : ℤ) + D ^ 2 := by ring
    rw [hsum_rewrite, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range S).filter (fun k => w k = true)).card = onesTotal S w := rfl
    rw [hcard]
  rw [h_even, h_odd] at hsplit
  linarith

/-- On any `S`-periodic integer cycle `(x, w)`, `D^2` divides the quadratic Koopman form
    `3 ∑_E C_k^2 - 5 ∑_O C_k^2`. -/
theorem integer_cycle_wordC_quadratic_sq_dvd
    (S : ℕ) (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 2 ∣
      (3 * ∑ k ∈ (Finset.range S).filter (fun k => w k = false),
            (wordC S (rotateWord k w) : ℤ) ^ 2 -
        5 * ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
            (wordC S (rotateWord k w) : ℤ) ^ 2) := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  rw [wordC_quadratic_koopman_syzygy w h_per]
  have hdvd_sum : D ∣ ∑ k ∈ (Finset.range S).filter (fun k => w k = true),
      (wordC S (rotateWord k w) : ℤ) := by
    apply Finset.dvd_sum
    intro k _
    have hblk := collatz_block_eq_wordC S (rotateWord k w) (fun j => x (j + k))
      (fun j _ => by simpa [rotateWord, Nat.add_assoc, Nat.add_comm 1 k] using h_step (j + k))
    have hxk : x (S + k) = x k := by rw [Nat.add_comm, hx_per]
    rw [Nat.zero_add, hxk, onesTotal_rotate k S w h_per] at hblk
    have hz : ((2 ^ S * x k : ℕ) : ℤ) = ((3 ^ onesTotal S w * x k + wordC S (rotateWord k w) : ℕ) : ℤ) :=
      congrArg Nat.cast hblk
    push_cast at hz
    refine ⟨(x k : ℤ), ?_⟩
    dsimp [D]
    linarith
  obtain ⟨q, hq⟩ := hdvd_sum
  refine ⟨6 * q + (onesTotal S w : ℤ), ?_⟩
  rw [hq]
  ring

/-- Explicit 4-foil break on `ghostWord57` (`ℤ[1/6]` ghost `5/7`): `7^2 ∤ 3 ∑_E C_k^2 - 5 ∑_O C_k^2`. -/
theorem quadratic_koopman_breaks_ghostWord57 :
    ¬ (((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) ^ 2) ∣
      (3 * ∑ k ∈ (Finset.range 4).filter (fun k => ghostWord57 k = false),
            (wordC 4 (rotateWord k ghostWord57) : ℤ) ^ 2 -
        5 * ∑ k ∈ (Finset.range 4).filter (fun k => ghostWord57 k = true),
            (wordC 4 (rotateWord k ghostWord57) : ℤ) ^ 2) := by
  decide

/-- Explicit 4-foil break on `minusCycle5Word` (`3n - 1` at `5`): `5^2 ∤ 3 ∑_E C_k^2 - 5 ∑_O C_k^2`. -/
theorem quadratic_koopman_breaks_minusCycle5 :
    ¬ (((2 : ℤ) ^ 5 - (3 : ℤ) ^ onesTotal 5 minusCycle5Word) ^ 2) ∣
      (3 * ∑ k ∈ (Finset.range 5).filter (fun k => minusCycle5Word k = false),
            (wordC 5 (rotateWord k minusCycle5Word) : ℤ) ^ 2 -
        5 * ∑ k ∈ (Finset.range 5).filter (fun k => minusCycle5Word k = true),
            (wordC 5 (rotateWord k minusCycle5Word) : ℤ) ^ 2) := by
  decide

/-! ### 3. Unconditional `23/895` Odd Cycle Second-Moment / Variance Floor -/

private lemma finset_card_mul_sum_sq_ge_sq_sum (s : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    rcases eq_or_ne s.card 0 with h0 | hne
    · have hse : s = ∅ := Finset.card_eq_zero.mp h0
      subst hse
      simp
    · have hpos : (0 : ℤ) < (s.card : ℤ) := by omega
      have hsq : 0 ≤ ((s.card : ℤ) * f a - ∑ i ∈ s, f i) ^ 2 := sq_nonneg _
      have hmul : (s.card : ℤ) * (f a + ∑ i ∈ s, f i) ^ 2 ≤
          (s.card : ℤ) * (((s.card : ℤ) + 1) * (f a ^ 2 + ∑ i ∈ s, f i ^ 2)) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul hpos

/-- **Unconditional Non-Flatness / `23/895` Odd Cycle Variance Theorem:**
    for ANY `S`-periodic trajectory `(x, w)` with `1 ≤ A`, `1 ≤ x k` on odd indices, and
    the global upper slope `306 * S + 1 ≤ 485 * A`:
    `918 * (∑_O x_k)^2 < 895 * A * ∑_O x_k^2`, i.e., relative variance `≥ 23 / 895 > 2.56%`. -/
theorem cycle_odd_second_moment_variance_bound (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hcyc : x S = x 0) (hstep : ∀ k < S, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hA_pos : 1 ≤ onesTotal S w)
    (hx_pos : ∀ k < S, w k = true → 1 ≤ x k)
    (hslope : 306 * S + 1 ≤ 485 * onesTotal S w) :
    918 * (∑ k ∈ (Finset.range S).filter (fun k => w k = true), (x k : ℤ)) ^ 2 <
      895 * (onesTotal S w : ℤ) *
        ∑ k ∈ (Finset.range S).filter (fun k => w k = true), (x k : ℤ) ^ 2 := by
  set E := (Finset.range S).filter (fun k => w k = false)
  set O := (Finset.range S).filter (fun k => w k = true)
  set A : ℤ := (onesTotal S w : ℤ)
  set M1O : ℤ := ∑ k ∈ O, (x k : ℤ)
  set M2O : ℤ := ∑ k ∈ O, (x k : ℤ) ^ 2
  set M1E : ℤ := ∑ k ∈ E, (x k : ℤ)
  set M2E : ℤ := ∑ k ∈ E, (x k : ℤ) ^ 2
  have hm1 := cycle_koopman_power_moment S w x hcyc hstep 1
  have hm2 := cycle_koopman_power_moment S w x hcyc hstep 2
  have hO_card : (O.card : ℤ) = A := rfl
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    simp [h1] at h2
  have hunion : E ∪ O = Finset.range S := by
    ext k
    simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      cases hwk : w k
      · left; exact ⟨hk, rfl⟩
      · right; exact ⟨hk, rfl⟩
  have hcard_sum : E.card + O.card = S := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hE_card : (E.card : ℤ) = (S : ℤ) - A := by
    have : (E.card : ℤ) + (O.card : ℤ) = (S : ℤ) := by exact_mod_cast hcard_sum
    linarith
  have hm1_eq : M1E = M1O + A := by
    have hL : ∑ k ∈ E, ((2 : ℤ) ^ 1 - 1) * (x k : ℤ) ^ 1 = M1E := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hR : ∑ k ∈ O, ((3 * (x k : ℤ) + 1) ^ 1 - (2 : ℤ) ^ 1 * (x k : ℤ) ^ 1) = M1O + A := by
      calc
        ∑ k ∈ O, ((3 * (x k : ℤ) + 1) ^ 1 - (2 : ℤ) ^ 1 * (x k : ℤ) ^ 1)
            = ∑ k ∈ O, ((x k : ℤ) + 1) := by
              apply Finset.sum_congr rfl; intro k _; ring
        _ = M1O + (O.card : ℤ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = M1O + A := by rw [hO_card]
    rw [hL, hR] at hm1
    exact hm1
  have hm2_eq : 3 * M2E = 5 * M2O + 6 * M1O + A := by
    have hL : ∑ k ∈ E, ((2 : ℤ) ^ 2 - 1) * (x k : ℤ) ^ 2 = 3 * M2E := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hR : ∑ k ∈ O, ((3 * (x k : ℤ) + 1) ^ 2 - (2 : ℤ) ^ 2 * (x k : ℤ) ^ 2) =
        5 * M2O + 6 * M1O + A := by
      calc
        ∑ k ∈ O, ((3 * (x k : ℤ) + 1) ^ 2 - (2 : ℤ) ^ 2 * (x k : ℤ) ^ 2)
            = ∑ k ∈ O, (5 * (x k : ℤ) ^ 2 + 6 * (x k : ℤ) + 1) := by
              apply Finset.sum_congr rfl; intro k _; ring
        _ = 5 * M2O + 6 * M1O + (O.card : ℤ) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                mul_one]
              rfl
        _ = 5 * M2O + 6 * M1O + A := by rw [hO_card]
    rw [hL, hR] at hm2
    exact hm2
  have hcs := finset_card_mul_sum_sq_ge_sq_sum E (fun k => (x k : ℤ))
  change M1E ^ 2 ≤ (E.card : ℤ) * M2E at hcs
  rw [hE_card, hm1_eq] at hcs
  have hmul3 : 3 * (M1O + A) ^ 2 ≤ ((S : ℤ) - A) * (5 * M2O + 6 * M1O + A) := by
    have h3 : 3 * (M1O + A) ^ 2 ≤ 3 * (((S : ℤ) - A) * M2E) := by linarith
    have heq : 3 * (((S : ℤ) - A) * M2E) = ((S : ℤ) - A) * (3 * M2E) := by ring
    rw [heq, hm2_eq] at h3
    exact h3
  have hA_z : 1 ≤ A := by dsimp [A]; exact_mod_cast hA_pos
  have hM1O_ge : A ≤ M1O := by
    calc
      A = ∑ _k ∈ O, (1 : ℤ) := by simp [hO_card]
      _ ≤ M1O := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_filter] at hk
        exact_mod_cast hx_pos k (Finset.mem_range.mp hk.1) hk.2
  have hM2O_nonneg : 0 ≤ M2O := Finset.sum_nonneg (fun k _ => sq_nonneg (x k : ℤ))
  have hslope_z : 306 * ((S : ℤ) - A) ≤ 179 * A - 1 := by
    have hsz : (306 : ℤ) * (S : ℤ) + 1 ≤ 485 * A := by dsimp [A]; exact_mod_cast hslope
    linarith
  have hquad_nonneg : 0 ≤ 5 * M2O + 6 * M1O + A := by linarith
  have hmul306 : 918 * (M1O + A) ^ 2 ≤ (179 * A - 1) * (5 * M2O + 6 * M1O + A) := by
    have h1 : 306 * (3 * (M1O + A) ^ 2) ≤ 306 * (((S : ℤ) - A) * (5 * M2O + 6 * M1O + A)) := by
      linarith
    have h2 : 306 * (((S : ℤ) - A) * (5 * M2O + 6 * M1O + A)) =
        (306 * ((S : ℤ) - A)) * (5 * M2O + 6 * M1O + A) := by ring
    have h3 := mul_le_mul_of_nonneg_right hslope_z hquad_nonneg
    linarith
  nlinarith

/-- Bridge to `CollatzLean`: EVERY nontrivial Collatz cycle `(n, p)` satisfies the `306 * S + 1 ≤ 485 * A`
    upper-slope premise of `cycle_odd_second_moment_variance_bound` (with `S = evenSteps p n`,
    `A = oddSteps p n`), guaranteeing strict odd-step variance `> 23 / 895` unconditionally. -/
theorem nontrivial_collatz_cycle_odd_variance_premise (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    1 ≤ oddSteps p n ∧ 306 * evenSteps p n + 1 ≤ 485 * oddSteps p n :=
  ⟨cycle_has_odd_step n p hn hp hcyc,
    nontrivial_cycle_upper_even_odd_slope n p hn hp hcyc hnontriv⟩

/-! ### 4. Barrier `B-18`: Closed-Form `c[19]` Rational 1-Circuit Ghost & Koopman/SOS Blindness -/

/-- Closed-form integer numerator `oneCircuitNum A S k` for the 1-circuit `(A, S)` rational orbit
    before dividing by `D = 2^S - 3^A`. -/
def oneCircuitNum (A S k : ℕ) : ℤ :=
  let r := k % S
  if r ≤ A then
    (3 : ℤ) ^ r * (2 : ℤ) ^ (A - r) * ((2 : ℤ) ^ (S - A) - 1) - ((2 : ℤ) ^ S - (3 : ℤ) ^ A)
  else
    (2 : ℤ) ^ (S - r) * ((3 : ℤ) ^ A - (2 : ℤ) ^ A)

/-- Closed-form 1-circuit `(A, S)` rational orbit in `ℚ`: `oneCircuitNum A S k / (2^S - 3^A)`. -/
def oneCircuitGhost (A S k : ℕ) : ℚ :=
  (oneCircuitNum A S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ A)

lemma oneCircuitNum_periodic (A S k : ℕ) :
    oneCircuitNum A S (k + S) = oneCircuitNum A S k := by
  simp only [oneCircuitNum, Nat.add_mod_right]

lemma oneCircuitGhost_periodic (A S k : ℕ) :
    oneCircuitGhost A S (k + S) = oneCircuitGhost A S k := by
  simp only [oneCircuitGhost, oneCircuitNum_periodic]

lemma oneCircuitNum_zero (A S : ℕ) (hAS : A ≤ S) (_hS : 1 ≤ S) :
    oneCircuitNum A S 0 = (3 : ℤ) ^ A - (2 : ℤ) ^ A := by
  have hmod : 0 % S = 0 := Nat.zero_mod S
  have h0A : 0 ≤ A := Nat.zero_le A
  simp only [oneCircuitNum, hmod, h0A, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
  have hpow : (2 : ℤ) ^ A * (2 : ℤ) ^ (S - A) = (2 : ℤ) ^ S := by
    rw [← pow_add, Nat.add_sub_cancel' hAS]
  linarith

private lemma oneCircuitNum_eq_at_A (A S : ℕ) (hAS : A ≤ S) :
    (3 : ℤ) ^ A * (2 : ℤ) ^ (A - A) * ((2 : ℤ) ^ (S - A) - 1) - ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
      (2 : ℤ) ^ (S - A) * ((3 : ℤ) ^ A - (2 : ℤ) ^ A) := by
  have hpow : (2 : ℤ) ^ A * (2 : ℤ) ^ (S - A) = (2 : ℤ) ^ S := by
    rw [← pow_add, Nat.add_sub_cancel' hAS]
  simp only [Nat.sub_self, pow_zero, mul_one]
  linarith

lemma oneCircuitNum_step_odd (A S k : ℕ) (hAS : A < S) (hr : k % S < A) :
    2 * oneCircuitNum A S (k + 1) = 3 * oneCircuitNum A S k + ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
  have hmod1 : (k + 1) % S = k % S + 1 := by
    have hrS : k % S + 1 < S := by omega
    rw [Nat.add_mod, show 1 % S = 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hrS]
  have hr_le : k % S ≤ A := by omega
  have hr1_le : k % S + 1 ≤ A := by omega
  simp only [oneCircuitNum, hmod1, hr_le, hr1_le, ↓reduceIte]
  have hsub : (2 : ℤ) ^ (A - k % S) = 2 * (2 : ℤ) ^ (A - (k % S + 1)) := by
    have hsp : A - k % S = (A - (k % S + 1)) + 1 := by omega
    rw [hsp, pow_succ']
  rw [hsub]
  ring

lemma oneCircuitNum_step_even (A S k : ℕ) (hA : 1 ≤ A) (hAS : A < S) (hr_ge : A ≤ k % S) :
    2 * oneCircuitNum A S (k + 1) = oneCircuitNum A S k := by
  have hS : 2 ≤ S := by omega
  have hltS : k % S < S := Nat.mod_lt k (by omega)
  rcases Nat.lt_or_ge (k % S + 1) S with hlt | hwrap
  · have hmod1 : (k + 1) % S = k % S + 1 := by
      rw [Nat.add_mod, show 1 % S = 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    have hnot : ¬ (k % S + 1 ≤ A) := by omega
    simp only [oneCircuitNum, hmod1, hnot, ↓reduceIte]
    have hsub : (2 : ℤ) ^ (S - k % S) = 2 * (2 : ℤ) ^ (S - (k % S + 1)) := by
      have hsp : S - k % S = (S - (k % S + 1)) + 1 := by omega
      rw [hsp, pow_succ']
    rcases eq_or_lt_of_le hr_ge with heq | hgt
    · have hkA : k % S = A := heq.symm
      rw [hkA]
      simp only [le_refl, ↓reduceIte]
      rw [oneCircuitNum_eq_at_A A S hAS.le, ← hkA, hsub]
      ring
    · have hnot0 : ¬ (k % S ≤ A) := by omega
      simp only [hnot0, ↓reduceIte]
      rw [hsub]
      ring
  · have hlast : k % S = S - 1 := by omega
    have hmod1 : (k + 1) % S = 0 := by
      rw [Nat.add_mod, hlast, show 1 % S = 1 from Nat.mod_eq_of_lt (by omega)]
      simp only [show S - 1 + 1 = S by omega, Nat.mod_self]
    have h0 : oneCircuitNum A S (k + 1) = (3 : ℤ) ^ A - (2 : ℤ) ^ A := by
      have hper : oneCircuitNum A S (k + 1) = oneCircuitNum A S 0 := by
        dsimp only [oneCircuitNum]
        rw [hmod1, Nat.zero_mod]
      rw [hper, oneCircuitNum_zero A S hAS.le (by omega)]
    rw [h0]
    rcases eq_or_lt_of_le hr_ge with heq | hgt
    · have hkA : k % S = A := heq.symm
      dsimp only [oneCircuitNum]
      rw [hkA]
      simp only [le_refl, ↓reduceIte]
      rw [oneCircuitNum_eq_at_A A S hAS.le, ← hkA, hlast, show S - (S - 1) = 1 by omega, pow_one]
    · have hnot0 : ¬ (k % S ≤ A) := by omega
      dsimp only [oneCircuitNum]
      simp only [hnot0, ↓reduceIte]
      rw [hlast, show S - (S - 1) = 1 by omega, pow_one]

theorem oneCircuitNum_ge_zero (A S k : ℕ) (hA : 1 ≤ A) (hAS : A < S)
    (hD : (3 : ℤ) ^ A < (2 : ℤ) ^ S) :
    oneCircuitNum A S 0 ≤ oneCircuitNum A S k := by
  have hS : 1 ≤ S := by omega
  have hzero := oneCircuitNum_zero A S hAS.le hS
  have hN0_pos : 0 < oneCircuitNum A S 0 := by
    rw [hzero]
    have hlt : (2 : ℤ) ^ A < (3 : ℤ) ^ A :=
      pow_lt_pow_left₀ (by decide) (by decide) (by omega)
    omega
  have hD_pos : 0 < (2 : ℤ) ^ S - (3 : ℤ) ^ A := by omega
  have hbound_r : ∀ r < S, oneCircuitNum A S 0 ≤ oneCircuitNum A S r := by
    intro r hrS
    induction r with
    | zero => exact le_refl _
    | succ r ih =>
      have hr_mod : r % S = r := Nat.mod_eq_of_lt (by omega)
      rcases Nat.lt_or_ge r A with hrA | hrA
      · have ih' := ih (by omega)
        have hst := oneCircuitNum_step_odd A S r hAS (by rw [hr_mod]; exact hrA)
        linarith
      · have hnot : ¬ (r + 1 ≤ A) := by omega
        have hr1_mod : (r + 1) % S = r + 1 := Nat.mod_eq_of_lt hrS
        have hrhs : oneCircuitNum A S (r + 1) =
            (2 : ℤ) ^ (S - (r + 1)) * ((3 : ℤ) ^ A - (2 : ℤ) ^ A) := by
          dsimp only [oneCircuitNum]
          rw [hr1_mod]
          simp only [hnot, ↓reduceIte]
        rw [hrhs, hzero]
        have hpos2 : (1 : ℤ) ≤ (2 : ℤ) ^ (S - (r + 1)) := one_le_pow₀ (by norm_num)
        nlinarith
  have hmod_eq : oneCircuitNum A S k = oneCircuitNum A S (k % S) := by
    simp only [oneCircuitNum, Nat.mod_mod]
  rw [hmod_eq]
  exact hbound_r (k % S) (Nat.mod_lt k (by omega))

private lemma real_exp_sub_one_le_scale {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    Real.exp t - 1 ≤ (100 / 99 : ℝ) * t := by
  have h1 := Real.add_one_le_exp (-t)
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hprod : Real.exp t * (1 - t) ≤ 1 := by
    calc
      Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) := by
        apply mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private lemma allOddSteps_and_iter_of_eq (a y n : ℕ)
    (h : 2 ^ a * (y + 1) = 3 ^ a * (n + 1)) :
    AllOddSteps a n ∧ iterShortcut a n = y := by
  induction a generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, iterShortcut] at h ⊢
    exact ⟨trivial, by omega⟩
  | succ a ih =>
    have h3odd : (3 ^ (a + 1)) % 2 = 1 := by
      have aux : ∀ m, (3 ^ m) % 2 = 1 := by
        intro m
        induction m with
        | zero => decide
        | succ m ihm => rw [Nat.pow_succ]; omega
      exact aux (a + 1)
    have h2dvd : 2 ∣ 3 ^ (a + 1) * (n + 1) := by
      refine ⟨2 ^ a * (y + 1), ?_⟩
      rw [Nat.pow_succ'] at h
      linarith
    have hn_odd : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exfalso
        have hm := Nat.mul_mod (3 ^ (a + 1)) (n + 1) 2
        have hrem : (n + 1) % 2 = 1 := by omega
        rw [h3odd, hrem] at hm
        omega
      · exact h1
    have hstep := odd_shortcut_step_identity n hn_odd
    have h2eq : 2 * (2 ^ a * (y + 1)) = 2 * (3 ^ a * (shortcutStep n + 1)) := by
      rw [Nat.pow_succ', Nat.pow_succ'] at h
      calc
        2 * (2 ^ a * (y + 1)) = 2 * 2 ^ a * (y + 1) := by ring
        _ = 3 * 3 ^ a * (n + 1) := h
        _ = 3 ^ a * (3 * (n + 1)) := by ring
        _ = 3 ^ a * (2 * (shortcutStep n + 1)) := by rw [hstep]
        _ = 2 * (3 ^ a * (shortcutStep n + 1)) := by ring
    have hnext : 2 ^ a * (y + 1) = 3 ^ a * (shortcutStep n + 1) :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
    obtain ⟨hodd_rest, hit_rest⟩ := ih (shortcutStep n) hnext
    exact ⟨⟨hn_odd, hodd_rest⟩, by simpa [iterShortcut] using hit_rest⟩

private lemma allEvenSteps_two_pow_mul (b n : ℕ) :
    AllEvenSteps b (2 ^ b * n) ∧ iterShortcut b (2 ^ b * n) = n := by
  induction b with
  | zero => exact ⟨trivial, by simp [iterShortcut]⟩
  | succ b ih =>
    have hmul : 2 ^ (b + 1) * n = 2 * (2 ^ b * n) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    have hev : (2 ^ (b + 1) * n) % 2 = 0 := by
      rw [hmul, Nat.mul_mod_right]
    have hs : shortcutStep (2 ^ (b + 1) * n) = 2 ^ b * n := by
      unfold shortcutStep
      simp only [hev, ↓reduceIte]
      rw [hmul, Nat.mul_div_right _ (by decide)]
    obtain ⟨h1, h2⟩ := ih
    exact ⟨⟨hev, by rw [hs]; exact h1⟩, by simpa [iterShortcut, hs] using h2⟩

/-- Symbolic Koopman rational ghost barrier from any unimodular convergent bracket
    `(p0, q0, A, S)` with `p0 * S = A * q0 + 1`, `2^q0 < 3^p0`, `3^A < 2^S`, and `p0 ≥ 2e8`. -/
theorem oneCircuit_rational_koopman_ghost_of_bracket {p0 q0 A S : ℕ}
    (hA : 2 ≤ A) (hAS : A < S) (hp0 : 200000000 ≤ p0)
    (hbez : p0 * S = A * q0 + 1) (hlow : 2 ^ q0 < 3 ^ p0) (hhigh : 3 ^ A < 2 ^ S) :
    (∀ k : ℕ, oneCircuitGhost A S (k + S) = oneCircuitGhost A S k) ∧
    (∀ k : ℕ, k % S < A →
      2 * oneCircuitGhost A S (k + 1) = 3 * oneCircuitGhost A S k + 1) ∧
    (∀ k : ℕ, A ≤ k % S →
      2 * oneCircuitGhost A S (k + 1) = oneCircuitGhost A S k) ∧
    (∀ k : ℕ, (134217728 : ℚ) < oneCircuitGhost A S k) ∧
    (∀ k : ℕ, ¬ ∃ z : ℤ, oneCircuitGhost A S k = (z : ℚ)) ∧
    (∀ F : ℝ → ℝ,
      ∑ k ∈ Finset.range S, (F (oneCircuitGhost A S (k + 1) : ℝ) - F (oneCircuitGhost A S k : ℝ)) = 0) := by
  have hS_ge : 1 ≤ S := by omega
  have hA_ge : 1 ≤ A := by omega
  have hD_int : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
    have hz : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hhigh
    omega
  have hD_odd : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) % 2 = 1 := by
    have h2e : ((2 : ℤ) ^ S) % 2 = 0 := by
      rw [show S = (S - 1) + 1 by omega, pow_succ']; omega
    have h3o : ((3 : ℤ) ^ A) % 2 = 1 := by
      have aux : ∀ m : ℕ, ((3 : ℤ) ^ m) % 2 = 1 := by
        intro m
        induction m with
        | zero => decide
        | succ m ihm => rw [pow_succ']; omega
      exact aux A
    omega
  have hgap_lt : (134217728 : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) < (3 : ℤ) ^ A - (2 : ℤ) ^ A := by
    have hlow_r : (2 : ℝ) ^ q0 < (3 : ℝ) ^ p0 := by exact_mod_cast hlow
    have hhigh_r : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hhigh
    have hlog_low : (q0 : ℝ) * Real.log 2 < (p0 : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log (by positivity) hlow_r
      simpa [Real.log_pow] using hl
    set gap : ℝ := (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3
    have hgap_pos : 0 < gap := by
      have hl := Real.log_lt_log (by positivity) hhigh_r
      simp only [Real.log_pow] at hl
      linarith
    have hbez_r : (p0 : ℝ) * (S : ℝ) - (A : ℝ) * (q0 : ℝ) = 1 := by
      have hb : ((p0 * S : ℕ) : ℝ) = ((A * q0 + 1 : ℕ) : ℝ) := by exact_mod_cast hbez
      push_cast at hb
      linarith
    have hgap_ub : (p0 : ℝ) * gap < Real.log 2 := by
      have hlin : (p0 : ℝ) * gap =
          ((p0 : ℝ) * (S : ℝ) - (A : ℝ) * (q0 : ℝ)) * Real.log 2 -
            (A : ℝ) * ((p0 : ℝ) * Real.log 3 - (q0 : ℝ) * Real.log 2) := by ring
      rw [hbez_r, one_mul] at hlin
      have hA_pos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
      have hdiff : 0 < (p0 : ℝ) * Real.log 3 - (q0 : ℝ) * Real.log 2 := by linarith
      have hprod : 0 < (A : ℝ) * ((p0 : ℝ) * Real.log 3 - (q0 : ℝ) * Real.log 2) :=
        mul_pos hA_pos_r hdiff
      linarith
    have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
    have hp0_r : (200000000 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0
    have hgap_ub2 : gap < (7 / 10 : ℝ) / (200000000 : ℝ) := by nlinarith
    have hgap_100 : gap ≤ 1 / 100 := by linarith
    have hexp_gap : Real.exp gap = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      dsimp [gap]
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have hexp_b := real_exp_sub_one_le_scale hgap_pos.le hgap_100
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
    have hdiv : ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / (3 : ℝ) ^ A = Real.exp gap - 1 := by
      rw [hexp_gap, sub_div, div_self h3pos.ne']
    have hD_real : (2 : ℝ) ^ S - (3 : ℝ) ^ A ≤ (70 / 99 : ℝ) / 200000000 * (3 : ℝ) ^ A := by
      have hlt2 : Real.exp gap - 1 ≤ (100 / 99 : ℝ) * ((7 / 10 : ℝ) / 200000000) := by linarith
      rw [← hdiv] at hlt2
      have hmul := (div_le_iff₀ h3pos).mp hlt2
      linarith
    have h3_large : (2 : ℝ) ^ A * 9 ≤ (3 : ℝ) ^ A * 4 := by
      have hpow : (2 : ℝ) ^ A * (3 / 2 : ℝ) ^ A = (3 : ℝ) ^ A := by
        rw [← mul_pow]; norm_num
      have h15 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ A := by
        have h15_2 : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
        rw [h15_2]
        exact pow_le_pow_right₀ (by norm_num) hA
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
      nlinarith
    have hreal_ineq :
        (134217728 : ℝ) * ((2 : ℝ) ^ S - (3 : ℝ) ^ A) < (3 : ℝ) ^ A - (2 : ℝ) ^ A := by
      nlinarith
    exact_mod_cast hreal_ineq
  have hD_q_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ A := by exact_mod_cast hD_int
  have hD_q_ne : ((2 : ℚ) ^ S - (3 : ℚ) ^ A) ≠ 0 := hD_q_pos.ne'
  have hD_lt : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by omega
  refine ⟨fun k => oneCircuitGhost_periodic A S k, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hst := oneCircuitNum_step_odd A S k hAS hk
    unfold oneCircuitGhost
    have hst_q : (2 : ℚ) * (oneCircuitNum A S (k + 1) : ℚ) =
        3 * (oneCircuitNum A S k : ℚ) + ((2 : ℚ) ^ S - (3 : ℚ) ^ A) := by
      exact_mod_cast hst
    field_simp [hD_q_ne]
    linarith
  · intro k hk
    have hst := oneCircuitNum_step_even A S k hA_ge hAS hk
    unfold oneCircuitGhost
    have hst_q : (2 : ℚ) * (oneCircuitNum A S (k + 1) : ℚ) =
        (oneCircuitNum A S k : ℚ) := by
      exact_mod_cast hst
    field_simp [hD_q_ne]
    exact hst_q
  · intro k
    have hnum_ge := oneCircuitNum_ge_zero A S k hA_ge hAS hD_lt
    rw [oneCircuitNum_zero A S hAS.le hS_ge] at hnum_ge
    have hlt_num : (134217728 : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) < oneCircuitNum A S k := by
      linarith
    have hlt_q : (134217728 : ℚ) * ((2 : ℚ) ^ S - (3 : ℚ) ^ A) < (oneCircuitNum A S k : ℚ) := by
      exact_mod_cast hlt_num
    unfold oneCircuitGhost
    exact (lt_div_iff₀ hD_q_pos).mpr hlt_q
  · intro k ⟨z, hz⟩
    set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
    have hDz : D * z = oneCircuitNum A S k := by
      unfold oneCircuitGhost at hz
      have hdz_q : ((D : ℚ) * (z : ℚ)) = (oneCircuitNum A S k : ℚ) := by
        have hz' := congrArg (fun q : ℚ => ((2 : ℚ) ^ S - (3 : ℚ) ^ A) * q) hz
        have hmul : ((2 : ℚ) ^ S - (3 : ℚ) ^ A) *
            ((oneCircuitNum A S k : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ A)) =
            (oneCircuitNum A S k : ℚ) := by
          field_simp [hD_q_ne]
        rw [hmul] at hz'
        push_cast [D]
        exact hz'.symm
      exact_mod_cast hdz_q
    have hdvd_k : D ∣ oneCircuitNum A S k := ⟨z, hDz.symm⟩
    have hcop2 : IsCoprime D 2 := by
      refine ⟨1, -(D / 2), ?_⟩
      change D % 2 = 1 at hD_odd
      omega
    have hdvd_step : ∀ j, D ∣ oneCircuitNum A S j → D ∣ oneCircuitNum A S (j + 1) := by
      intro j hj
      rcases lt_or_ge (j % S) A with hltA | hgeA
      · have hst := oneCircuitNum_step_odd A S j hAS hltA
        have hdvd2 : D ∣ 2 * oneCircuitNum A S (j + 1) := by
          rw [hst]
          exact dvd_add (dvd_mul_of_dvd_right hj 3) (dvd_refl D)
        exact hcop2.dvd_of_dvd_mul_left hdvd2
      · have hst := oneCircuitNum_step_even A S j hA_ge hAS hgeA
        have hdvd2 : D ∣ 2 * oneCircuitNum A S (j + 1) := by
          rw [hst]
          exact hj
        exact hcop2.dvd_of_dvd_mul_left hdvd2
    have hdvd_shift : ∀ m, D ∣ oneCircuitNum A S (k + m) := by
      intro m
      induction m with
      | zero => simpa using hdvd_k
      | succ m ihm =>
        rw [← Nat.add_assoc]
        exact hdvd_step (k + m) ihm
    have hdvd_wrap : D ∣ oneCircuitNum A S (k + (S - k % S)) := hdvd_shift (S - k % S)
    have hmod_zero : (k + (S - k % S)) % S = 0 := by
      have hk_lt : k % S < S := Nat.mod_lt k hS_ge
      have hdiv_mod : S * (k / S) + k % S = k := Nat.div_add_mod k S
      have hmul_eq : k + (S - k % S) = S * (k / S + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [hmul_eq, Nat.mul_mod_right]
    have heq0 : oneCircuitNum A S (k + (S - k % S)) = oneCircuitNum A S 0 := by
      dsimp only [oneCircuitNum]
      rw [hmod_zero, Nat.zero_mod]
    rw [heq0, oneCircuitNum_zero A S hAS.le hS_ge] at hdvd_wrap
    obtain ⟨n_z, hn_z⟩ := hdvd_wrap
    have hn_pos : 134217728 < n_z := by
      have h134 : (134217728 : ℤ) * D < D * n_z := by
        rw [← hn_z]
        exact hgap_lt
      nlinarith
    lift n_z to ℕ using (by omega) with n
    have hnat_mul : 2 ^ A * (2 ^ (S - A) * n + 1) = 3 ^ A * (n + 1) := by
      have hz_eq : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (n : ℤ) = (3 : ℤ) ^ A - (2 : ℤ) ^ A := hn_z.symm
      have hpow_z : (2 : ℤ) ^ A * (2 : ℤ) ^ (S - A) = (2 : ℤ) ^ S := by
        rw [← pow_add, Nat.add_sub_cancel' hAS.le]
      have hmul_z : (2 : ℤ) ^ A * ((2 : ℤ) ^ (S - A) * (n : ℤ) + 1) =
          (2 : ℤ) ^ S * (n : ℤ) + (2 : ℤ) ^ A := by
        calc
          (2 : ℤ) ^ A * ((2 : ℤ) ^ (S - A) * (n : ℤ) + 1)
              = ((2 : ℤ) ^ A * (2 : ℤ) ^ (S - A)) * (n : ℤ) + (2 : ℤ) ^ A := by ring
          _ = (2 : ℤ) ^ S * (n : ℤ) + (2 : ℤ) ^ A := by rw [hpow_z]
      have hz_mul : (2 : ℤ) ^ A * ((2 : ℤ) ^ (S - A) * (n : ℤ) + 1) = (3 : ℤ) ^ A * ((n : ℤ) + 1) := by
        linarith
      exact_mod_cast hz_mul
    obtain ⟨hodd, hit⟩ := allOddSteps_and_iter_of_eq A (2 ^ (S - A) * n) n hnat_mul
    obtain ⟨heven, hfall⟩ := allEvenSteps_two_pow_mul (S - A) n
    rw [← hit] at heven hfall
    have hcyc : iterShortcut (A + (S - A)) n = n := by
      rw [iterShortcut_add, hfall]
    have htriv := CollatzAnalytic.no_nontrivial_one_circuit_cycles A (S - A) n
      hA_ge (by omega) (by omega) hodd heven hcyc
    have hn_134 : 134217728 < n := by exact_mod_cast hn_pos
    omega
  · intro F
    rw [Finset.sum_range_sub (fun k => F (oneCircuitGhost A S k : ℝ)) S]
    have h0 := oneCircuitGhost_periodic A S 0
    simp only [Nat.zero_add] at h0
    rw [h0, sub_self]

/-- Canonical `c[19]` 1-circuit parameters (`A₁₉ = 397,573,379`, `S₁₉ = 630,138,897`). -/
abbrev c19A : ℕ := 397573379
abbrev c19S : ℕ := 630138897

/-- Explicit closed-form `c[19]` rational 1-circuit ghost orbit in `ℚ`. -/
def c19GhostOrbit (k : ℕ) : ℚ :=
  oneCircuitGhost c19A c19S k

private theorem nat_hpow_eq_core (b e : ℕ) :
    b ^ e = @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ, ih]

private theorem conv_lt_of_core (b1 e1 b2 e2 : ℕ)
    (h : @LT.lt ℕ instLTNat
      (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b1 e1)
      (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b2 e2)) :
    b1 ^ e1 < b2 ^ e2 := by
  rw [nat_hpow_eq_core b1 e1, nat_hpow_eq_core b2 e2]
  exact h

/-- **Barrier `B-18` (Closed-Form `c[19]` Rational Ghost & Koopman/SOS Blindness):**
    for `S₁₉ = 630,138,897`, `c19GhostOrbit` is an `S₁₉`-periodic positive rational Collatz
    orbit remaining strictly above `2^27 = 134,217,728` and outside `ℤ` at every step, on which
    **every** real function `F : ℝ → ℝ` (arbitrary degree polynomials, SOS certificates, convex
    Lyapunov functions) telescopes identically to zero (`∑_{k < S₁₉} (F(x_{k+1}) - F(x_k)) = 0`). -/
theorem c19_rational_koopman_ghost_barrier :
    (∀ k : ℕ, c19GhostOrbit (k + c19S) = c19GhostOrbit k) ∧
    (∀ k : ℕ, k % c19S < c19A →
      2 * c19GhostOrbit (k + 1) = 3 * c19GhostOrbit k + 1) ∧
    (∀ k : ℕ, c19A ≤ k % c19S →
      2 * c19GhostOrbit (k + 1) = c19GhostOrbit k) ∧
    (∀ k : ℕ, (134217728 : ℚ) < c19GhostOrbit k) ∧
    (∀ k : ℕ, ¬ ∃ z : ℤ, c19GhostOrbit k = (z : ℚ)) ∧
    (∀ F : ℝ → ℝ,
      ∑ k ∈ Finset.range c19S, (F (c19GhostOrbit (k + 1) : ℝ) - F (c19GhostOrbit k : ℝ)) = 0) :=
  oneCircuit_rational_koopman_ghost_of_bracket (p0 := 225644606) (q0 := 357638239)
    (A := 397573379) (S := 630138897)
    (by decide) (by decide) (by decide) (by decide)
    (conv_lt_of_core 2 357638239 3 225644606 CollatzLean.conv_225644606_357638239)
    (conv_lt_of_core 3 397573379 2 630138897 CollatzLean.conv_397573379_630138897)

/-- Explicit Non-Vacuity Witness for `cycle_odd_second_moment_variance_bound` algebraic premise:
    `(c19S, c19A)` satisfies `306 * c19S + 1 ≤ 485 * c19A` and `1 ≤ c19A`. -/
example : 1 ≤ c19A ∧ 306 * c19S + 1 ≤ 485 * c19A := by
  decide

end CollatzAnalytic.KoopmanMomentBarrier
