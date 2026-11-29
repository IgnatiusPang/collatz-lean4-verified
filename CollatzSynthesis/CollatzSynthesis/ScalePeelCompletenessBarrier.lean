import CollatzAnalytic.EffectiveMultiTermSUnit

/-!
# Phase 65 (Track A5): `ScalePeel` is complete, hence carries no information beyond `D ∤ wordC`

Question tested: for a cycle word with one low hill and several giant hills, does an
arbitrary-depth `ScalePeel` chain reduce the cycle equation to a genuinely shorter (few-term)
`{2, 3}` equation?

Answer (barrier **B-33**): no. Peeling never leaves the `⟨2, 3⟩`-orbit of the residue class of
the starting value, and plain reduction mod `D` is already a one-step peel:

* `scalePeel_orbit_class`: `ScalePeel D r r' → ∃ a b, D ∣ r - 2^a * 3^b * r'`.
* `scalePeel_emod`: `ScalePeel D r (r % D)` for every odd `D`.
* `scalePeel_small_residual_iff_not_dvd`: for every odd `D > 0` and **every** `r`,
  `(∃ R, ScalePeel D r R ∧ R ≠ 0 ∧ |R| < D) ↔ ¬ D ∣ r`.

So the hypothesis of `split_scale_cascade_no_cycle` is equivalent to its own conclusion
`D ∤ wordC S w`, uniformly in the word shape (hill pattern, number of clusters, `S`, `A`). A
`ScalePeel` chain is a certificate format for non-divisibility, not a mechanism that shortens the
equation. Live escape: bounds on the residual that use the hill structure of `wordC` itself
(size or digit information), not the peel relation.
-/

namespace CollatzSynthesis.ScalePeelCompletenessBarrier

open CollatzAnalytic.EffectiveMultiTermSUnit CollatzAnalytic.TwoSwapCutRotation

/-- Peeling stays inside the `⟨2, 3⟩`-orbit of the residue class modulo `D`. -/
theorem scalePeel_orbit_class {D r r' : ℤ} (h : ScalePeel D r r') :
    ∃ a b : ℕ, D ∣ r - (2 : ℤ) ^ a * (3 : ℤ) ^ b * r' := by
  induction h with
  | refl r => exact ⟨0, 0, by simp⟩
  | peel2 a c r r' heq _ =>
    refine ⟨a, 0, -c, ?_⟩
    rw [pow_zero, mul_one, ← heq]; ring
  | peel3 b c r r' heq _ =>
    refine ⟨0, b, -c, ?_⟩
    rw [pow_zero, one_mul, ← heq]; ring
  | trans _ _ ih1 ih2 =>
    obtain ⟨a, b, k1, h1⟩ := ih1
    obtain ⟨c, d, k2, h2⟩ := ih2
    refine ⟨a + c, b + d, k1 + (2 : ℤ) ^ a * (3 : ℤ) ^ b * k2, ?_⟩
    rw [pow_add, pow_add]
    linear_combination h1 + (2 : ℤ) ^ a * (3 : ℤ) ^ b * h2

/-- Reduction modulo an odd `D` is a single (trivial-scale) peel. -/
theorem scalePeel_emod (D r : ℤ) (hD2 : D % 2 ≠ 0) : ScalePeel D r (r % D) :=
  ScalePeel.peel2 0 (-(r / D)) r (r % D)
    (by rw [pow_zero, one_mul, Int.emod_def]; ring) hD2

/-- **`ScalePeel` Completeness Barrier (`scalePeel_small_residual_iff_not_dvd`, B-33):** for
    every odd `D > 0` and every `r`, a peel chain to a nonzero residual below `D` exists
    **iff** `D ∤ r`. -/
theorem scalePeel_small_residual_iff_not_dvd (D r : ℤ) (hD : 0 < D) (hD2 : D % 2 ≠ 0) :
    (∃ R : ℤ, ScalePeel D r R ∧ R ≠ 0 ∧ |R| < D) ↔ ¬ D ∣ r := by
  constructor
  · rintro ⟨R, hpeel, hne, hlt⟩ hdvd
    have hR : D ∣ R := (scalePeel_dvd_iff hpeel).mp hdvd
    have := Int.le_abs_of_dvd hne hR
    linarith
  · intro hnd
    refine ⟨r % D, scalePeel_emod D r hD2, ?_, ?_⟩
    · intro h0
      exact hnd (Int.dvd_of_emod_eq_zero h0)
    · have h1 := Int.emod_nonneg r hD.ne'
      have h2 := Int.emod_lt_of_pos r hD
      rw [abs_of_nonneg h1]; exact h2

/-- Word-level form: the cascade hypothesis of `split_scale_cascade_no_cycle` is equivalent to
    `D ∤ wordC S w`, for every word with `3^A < 2^S`. -/
theorem scalePeel_cascade_hypothesis_iff_not_dvd (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool)
    (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    (∃ R : ℤ, ScalePeel ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) (wordC S w : ℤ) R ∧ R ≠ 0 ∧
        |R| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ↔
      ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w := by
    have : ((3 ^ onesTotal S w : ℕ) : ℤ) < ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast hratio
    push_cast at this; linarith
  have hodd : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) % 2 ≠ 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega⟩
    have h3 : Odd ((3 : ℤ) ^ onesTotal (k + 1) w) := Odd.pow (by decide)
    have h2 : Even ((2 : ℤ) ^ (k + 1)) := by
      rw [pow_succ]; exact even_two.mul_left _
    have := (h2.sub_odd h3)
    rw [Int.odd_iff] at this
    omega
  exact scalePeel_small_residual_iff_not_dvd _ _ hpos hodd

/-- **Non-vacuity above `2^27`:** at `D = 2^30 - 3^18 = 686,321,335 > 2^27` and
    `r = 2^40 + 1`, a peel chain to the nonzero residual `r % D` below `D` exists. -/
example : ∃ D r : ℤ, 2 ^ 27 < D ∧ D % 2 ≠ 0 ∧ ¬ D ∣ r ∧
    ∃ R : ℤ, ScalePeel D r R ∧ R ≠ 0 ∧ |R| < D := by
  refine ⟨2 ^ 30 - 3 ^ 18, 2 ^ 40 + 1, by norm_num, by decide, by decide, ?_⟩
  exact (scalePeel_small_residual_iff_not_dvd _ _ (by norm_num) (by decide)).mpr (by decide)

end CollatzSynthesis.ScalePeelCompletenessBarrier
