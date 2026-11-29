import CollatzLean.OverflowCarryTransducer
import CollatzLean.AdaptiveCarrySieve20
import CollatzLean.ExcursionCascade28Cond
import CollatzLean.OverflowTapeAncestorBridge
import CollatzAnalytic.CyclicShiftHornerResultant
import CollatzAnalytic.MultiTermSUnitCluster
import CollatzAnalytic.GaloisCycleHeightBounds
import CollatzAnalytic.UnconditionalCycles
import CollatzSynthesis.AdelicProductRigidity
import CollatzSynthesis.BiRadixRound2Laws
import CollatzSynthesis.PreMersenneWhipBarrier

/-!
# `BiRadixCarrySystem` bridges and the Phase 64 record (formerly `CarryWangSystem` v6)

Round-3 upgrades across all six objects and core-wall attacks; the three cross-fibre bridges.

Packages the Phase 64 theorems on top of `biradix_phase63_round2_synthesis`:

1. **Object #1 v6 / Attack A1:** uniform overflow carry-transfer operator
   (`overflow_carry_transducer_total`), adaptive 2-stage `W = 16 + 4 = 20` sieve
   (`492,557 / 524,288 ≈ 93.95%` of odd residues mod `2^20`), signed closed-cycle Stokes boundary.
2. **Object #2 v4 / Attack B1:** second Hasse bit-spread law and the all-roots complex Galois
   cycle equation.
3. **Object #3 v4 / Attack B1:** `Φ₃` unit-circle classification, off-circle theorem and the
   archimedean Galois height bound.
4. **Object #4 v3 / Attack B2:** foil-complete joint `(2, 3)` cycle rigidity, carry-deficiency
   exclusion and the foil separation theorem.
5. **Object #5 v3 / Attack B2:** bi-radix `ScalePeel`, 5-cluster 3-stage witness, and the
   parametric `SieveFloor (2^28) → m ≤ 29` cycle closure.
6. **Object #6 v3 / Attack A2 + `B-29`:** streak-burnout calculus, `ClusterTape.iterExact`, and the
   Pre-Mersenne Whip barrier.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.EffectiveMultiTermSUnit
open CollatzAnalytic.GaloisCycleHeightBounds

noncomputable section

/-- The dated record `Phase64Record`. -/
structure Phase64Record : Prop where
  object1_overflow_sieve20 :
    -- 1. Object #1 v6: overflow carry transducer + adaptive W = 20 sieve + signed closed-cycle Stokes
    ((∀ (W r0 : ℕ), 1 ≤ W → r0 % 2 = 1 →
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ W ∧ sumSyracuseVal (t - 1) r0 < W ∧ W ≤ sumSyracuseVal t r0 ∧
    ∀ u : ℕ, iterSyracuse t (2 ^ W * u + r0) =
    oddPart (3 ^ t * u +
    2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0))) ∧
    (16 * sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 32768 + w20Children.length =
    492557) ∧
    (∀ e ∈ w20Children,
    (e / 32) % 2 = 1 ∧ e / 32 < 2 ^ 20 ∧ w16Witness ((e / 32 % 65536) / 2) = 0 ∧
    1 ≤ e % 32 ∧
    ∀ u : ℕ, 1 ≤ u →
    iterSyracuse (e % 32) (2 ^ 20 * u + e / 32) < 2 ^ 20 * u + e / 32) ∧
    (∀ (j : ℕ), j < 32768 → 0 < w16Witness j → ∀ (a u : ℕ), 1 ≤ 16 * u + a →
    iterSyracuse (w16Witness j) (2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1))) <
    2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1))) ∧
    (∀ (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
    (∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) → ∀ left top : List ℤ,
    signedBoundaryBottom stile left top = signedBoundaryTop top →
    (MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top -
    (MvPolynomial.C p - varX) * varY * signedFluxD stile left top =
    varX * (varY ^ top.length * signedBoundaryRight stile left top -
    signedBoundaryLeft left) +
    MvPolynomial.C p * varY * ((varX ^ left.length - 1) * signedBoundaryTop top)))
  object2_hasse_galois :
    -- 2. Object #2 v4: second Hasse bit-spread law + all-roots complex Galois cycle equation
    ((∀ (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    (∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) →
    (onesTotal H w : ℤ) * ((onesTotal H w - 1 : ℕ) : ℤ) * (2 : ℤ) ^ (onesTotal H w - 2) *
    (popcount (x 0) : ℤ) +
    2 * ((onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1)) * (bitMoment (x 0) : ℤ) +
    (2 : ℤ) ^ onesTotal H w * (bitSpread (x 0) : ℤ) +
    (Polynomial.derivative (Polynomial.derivative (wordCPolyX1 H w))).eval 1 -
    ((H : ℤ) * ((H - 1 : ℕ) : ℤ) * (popcount (x H) : ℤ) +
    2 * (H : ℤ) * (bitMoment (x H) : ℤ) + (bitSpread (x H) : ℤ)) =
    (Polynomial.derivative (Polynomial.derivative (mixedBkCarryPoly H w x))).eval 1 -
    2 * (Polynomial.derivative (mixedBkCarryPoly H w x)).eval 1) ∧
    (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
    (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    ∀ ζ : ℂ, (ζ + 1) ^ onesTotal S w = ζ ^ S →
    (2 - ζ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℂ) ζ =
    (wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ))
  object3_phi3_height :
    -- 3. Object #3 v4: Φ₃ classification, off-circle roots, Galois height bound
    ((∀ A S : ℕ, phi3 ∣ ((X + 1 : Polynomial ℤ) ^ A - X ^ S) ↔
    Even A ∧ (2 * A) % 3 = S % 3) ∧
    (∀ A S : ℕ, 1 ≤ A → ¬ (Even A ∧ (2 * A) % 3 = S % 3) →
    ∀ ζ : ℂ, (ζ + 1) ^ A = ζ ^ S → ‖ζ‖ ≠ 1) ∧
    (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
    (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    ∀ ζ : ℂ, (ζ + 1) ^ onesTotal S w = ζ ^ S →
    ‖(wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ‖ ≤
    ‖2 - ζ‖ * ((((mixedBkCarryPoly S w x).eval 1 : ℤ) : ℝ) *
    max 1 ‖ζ‖ ^ (mixedBkCarryPoly S w x).natDegree)))
  object4_rigidity :
    -- 4. Object #4 v3: foil-complete joint (2, 3) rigidity + carry-deficiency exclusion
    ((∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
    (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    (unweightedBkCarrySum S w x =
    onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
    (∑ t ∈ Finset.range S, base3Sum (x t) =
    onesTotal S w + 2 * ∑ t ∈ Finset.range S, base3DoubleCarries (x (t + 1))) ∧
    (∀ t < S, w t = true →
    base3Count2 (3 * x t + 1) = base3Count2 (x t) ∧
    base3Count2 (2 * x (t + 1)) = base3Count2 (x t))) ∧
    (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    (unweightedBkCarrySum S w x ≠
    onesTotal S w + ∑ t ∈ Finset.range S, (if w t then popcount (x t) else 0) ∨
    (∑ t ∈ Finset.range S, base3Sum (x t)) % 2 ≠ onesTotal S w % 2) →
    x S ≠ x 0))
  object5_scalepeel_m29 :
    -- 5. Object #5 v3: bi-radix ScalePeel + SieveFloor (2^28) → m ≤ 29 closure
    ((∀ {D : ℤ} (g a : ℕ) (c r r' : ℤ), r + c * D = (2 : ℤ) ^ g * (3 : ℤ) ^ a * r' →
    D % 2 ≠ 0 → D % 3 ≠ 0 → ScalePeel D r r') ∧
    (SieveFloor (2 ^ 28) → ∀ (cs : List (ℕ × ℕ)) (n : ℕ), cs ≠ [] → cs.length ≤ 29 → 1 ≤ n →
    ValidCircuits cs n → iterShortcut (totalStepsCircuits cs) n = n →
    n = 1 ∨ n = 2 ∨ n = 4))
  object6_streak_burnout :
    -- 6. Object #6 v3 + B-29: streak burnout, iterExact, Pre-Mersenne Whip barrier
    ((∀ n : ℕ, n % 2 = 1 → 2 ≤ lsbOnesRun n →
    syracuseVal n = 1 ∧ lsbOnesRun (syracuseStep n) = lsbOnesRun n - 1) ∧
    (∀ n B : ℕ, 3 * n + 1 ≠ 2 * (2 ^ B - 1)) ∧
    (∀ (k : ℕ) (t : ClusterTape),
    (ClusterTape.iterExact k t).eval = iterSyracuse k t.eval ∧
    (ClusterTape.iterExact k t).cells.length ≤ t.cells.length) ∧
    (∀ (m : ℕ), 14 ≤ m → ∀ (g : ℕ → ℝ), Monotone g → ∀ (α β : ℝ), 0 ≤ α →
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧ (n = preMersenneSeed m ∨ n = whipMersenne m) ∧
    streakBurnoutPot g α β n ≤ streakBurnoutPot g α β (syracuseStep n) ∧
    (2 ≤ lsbOnesRun n ∨
    streakBurnoutPot g α β n ≤ streakBurnoutPot g α β (iterSyracuse 2 n))))

/-- The conjunction behind `phase64Record` (kept private; use the structure). -/
private theorem biradix_phase64_synthesis_conj :
    -- 1. Object #1 v6: overflow carry transducer + adaptive W = 20 sieve + signed closed-cycle Stokes
    ((∀ (W r0 : ℕ), 1 ≤ W → r0 % 2 = 1 →
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ W ∧ sumSyracuseVal (t - 1) r0 < W ∧ W ≤ sumSyracuseVal t r0 ∧
          ∀ u : ℕ, iterSyracuse t (2 ^ W * u + r0) =
            oddPart (3 ^ t * u +
              2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0))) ∧
     (16 * sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 32768 + w20Children.length =
        492557) ∧
     (∀ e ∈ w20Children,
        (e / 32) % 2 = 1 ∧ e / 32 < 2 ^ 20 ∧ w16Witness ((e / 32 % 65536) / 2) = 0 ∧
        1 ≤ e % 32 ∧
        ∀ u : ℕ, 1 ≤ u →
          iterSyracuse (e % 32) (2 ^ 20 * u + e / 32) < 2 ^ 20 * u + e / 32) ∧
     (∀ (j : ℕ), j < 32768 → 0 < w16Witness j → ∀ (a u : ℕ), 1 ≤ 16 * u + a →
        iterSyracuse (w16Witness j) (2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1))) <
          2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1))) ∧
     (∀ (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
        (∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) → ∀ left top : List ℤ,
        signedBoundaryBottom stile left top = signedBoundaryTop top →
        (MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top -
            (MvPolynomial.C p - varX) * varY * signedFluxD stile left top =
          varX * (varY ^ top.length * signedBoundaryRight stile left top -
              signedBoundaryLeft left) +
            MvPolynomial.C p * varY * ((varX ^ left.length - 1) * signedBoundaryTop top))) ∧
    -- 2. Object #2 v4: second Hasse bit-spread law + all-roots complex Galois cycle equation
    ((∀ (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
        (∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) →
        (onesTotal H w : ℤ) * ((onesTotal H w - 1 : ℕ) : ℤ) * (2 : ℤ) ^ (onesTotal H w - 2) *
              (popcount (x 0) : ℤ) +
            2 * ((onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1)) * (bitMoment (x 0) : ℤ) +
            (2 : ℤ) ^ onesTotal H w * (bitSpread (x 0) : ℤ) +
            (Polynomial.derivative (Polynomial.derivative (wordCPolyX1 H w))).eval 1 -
            ((H : ℤ) * ((H - 1 : ℕ) : ℤ) * (popcount (x H) : ℤ) +
              2 * (H : ℤ) * (bitMoment (x H) : ℤ) + (bitSpread (x H) : ℤ)) =
          (Polynomial.derivative (Polynomial.derivative (mixedBkCarryPoly H w x))).eval 1 -
            2 * (Polynomial.derivative (mixedBkCarryPoly H w x)).eval 1) ∧
     (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
        (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        ∀ ζ : ℂ, (ζ + 1) ^ onesTotal S w = ζ ^ S →
          (2 - ζ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℂ) ζ =
            (wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ)) ∧
    -- 3. Object #3 v4: Φ₃ classification, off-circle roots, Galois height bound
    ((∀ A S : ℕ, phi3 ∣ ((X + 1 : Polynomial ℤ) ^ A - X ^ S) ↔
        Even A ∧ (2 * A) % 3 = S % 3) ∧
     (∀ A S : ℕ, 1 ≤ A → ¬ (Even A ∧ (2 * A) % 3 = S % 3) →
        ∀ ζ : ℂ, (ζ + 1) ^ A = ζ ^ S → ‖ζ‖ ≠ 1) ∧
     (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
        (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        ∀ ζ : ℂ, (ζ + 1) ^ onesTotal S w = ζ ^ S →
          ‖(wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ‖ ≤
            ‖2 - ζ‖ * ((((mixedBkCarryPoly S w x).eval 1 : ℤ) : ℝ) *
              max 1 ‖ζ‖ ^ (mixedBkCarryPoly S w x).natDegree))) ∧
    -- 4. Object #4 v3: foil-complete joint (2, 3) rigidity + carry-deficiency exclusion
    ((∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
        (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        (unweightedBkCarrySum S w x =
          onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
        (∑ t ∈ Finset.range S, base3Sum (x t) =
          onesTotal S w + 2 * ∑ t ∈ Finset.range S, base3DoubleCarries (x (t + 1))) ∧
        (∀ t < S, w t = true →
          base3Count2 (3 * x t + 1) = base3Count2 (x t) ∧
          base3Count2 (2 * x (t + 1)) = base3Count2 (x t))) ∧
     (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
        (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        (unweightedBkCarrySum S w x ≠
            onesTotal S w + ∑ t ∈ Finset.range S, (if w t then popcount (x t) else 0) ∨
          (∑ t ∈ Finset.range S, base3Sum (x t)) % 2 ≠ onesTotal S w % 2) →
        x S ≠ x 0)) ∧
    -- 5. Object #5 v3: bi-radix ScalePeel + SieveFloor (2^28) → m ≤ 29 closure
    ((∀ {D : ℤ} (g a : ℕ) (c r r' : ℤ), r + c * D = (2 : ℤ) ^ g * (3 : ℤ) ^ a * r' →
        D % 2 ≠ 0 → D % 3 ≠ 0 → ScalePeel D r r') ∧
     (SieveFloor (2 ^ 28) → ∀ (cs : List (ℕ × ℕ)) (n : ℕ), cs ≠ [] → cs.length ≤ 29 → 1 ≤ n →
        ValidCircuits cs n → iterShortcut (totalStepsCircuits cs) n = n →
        n = 1 ∨ n = 2 ∨ n = 4)) ∧
    -- 6. Object #6 v3 + B-29: streak burnout, iterExact, Pre-Mersenne Whip barrier
    ((∀ n : ℕ, n % 2 = 1 → 2 ≤ lsbOnesRun n →
        syracuseVal n = 1 ∧ lsbOnesRun (syracuseStep n) = lsbOnesRun n - 1) ∧
     (∀ n B : ℕ, 3 * n + 1 ≠ 2 * (2 ^ B - 1)) ∧
     (∀ (k : ℕ) (t : ClusterTape),
        (ClusterTape.iterExact k t).eval = iterSyracuse k t.eval ∧
        (ClusterTape.iterExact k t).cells.length ≤ t.cells.length) ∧
     (∀ (m : ℕ), 14 ≤ m → ∀ (g : ℕ → ℝ), Monotone g → ∀ (α β : ℝ), 0 ≤ α →
        ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧ (n = preMersenneSeed m ∨ n = whipMersenne m) ∧
          streakBurnoutPot g α β n ≤ streakBurnoutPot g α β (syracuseStep n) ∧
          (2 ≤ lsbOnesRun n ∨
            streakBurnoutPot g α β n ≤ streakBurnoutPot g α β (iterSyracuse 2 n)))) := by
  refine ⟨⟨overflow_carry_transducer_total, adaptive_sieve20_density, adaptive_sieve20_child_sound,
      adaptive_sieve20_base_lift, signed_stokes_closed_cycle_boundary⟩,
    ⟨mixed_word_bk_second_derivative_moment, complex_galois_cycle_root_eval⟩,
    ⟨phi3_dvd_iff, galois_cycle_roots_off_unit_circle, closed_cycle_galois_height_bound⟩,
    ⟨foil_complete_joint_23_cycle_rigidity, carry_deficiency_cycle_exclusion⟩,
    ⟨fun g a c r r' h h2 h3 => ScalePeel.peel23 g a c r r' h h2 h3,
      fun hfloor cs n hne hlen hn hv hcyc =>
        CollatzAnalytic.sieve2_28_no_nontrivial_cycles_le_29 hfloor cs n hne hlen hn hv hcyc⟩,
    ⟨rising_streak_burnout, mod3_mersenne_jump_shield, clusterTape_iterExact_sound,
      no_streak_burnout_popcount_lyapunov_above_134m⟩⟩

/-- The record as an instance of `Phase64Record`. -/
theorem phase64Record : Phase64Record :=
  let h := biradix_phase64_synthesis_conj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Round-3 Unified `> 2^27` Non-Vacuity Witness Bundle:**
    * Object #1: `n = 2^20 * 129 + 359 = 135,266,663` contracts in `10` steps (adaptive `W = 20`
      child `11498 = 32 * 359 + 10`);
    * Object #6 / `B-29`: the whip `715,827,881 → 2^29 - 1 → 805,306,367` lies above `2^27` with
      `M < s < T`, and `2^29 - 1` burns one trailing bit on its rising step;
    * Object #3: the cycle shape `(A, S) = (17, 27)` (`3^17 < 2^27`) has every Galois root off the
      unit circle. -/
example :
    (134217728 < 2 ^ 20 * 129 + 359 ∧
      iterSyracuse 10 (2 ^ 20 * 129 + 359) < 2 ^ 20 * 129 + 359) ∧
    (134217728 < 536870911 ∧ 536870911 < 715827881 ∧ 715827881 < 805306367 ∧
      syracuseStep 715827881 = 536870911 ∧ syracuseStep 536870911 = 805306367 ∧
      lsbOnesRun 536870911 = 29 ∧ lsbOnesRun 805306367 = 28) ∧
    (3 ^ 17 < 2 ^ 27 ∧ ∀ ζ : ℂ, (ζ + 1) ^ 17 = ζ ^ 27 → ‖ζ‖ ≠ 1) := by
  obtain ⟨_, _, _, hw⟩ := preMersenne_whip_14
  refine ⟨⟨by decide, ?_⟩,
    ⟨by decide, hw.mersenne_lt_seed, hw.seed_lt_top, hw.step_seed, hw.step_mersenne,
      hw.run_mersenne, hw.run_top⟩,
    ⟨by decide, fun ζ h =>
      galois_cycle_roots_off_unit_circle 17 27 (by decide) (by decide) ζ h⟩⟩
  have hmem : (11498 : ℕ) ∈ w20Children := by
    unfold w20Children
    iterate 28 apply List.mem_append_left
    unfold w20Shard0
    exact List.mem_cons_self
  have h := (adaptive_sieve20_child_sound 11498 hmem).2.2.2.2 129 (by decide)
  exact h


/-! ## Cross-fiber bridges (Phase 64 architectural directive: 6 objects → 3 coupled fibre systems) -/

set_option exponentiation.threshold 30000 in
/-- **Cross-Fiber Bridge 2 — Cycle Galois–`S`-Unit Operator (`cycle_galois_sunit_operator`):**
    for a genuine positive `S`-periodic Collatz cycle `(w, x)` with `A = onesTotal S w`,
    `D = 2^S - 3^A > 0`, the following hold **simultaneously** (Objects #2 + #3 + #5):
    1. at **every** complex root `ζ` of `(ζ + 1)^A = ζ^S`: `(2 - ζ) * C_loop(ζ) = wordCPolyX1(ζ)`
       and the non-negative-coefficient height bound on `‖wordCPolyX1(ζ)‖`;
    2. off the `Φ₃` resonance `Even A ∧ (2 * A) % 3 = S % 3`, no root lies on the unit circle;
    3. `D` is coprime to every bi-radix scale `2^g * 3^a` (`1 ≤ A`);
    4. (`11801 ≤ A`, Rhin `κ = 14`) every bi-radix peel residual
       `wordC + c * D = 2^g * 3^a * R`, `R ≠ 0`, is archimedeanly large:
       `3^A ≤ |R| * (11801^22890 * S^14)`. -/
theorem cycle_galois_sunit_operator (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool) (x : ℕ → ℕ)
    (hpos : ∀ k, 1 ≤ x k) (hper : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    (∀ ζ : ℂ, (ζ + 1) ^ onesTotal S w = ζ ^ S →
      (2 - ζ) * (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℂ) ζ =
          (wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ ∧
      ‖(wordCPolyX1 S w).eval₂ (Int.castRingHom ℂ) ζ‖ ≤
        ‖2 - ζ‖ * ((((mixedBkCarryPoly S w x).eval 1 : ℤ) : ℝ) *
          max 1 ‖ζ‖ ^ (mixedBkCarryPoly S w x).natDegree)) ∧
    (1 ≤ onesTotal S w → ¬ (Even (onesTotal S w) ∧ (2 * onesTotal S w) % 3 = S % 3) →
      ∀ ζ : ℂ, (ζ + 1) ^ onesTotal S w = ζ ^ S → ‖ζ‖ ≠ 1) ∧
    (1 ≤ onesTotal S w → ∀ g a : ℕ,
      IsCoprime ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ((2 : ℤ) ^ g * (3 : ℤ) ^ a)) ∧
    (11801 ≤ onesTotal S w → ∀ (g a : ℕ) (c R : ℤ),
      (wordC S w : ℤ) + c * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) =
        (2 : ℤ) ^ g * (3 : ℤ) ^ a * R → R ≠ 0 →
      (3 : ℤ) ^ onesTotal S w ≤ |R| * ((11801 ^ 22890 : ℤ) * (S : ℤ) ^ 14)) := by
  have hcyc : x S = x 0 := by simpa using hper 0
  have hst : ∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1)) := fun t _ => h_step t
  refine ⟨fun ζ hroot => ⟨complex_galois_cycle_root_eval S w x hcyc hst ζ hroot,
      closed_cycle_galois_height_bound S w x hcyc hst ζ hroot⟩,
    fun hA hres ζ hroot => galois_cycle_roots_off_unit_circle _ S hA hres ζ hroot, ?_, ?_⟩
  · intro hA g a
    have hD2 : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) % 2 ≠ 0 := by
      have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
      have h3 : ((3 : ℤ) ^ onesTotal S w) % 2 = 1 :=
        Int.odd_iff.mp (Odd.pow (by decide))
      omega
    have hD3 : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) % 3 ≠ 0 := by
      have h3 : (3 : ℤ) ∣ (3 : ℤ) ^ onesTotal S w := dvd_pow_self 3 (by omega)
      have h2 : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ S := by
        intro hdvd
        have := Int.Prime.dvd_pow' (by norm_num : Nat.Prime 3) hdvd
        omega
      omega
    exact isCoprime_two_pow_mul_three_pow hD2 hD3 g a
  · intro hA g a c R hpeel hR
    by_contra hlt
    exact effective_rhin_kappa14_biradix_peel_no_cycle hS w hA hratio g a c R hpeel hR
      (not_le.mp hlt) x hpos hper h_step

/-- **Bridge 2 `ℤ[1/6]` Ghost-Cycle Witness `-5/7` (`bridge2_ghost_five_sevenths_foil`):**
    packages all 4-foil separations for the canonical rational ghost cycle `ghostWord57`
    (`S = 4, A = 2, D = 7, wordC = 5`) directly onto Bridge 2:
    1. `onesTotal 4 ghostWord57 = 2 ∧ wordC 4 ghostWord57 = 5 ∧ 2^4 - 3^2 = 7`;
    2. `gcd(wordC 4 ghostWord57, 7) = 1` and `(2^4 - 3^2 : ℤ) ∤ 5` (no integer cycle in `ℕ`);
    3. `Φ₃ ∣ (X + 1)^2 - X^4` (unit-circle cyclotomic resonance in Bridge 2's Galois ring);
    4. `‖7‖₂ = 1 ∧ ‖7‖₃ = 1 ∧ ∃ z₂ ∈ ℤ_[2], (2^4 - 3^2) * z₂ = -5 ∧ ‖z₂‖₂ = 1`
       (`padic_ghost_cycle_five_sevenths`: `-5/7` is a genuine `2`-adic/3-adic unit ghost). -/
theorem bridge2_ghost_five_sevenths_foil :
    onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 2 ∧
    wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 5 ∧
    2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 7 ∧
    Nat.gcd (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57)
      (2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) = 1 ∧
    ¬ ((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) ∣
      (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 : ℤ) ∧
    phi3 ∣ ((X + 1 : Polynomial ℤ) ^ 2 - X ^ 4) ∧
    (‖(7 : ℤ_[2])‖ = 1 ∧ ‖(7 : ℤ_[3])‖ = 1 ∧
      ∃ z₂ : ℤ_[2], ((2 : ℤ_[2]) ^ 4 - (3 : ℤ_[2]) ^ 2) * z₂ = -5 ∧ ‖z₂‖ = 1) := by
  obtain ⟨hA, hC, hndvd⟩ :=
    CollatzAnalytic.CyclicShiftHornerResultant.hornerShift2_det_dvd_ghost_barrier.2
  have hg : Nat.gcd (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57)
      (2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) = 1 :=
    CollatzAnalytic.MultiTermSUnitCluster.ghostWord57_gcd_eq_one
  have hD7 : 2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 7 := by
    rw [hA]; decide
  have hphi : phi3 ∣ ((X + 1 : Polynomial ℤ) ^ 2 - X ^ 4) :=
    (phi3_dvd_iff 2 4).mpr ⟨⟨1, rfl⟩, by decide⟩
  exact ⟨hA, hC, hD7, hg, hndvd, hphi, padic_ghost_cycle_five_sevenths⟩

/-- **Cross-Fiber Bridges 1, 2 & 3 (`CrossFiberRecord`):**
    * **Bridge 1 (Objects #1 + #4, completed):** the `(X, Y) = (1, 1)` scalar projection and the
      `∂_X ∂_Y` mixed-partial moment law on `SignedBivariateCarryStokes`, plus orbit-tiling
      projections deriving `odd_collatz_exact_carry_popcount_balance`, `base3Sum_two_mul`, and
      `joint_base2_base3_closed_cycle_conservation` directly from the 2D `(2, 3)` Stokes law;
    * **Bridge 2 (Objects #2 + #3 + #5, foil-complete):** `cycle_galois_sunit_operator` paired with
      `bridge2_ghost_five_sevenths_foil` (isolating `ℕ` from the `-5/7` `ℤ[1/6]` ghost);
    * **Bridge 3 (Objects #1 + #6 + `3^t`-adic ancestor filter):** overflow carry-transfer
      commutation with `ClusterTape.iterExact`, `mod 3` & `mod 3^t` iterated ancestor congruences,
      and the `mod 9` / `mod 6` two-step pre-Mersenne orphan rule (`B ≡ 3 (mod 6)` impossible for
      `v₂ = 2`, and `v₁` parity forced by `B mod 6 ∈ {1, 5}`). -/
structure CrossFiberRecord : Prop where
  bridge1_stokes :
    -- Bridge 1: Stokes (1, 1) projection, ∂_X ∂_Y mixed-partial moment, and orbit-tiling derivations
    ((∀ (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
    (∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) → ∀ left top : List ℤ,
    signedBoundaryBottom stile left top = signedBoundaryTop top →
    (q - 1) * evalOneOne (signedFluxR stile left top) -
    (p - 1) * evalOneOne (signedFluxD stile left top) =
    evalOneOne (signedBoundaryRight stile left top) -
    evalOneOne (signedBoundaryLeft left)) ∧
    (∀ (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
    (∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) → ∀ left top : List ℤ,
    (q - 1) * evalOneOneXY (signedFluxR stile left top) -
    (p - 1) * evalOneOneXY (signedFluxD stile left top) +
    q * evalOneOneX (signedFluxR stile left top) -
    (p - 1) * evalOneOneX (signedFluxD stile left top) +
    (q - 1) * evalOneOneY (signedFluxR stile left top) +
    evalOneOneY (signedFluxD stile left top) +
    q * evalOneOne (signedFluxR stile left top) +
    evalOneOne (signedFluxD stile left top) =
    (top.length : ℤ) *
    (evalOneOne (signedBoundaryRight stile left top) +
    evalOneOneX (signedBoundaryRight stile left top)) +
    p * (left.length : ℤ) *
    (evalOneOne (signedBoundaryBottom stile left top) +
    evalOneOneY (signedBoundaryBottom stile left top))) ∧
    (∀ n H : ℕ, 3 * n + 1 < 2 ^ H →
    let left : List ℤ := (padBinBits H n).map Nat.cast
    evalOneOne (signedBoundaryBottom unsignedTile23 left [1]) = 0 ∧
    evalOneOne (signedBoundaryRight unsignedTile23 left [1]) = (popcount (3 * n + 1) : ℤ) ∧
    evalOneOne (signedFluxR unsignedTile23 left [1]) = (popcount n : ℤ) ∧
    evalOneOne (signedFluxD unsignedTile23 left [1]) - 1 - (popcount n : ℤ) =
    (syracuseCarries n : ℤ) ∧
    (popcount (3 * n + 1) : ℤ) +
    (evalOneOne (signedFluxD unsignedTile23 left [1]) - 1 - (popcount n : ℤ)) =
    2 * (popcount n : ℤ) + 1) ∧
    (∀ k : ℕ,
    let top : List ℤ := (base3Digits (2 * k)).reverse.map Nat.cast
    evalOneOne (signedBoundaryRight unsignedTile23 [0] top) = 0 ∧
    evalOneOne (signedBoundaryBottom unsignedTile23 [0] top) = (base3Sum k : ℤ) ∧
    evalOneOne (signedBoundaryTop top) = (base3Sum (2 * k) : ℤ) ∧
    evalOneOne (signedFluxR unsignedTile23 [0] top) = (base3DoubleCarries k : ℤ) ∧
    (base3Sum (2 * k) : ℤ) + 2 * evalOneOne (signedFluxR unsignedTile23 [0] top) =
    2 * (base3Sum k : ℤ)) ∧
    (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
    (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    let stokesColCarry : ℕ → ℤ := fun t =>
    if w t then
    evalOneOne (signedFluxD unsignedTile23
    ((padBinBits (Nat.log 2 (3 * x t + 1) + 1) (x t)).map Nat.cast) [1]) -
    1 - (popcount (x t) : ℤ)
    else 0
    let stokesRowDouble : ℕ → ℤ := fun t =>
    evalOneOne (signedFluxR unsignedTile23 [0]
    ((base3Digits (2 * x (t + 1))).reverse.map Nat.cast))
    (∑ t ∈ Finset.range S, stokesColCarry t = (unweightedBkCarrySum S w x : ℤ) ∧
    ∑ t ∈ Finset.range S, stokesColCarry t =
    (onesTotal S w : ℤ) + ∑ t ∈ Finset.range S, if w t then (popcount (x t) : ℤ) else 0) ∧
    (∑ t ∈ Finset.range S, stokesRowDouble t =
    ∑ t ∈ Finset.range S, (base3DoubleCarries (x (t + 1)) : ℤ) ∧
    ∑ t ∈ Finset.range S, (base3Sum (x t) : ℤ) =
    (onesTotal S w : ℤ) + 2 * ∑ t ∈ Finset.range S, stokesRowDouble t)))
  bridge2_ghost_foil :
    -- Bridge 2: -5/7 ghost foil witness bundled alongside cycle_galois_sunit_operator
    (onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 2 ∧
    wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 5 ∧
    2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 7 ∧
    Nat.gcd (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57)
    (2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) = 1 ∧
    ¬ ((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) ∣
    (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 : ℤ) ∧
    phi3 ∣ ((X + 1 : Polynomial ℤ) ^ 2 - X ^ 4) ∧
    (‖(7 : ℤ_[2])‖ = 1 ∧ ‖(7 : ℤ_[3])‖ = 1 ∧
    ∃ z₂ : ℤ_[2], ((2 : ℤ_[2]) ^ 4 - (3 : ℤ_[2]) ^ 2) * z₂ = -5 ∧ ‖z₂‖ = 1))
  bridge3_ancestor_filter :
    -- Bridge 3: overflow transducer + mod 3 / mod 3^t / mod 9 Mersenne ancestor filter
    ((∀ (tape : ClusterTape) (W t r0 u : ℕ), 1 ≤ t → sumSyracuseVal (t - 1) r0 < W →
    W ≤ sumSyracuseVal t r0 → tape.eval = 2 ^ W * u + r0 →
    (ClusterTape.iterExact t tape).eval =
    oddPart (3 ^ t * u +
    2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) ∧
    (ClusterTape.iterExact t tape).cells.length ≤ tape.cells.length) ∧
    (∀ m : ℕ, (2 ^ syracuseVal m * syracuseStep m) % 3 = 1) ∧
    (∀ m B : ℕ, syracuseStep m = 2 ^ B - 1 → B % 2 = 1 ∧ syracuseVal m % 2 = 0) ∧
    (∀ t m : ℕ, (2 ^ sumSyracuseVal t m * iterSyracuse t m) % 3 ^ t = syracuseDrift t m % 3 ^ t) ∧
    (∀ m B : ℕ, syracuseStep (syracuseStep m) = 2 ^ B - 1 →
    (2 ^ (syracuseVal m + syracuseVal (syracuseStep m)) * (2 ^ B - 1)) % 9 =
    (3 + 2 ^ syracuseVal m) % 9) ∧
    (∀ m B : ℕ, syracuseStep (syracuseStep m) = 2 ^ B - 1 → syracuseVal (syracuseStep m) = 2 →
    (B % 6 ≠ 3 ∧ (B % 6 = 1 ∨ B % 6 = 5)) ∧
    ((B % 6 = 1 → syracuseVal m % 2 = 0) ∧ (B % 6 = 5 → syracuseVal m % 2 = 1))))

/-- The conjunction behind `crossFiberRecord` (kept private; use the structure). -/
private theorem biradix_cross_fiber_bridges_conj :
    -- Bridge 1: Stokes (1, 1) projection, ∂_X ∂_Y mixed-partial moment, and orbit-tiling derivations
    ((∀ (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
        (∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) → ∀ left top : List ℤ,
        signedBoundaryBottom stile left top = signedBoundaryTop top →
        (q - 1) * evalOneOne (signedFluxR stile left top) -
            (p - 1) * evalOneOne (signedFluxD stile left top) =
          evalOneOne (signedBoundaryRight stile left top) -
            evalOneOne (signedBoundaryLeft left)) ∧
     (∀ (p q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
        (∀ r d, q * r + d = p * (stile r d).1 + (stile r d).2) → ∀ left top : List ℤ,
        (q - 1) * evalOneOneXY (signedFluxR stile left top) -
            (p - 1) * evalOneOneXY (signedFluxD stile left top) +
            q * evalOneOneX (signedFluxR stile left top) -
            (p - 1) * evalOneOneX (signedFluxD stile left top) +
            (q - 1) * evalOneOneY (signedFluxR stile left top) +
            evalOneOneY (signedFluxD stile left top) +
            q * evalOneOne (signedFluxR stile left top) +
            evalOneOne (signedFluxD stile left top) =
          (top.length : ℤ) *
            (evalOneOne (signedBoundaryRight stile left top) +
              evalOneOneX (signedBoundaryRight stile left top)) +
          p * (left.length : ℤ) *
            (evalOneOne (signedBoundaryBottom stile left top) +
              evalOneOneY (signedBoundaryBottom stile left top))) ∧
     (∀ n H : ℕ, 3 * n + 1 < 2 ^ H →
        let left : List ℤ := (padBinBits H n).map Nat.cast
        evalOneOne (signedBoundaryBottom unsignedTile23 left [1]) = 0 ∧
        evalOneOne (signedBoundaryRight unsignedTile23 left [1]) = (popcount (3 * n + 1) : ℤ) ∧
        evalOneOne (signedFluxR unsignedTile23 left [1]) = (popcount n : ℤ) ∧
        evalOneOne (signedFluxD unsignedTile23 left [1]) - 1 - (popcount n : ℤ) =
          (syracuseCarries n : ℤ) ∧
        (popcount (3 * n + 1) : ℤ) +
            (evalOneOne (signedFluxD unsignedTile23 left [1]) - 1 - (popcount n : ℤ)) =
          2 * (popcount n : ℤ) + 1) ∧
     (∀ k : ℕ,
        let top : List ℤ := (base3Digits (2 * k)).reverse.map Nat.cast
        evalOneOne (signedBoundaryRight unsignedTile23 [0] top) = 0 ∧
        evalOneOne (signedBoundaryBottom unsignedTile23 [0] top) = (base3Sum k : ℤ) ∧
        evalOneOne (signedBoundaryTop top) = (base3Sum (2 * k) : ℤ) ∧
        evalOneOne (signedFluxR unsignedTile23 [0] top) = (base3DoubleCarries k : ℤ) ∧
        (base3Sum (2 * k) : ℤ) + 2 * evalOneOne (signedFluxR unsignedTile23 [0] top) =
          2 * (base3Sum k : ℤ)) ∧
     (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ), x S = x 0 →
        (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        let stokesColCarry : ℕ → ℤ := fun t =>
          if w t then
            evalOneOne (signedFluxD unsignedTile23
              ((padBinBits (Nat.log 2 (3 * x t + 1) + 1) (x t)).map Nat.cast) [1]) -
              1 - (popcount (x t) : ℤ)
          else 0
        let stokesRowDouble : ℕ → ℤ := fun t =>
          evalOneOne (signedFluxR unsignedTile23 [0]
            ((base3Digits (2 * x (t + 1))).reverse.map Nat.cast))
        (∑ t ∈ Finset.range S, stokesColCarry t = (unweightedBkCarrySum S w x : ℤ) ∧
          ∑ t ∈ Finset.range S, stokesColCarry t =
            (onesTotal S w : ℤ) + ∑ t ∈ Finset.range S, if w t then (popcount (x t) : ℤ) else 0) ∧
        (∑ t ∈ Finset.range S, stokesRowDouble t =
            ∑ t ∈ Finset.range S, (base3DoubleCarries (x (t + 1)) : ℤ) ∧
          ∑ t ∈ Finset.range S, (base3Sum (x t) : ℤ) =
            (onesTotal S w : ℤ) + 2 * ∑ t ∈ Finset.range S, stokesRowDouble t))) ∧
    -- Bridge 2: -5/7 ghost foil witness bundled alongside cycle_galois_sunit_operator
    (onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 2 ∧
      wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 5 ∧
      2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 = 7 ∧
      Nat.gcd (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57)
        (2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) = 1 ∧
      ¬ ((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) ∣
        (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57 : ℤ) ∧
      phi3 ∣ ((X + 1 : Polynomial ℤ) ^ 2 - X ^ 4) ∧
      (‖(7 : ℤ_[2])‖ = 1 ∧ ‖(7 : ℤ_[3])‖ = 1 ∧
        ∃ z₂ : ℤ_[2], ((2 : ℤ_[2]) ^ 4 - (3 : ℤ_[2]) ^ 2) * z₂ = -5 ∧ ‖z₂‖ = 1)) ∧
    -- Bridge 3: overflow transducer + mod 3 / mod 3^t / mod 9 Mersenne ancestor filter
    ((∀ (tape : ClusterTape) (W t r0 u : ℕ), 1 ≤ t → sumSyracuseVal (t - 1) r0 < W →
        W ≤ sumSyracuseVal t r0 → tape.eval = 2 ^ W * u + r0 →
        (ClusterTape.iterExact t tape).eval =
          oddPart (3 ^ t * u +
            2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) ∧
        (ClusterTape.iterExact t tape).cells.length ≤ tape.cells.length) ∧
     (∀ m : ℕ, (2 ^ syracuseVal m * syracuseStep m) % 3 = 1) ∧
     (∀ m B : ℕ, syracuseStep m = 2 ^ B - 1 → B % 2 = 1 ∧ syracuseVal m % 2 = 0) ∧
     (∀ t m : ℕ, (2 ^ sumSyracuseVal t m * iterSyracuse t m) % 3 ^ t = syracuseDrift t m % 3 ^ t) ∧
     (∀ m B : ℕ, syracuseStep (syracuseStep m) = 2 ^ B - 1 →
        (2 ^ (syracuseVal m + syracuseVal (syracuseStep m)) * (2 ^ B - 1)) % 9 =
          (3 + 2 ^ syracuseVal m) % 9) ∧
     (∀ m B : ℕ, syracuseStep (syracuseStep m) = 2 ^ B - 1 → syracuseVal (syracuseStep m) = 2 →
        (B % 6 ≠ 3 ∧ (B % 6 = 1 ∨ B % 6 = 5)) ∧
        ((B % 6 = 1 → syracuseVal m % 2 = 0) ∧ (B % 6 = 5 → syracuseVal m % 2 = 1)))) :=
  ⟨⟨signed_stokes_closed_cycle_unit_conservation,
    signed_stokes_mixed_partial_one_one,
    signed_stokes_col_odd_step_base2_balance,
    signed_stokes_row_base3_kummer_balance,
    signed_stokes_orbit_tiling_derives_joint_23_cycle_conservation⟩,
   bridge2_ghost_five_sevenths_foil,
   ⟨fun tape W t r0 u ht hprev hover heval =>
      overflow_transducer_commutes_iterExact tape W t r0 u ht hprev hover heval,
    syracuse_ancestor_mod_three,
    mersenne_ancestor_filter,
    iterSyracuse_ancestor_mod_three_pow,
    fun _ _ h => mersenne_two_step_ancestor_mod_nine h,
    fun _ _ h hv => ⟨mersenne_v2_two_orphan_mod_six h hv, mersenne_v2_two_v1_parity h hv⟩⟩⟩

/-- The record as an instance of `CrossFiberRecord`. -/
theorem crossFiberRecord : CrossFiberRecord :=
  let h := biradix_cross_fiber_bridges_conj
  ⟨h.1, h.2.1, h.2.2⟩

/-- **Cross-fiber non-vacuity & 4-foil witnesses above `2^27`:**
    * Bridge 3: `715,827,881 > 2^27` (`B = 29`) & `3,817,748,705 > 2^27` (`B = 31`) witness the
      mod-6/9 parity law (`v₁ = 1` vs `v₁ = 2`), while `B = 27` (`27 % 6 = 3`) is an orphan;
    * Bridge 2: `1 → 2 → 1` (`S = 2, A = 1, D = 1`) satisfies `cycle_galois_sunit_operator`, paired
      with `bridge2_ghost_five_sevenths_foil` (`ℤ[1/6]` ghost `-5/7`);
    * Foils 1, 3 & 4: `3n - 1` (`B-20a` + mod-3 flip `2 * 7 ≡ 2`), `5n + 1` (`13 → 33 → 83`), and
      pointwise Pre-Mersenne Whip (`715,827,881 > 2^27`) separation from density-1 contraction. -/
example :
    (134217728 < 715827881 ∧ syracuseStep 715827881 = 2 ^ 29 - 1 ∧
      syracuseVal 715827881 % 2 = 0 ∧
      (∀ m : ℕ, syracuseStep (syracuseStep m) = 2 ^ 27 - 1 → syracuseVal (syracuseStep m) ≠ 2)) ∧
    (∃ (w : ℕ → Bool) (x : ℕ → ℕ), (∀ k, 1 ≤ x k) ∧ (∀ k, x (k + 2) = x k) ∧
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) ∧ 3 ^ onesTotal 2 w < 2 ^ 2) ∧
    (Nat.gcd (wordC 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57)
      (2 ^ 4 - 3 ^ onesTotal 4 CollatzAnalytic.CyclicShiftHornerResultant.ghostWord57) = 1 ∧
      ‖(7 : ℤ_[2])‖ = 1 ∧
      ∃ z₂ : ℤ_[2], ((2 : ℤ_[2]) ^ 4 - (3 : ℤ_[2]) ^ 2) * z₂ = -5 ∧ ‖z₂‖ = 1) ∧
    ((2 * 7) % 3 = 2 ∧ base3Count2 (3 * 7 - 1) ≠ base3Count2 7 ∧
      5 * 13 + 1 = 66 ∧ PreMersenneWhip 14 715827881 536870911 805306367) := by
  obtain ⟨_, _, _, hw⟩ := preMersenne_whip_14
  have hstep : syracuseStep 715827881 = 2 ^ 29 - 1 := by rw [hw.step_seed]; norm_num
  have h27 : ∀ m : ℕ, syracuseStep (syracuseStep m) = 2 ^ 27 - 1 →
      syracuseVal (syracuseStep m) ≠ 2 := fun m hm hv =>
    (mersenne_v2_two_orphan_mod_six hm hv).1 (by decide)
  have hghost := bridge2_ghost_five_sevenths_foil
  refine ⟨⟨by decide, hstep, (mersenne_ancestor_filter 715827881 29 hstep).2, h27⟩, ?_,
    ⟨hghost.2.2.2.1, hghost.2.2.2.2.2.2.1, hghost.2.2.2.2.2.2.2.2⟩,
    ⟨by decide, by simpa using joint_23_foil_separation.2.2.1, by decide, hw⟩⟩
  refine ⟨fun k => decide (k % 2 = 0), fun k => if k % 2 = 0 then 1 else 2, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp only; split <;> decide
  · intro k
    have h : (k + 2) % 2 = k % 2 := by omega
    simp only [h]
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h1 : (k + 1) % 2 = 1 := by omega
      simp [IsCollatzStep, h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [IsCollatzStep, h, h1]
  · have hA : onesTotal 2 (fun k => decide (k % 2 = 0)) = 1 := by
      unfold onesTotal; decide
    rw [hA]; decide

end
end CollatzSynthesis
