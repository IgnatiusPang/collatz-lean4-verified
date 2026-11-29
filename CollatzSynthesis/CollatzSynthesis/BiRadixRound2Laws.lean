import CollatzLean.WindowShieldedSieve16
import CollatzLean.TropicalV4Base
import CollatzLean.TropicalV4Cert11
import CollatzLean.ClusterCollisionCalculus
import CollatzAnalytic.EffectiveMultiTermSUnit
import CollatzSynthesis.BiRadixState
import CollatzSynthesis.SignedBivariateCarryStokes
import CollatzSynthesis.MixedWordRenormalization
import CollatzSynthesis.RadixCorrelationEnergy

/-!
# `BiRadixCarrySystem` round-2 laws and the Phase 63 record (formerly `CarryWangSystem` v5)

Unifies all **6 Round-2 Engine Upgrades** across `CollatzLean`, `CollatzAnalytic`, and
`CollatzSynthesis` into `biradix_phase63_round2_synthesis` with concrete `> 2^27`
non-vacuity witnesses and zero `sorry` / `Lean.ofReduceBool`:

1. **Object #1 v5 (`WindowShieldedSieve16`, `TropicalV4Base`, `TropicalV4Cert11`, `SignedBivariateCarryStokes`):**
   - `29,864 / 32,768 = 91.14%` pure-kernel `W = 16` valuation-shielded unbounded-`popcount`
     contraction sieve (`window_shielded_sieve16_density`, `window_shielded_sieve16_universal_sound`).
   - Full sharded `popcount = 11` variable-horizon (`1 ≤ k ≤ 9`) tropical closure
     (`odd_gt_134m_popcount_eq_eleven_tropicalV4_drop`) + `popcount = 11, 12` hard-wall
     witnesses (`201,334,303` failing `k = 1..8`, `218,104,767` failing `k = 1..11`).
   - Exact signed bivariate `(p, q)` Carry–Stokes lattice identity on `ℤ`
     (`signed_bivariate_carry_stokes_identity`, `signed_bivariate_stokes_bal23`,
     `signed_bivariate_stokes_bal32`, `signed_stokes_extends_unsigned`).
2. **Object #2 v3 (`MixedWordRenormalization`):**
   - Exact slack-free unweighted carry conservation across arbitrary mixed words and closed cycles
     (`mixed_word_exact_unweighted_carry_conservation`,
     `closed_cycle_exact_unweighted_carry_conservation`) + Hasse `X = 1` first-derivative
     bit-moment flux law (`mixed_word_bk_first_derivative_moment`).
3. **Object #3 v3 (`EffectiveMultiTermSUnit`, `MixedWordRenormalization`):**
   - Effective two-sided Perron–Golden root sandwich (`perron_cycle_root_two_sided_sandwich`),
     unconditional Rhin `κ = 14` root repulsion (`perron_cycle_root_rhin_kappa14_repulsion`), and
     resonant closed-cycle polynomial carry lower bound (`closed_cycle_perron_resonant_carry_lower_bound`).
4. **Object #4 v2 & Barrier `B-28` (`RadixCorrelationEnergy`):**
   - Multi-step (`1 ≤ k ≤ 4`) 14-feature joint base-2/base-3 linear Lyapunov no-go theorem above
     `2^27` (`no_multi_step_joint_base2_base3_local_lyapunov_above_134m`), paired with all-word &
     closed-cycle base-3 Kummer conservation (`mixed_word_base3_kummer_conservation`,
     `joint_base2_base3_closed_cycle_conservation`).
5. **Object #5 v2 (`EffectiveMultiTermSUnit`):**
   - Arbitrary-depth hierarchical `{2, 3}` scale-peeling (`ScalePeel`, `scalePeel_dvd_iff`,
     `split_scale_cascade_no_cycle`, `effective_rhin_kappa14_cascade_no_cycle`) and 2-stage
     4-cluster cycle elimination (`w_cascade4_two_stage_peel_no_cycle`).
6. **Object #6 v2 (`ClusterCollisionCalculus`):**
   - Unconditional exact post-collision tape transition (`ClusterTape.stepExact`,
     `clusterTape_stepExact_sound`) and strict register erasure upon collision
     (`clusterTape_collision_erases_register`).
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean MvPolynomial
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.MultiTermSUnitCluster
open CollatzAnalytic.EffectiveMultiTermSUnit

noncomputable section

/-- **Phase 63 round-2 record (`Phase63Record`):**
    Simultaneously packages `CollatzConjecture ↔ biRadixStatePot` equivalence with all six
    Phase 63 Round-2 engine theorems across `CollatzLean`, `CollatzAnalytic`, and `CollatzSynthesis`. -/
structure Phase63Record : Prop where
  lyapunov_equiv :
    -- 0. Global Collatz ↔ bi-radix state potential Lyapunov equivalence
    (CollatzConjecture ↔
    ∃ (fs : List (BiRadixState → ℕ)) (C : ℕ),
    SyracuseControlLyapunovAbove 134217728 (biRadixStatePot fs C))
  object1_sieve16_tropical_stokes :
    -- 1. Object #1 v5: 91.14% W=16 sieve + popcount=11 tropical closure + hard walls + signed Stokes
    ((sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 32768 = 29864 ∧
    ∀ (j : ℕ), j < 32768 → 0 < w16Witness j → ∀ (u : ℕ), 1 ≤ u →
    iterSyracuse (w16Witness j) (2 ^ 16 * u + (2 * j + 1)) < 2 ^ 16 * u + (2 * j + 1)) ∧
    (∀ (n : ℕ), 134217728 < n → n % 2 = 1 → popcount n = 11 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧ tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n) ∧
    (tropicalV3Pot (iterSyracuse 9 201334303) < tropicalV3Pot 201334303 ∧
    tropicalV3Pot (iterSyracuse 12 218104767) < tropicalV3Pot 218104767) ∧
    (∀ (p : ℕ) (q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
    (∀ r d : ℤ, q * r + d = (p : ℤ) * (stile r d).1 + (stile r d).2) →
    ∀ left top : List ℤ,
    (MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top -
    (MvPolynomial.C (p : ℤ) - varX) * varY * signedFluxD stile left top =
    varX * (varY ^ top.length * signedBoundaryRight stile left top - signedBoundaryLeft left) +
    MvPolynomial.C (p : ℤ) * varY *
    (varX ^ left.length * signedBoundaryBottom stile left top - signedBoundaryTop top)))
  object2_carry_conservation :
    -- 2. Object #2 v3: Slack-free mixed-word carry conservation + Hasse bit-moment identity
    ((∀ (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    (∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) →
    unweightedBkCarrySum H w x + popcount (x H) =
    popcount (x 0) + onesTotal H w +
    ∑ t ∈ Finset.range H, if w t then popcount (x t) else 0) ∧
    (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    x S = x 0 → (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    unweightedBkCarrySum S w x =
    onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
    (∀ (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    (∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) →
    (onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1) * (popcount (x 0) : ℤ) +
    (2 : ℤ) ^ onesTotal H w * (bitMoment (x 0) : ℤ) +
    (Polynomial.derivative (wordCPolyX1 H w)).eval 1 -
    ((H : ℤ) * (popcount (x H) : ℤ) + (bitMoment (x H) : ℤ)) =
    (Polynomial.derivative (mixedBkCarryPoly H w x)).eval 1 -
    (mixedBkCarryPoly H w x).eval 1))
  object3_perron_sandwich :
    -- 3. Object #3 v3: Effective Perron-Golden two-sided sandwich + Rhin kappa=14 repulsion
    ((∀ (A S : ℕ), 1 ≤ A → 2 ≤ S → 3 ^ A < 2 ^ S →
    ∀ {ρ : ℝ}, 1 < ρ → ρ < 2 → (ρ + 1) ^ A = ρ ^ S →
    ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / ((S : ℝ) * (2 : ℝ) ^ (S - 1)) < 2 - ρ ∧
    2 - ρ ≤ (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ A)) /
    ((3 * (S : ℝ) - 2 * (A : ℝ)) * (3 : ℝ) ^ A)) ∧
    (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    x S = x 0 → (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    1 ≤ onesTotal S w → 2 ≤ S → 3 ^ onesTotal S w < 2 ^ S →
    ∃ ρ ∈ Set.Ioo (1 : ℝ) 2,
    (ρ + 1) ^ onesTotal S w = ρ ^ S ∧
    (wordCPolyX1 S w).eval₂ (Int.castRingHom ℝ) ρ *
    ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w) ≤
    6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w) *
    (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ))
  object4_multistep_barrier_kummer :
    -- 4. Object #4 v2 + B-28: Multi-step k=1..4 linear barrier + joint base-2/base-3 conservation
    ((∀ (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ (g : ℕ → ℝ), Monotone g → ∀ w : Fin 14 → ℝ,
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
    jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (iterSyracuse k n)) ∧
    (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    x S = x 0 → (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
    (unweightedBkCarrySum S w x =
    onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
    (∑ t ∈ Finset.range S, base3Sum (x t) =
    onesTotal S w + 2 * ∑ t ∈ Finset.range S, base3DoubleCarries (x (t + 1)))))
  object5_scalepeel_cascade :
    -- 5. Object #5 v2: Arbitrary-depth hierarchical {2, 3} ScalePeel cascade & 2-stage witness
    ((∀ {D r₁ r₂ : ℤ}, ScalePeel D r₁ r₂ → (D ∣ r₁ ↔ D ∣ r₂)) ∧
    (∀ {S : ℕ}, 1 ≤ S → ∀ (w : ℕ → Bool), 3 ^ onesTotal S w < 2 ^ S → ∀ (R : ℤ),
    ScalePeel ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) (wordC S w : ℤ) R →
    R ≠ 0 → |R| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w →
    ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
    ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
    (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False) ∧
    (∃ w : ℕ → Bool, onesTotal 8 w = 5 ∧ wordC 8 w = 431 ∧ ¬ ((13 : ℤ) ∣ 431)))
  object6_tape_exact :
    -- 6. Object #6 v2: Unconditional exact post-collision ClusterTape commutation & erasure
    ((∀ t : ClusterTape,
    (t.stepExact).c0 % 2 = 1 ∧
    1 ≤ (t.stepExact).c0 ∧
    (t.stepExact).eval = syracuseStep t.eval ∧
    (t.stepExact).cells.length ≤ t.cells.length) ∧
    (∀ (c0 g1 c1 : ℕ) (rest : List (Nat × Nat)),
    2 ^ g1 ≤ 3 * c0 + 1 →
    ((ClusterTape.mk c0 ((g1, c1) :: rest)).stepExact).cells.length <
    ((ClusterTape.mk c0 ((g1, c1) :: rest)).cells).length))

/-- The conjunction behind `phase63Record` (kept private; use the structure). -/
private theorem biradix_phase63_round2_synthesis_conj :
    -- 0. Global Collatz ↔ bi-radix state potential Lyapunov equivalence
    (CollatzConjecture ↔
      ∃ (fs : List (BiRadixState → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (biRadixStatePot fs C)) ∧
    -- 1. Object #1 v5: 91.14% W=16 sieve + popcount=11 tropical closure + hard walls + signed Stokes
    ((sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 32768 = 29864 ∧
      ∀ (j : ℕ), j < 32768 → 0 < w16Witness j → ∀ (u : ℕ), 1 ≤ u →
        iterSyracuse (w16Witness j) (2 ^ 16 * u + (2 * j + 1)) < 2 ^ 16 * u + (2 * j + 1)) ∧
     (∀ (n : ℕ), 134217728 < n → n % 2 = 1 → popcount n = 11 →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧ tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n) ∧
     (tropicalV3Pot (iterSyracuse 9 201334303) < tropicalV3Pot 201334303 ∧
        tropicalV3Pot (iterSyracuse 12 218104767) < tropicalV3Pot 218104767) ∧
     (∀ (p : ℕ) (q : ℤ) (stile : ℤ → ℤ → ℤ × ℤ),
        (∀ r d : ℤ, q * r + d = (p : ℤ) * (stile r d).1 + (stile r d).2) →
        ∀ left top : List ℤ,
          (MvPolynomial.C q * varY - 1) * varX * signedFluxR stile left top -
              (MvPolynomial.C (p : ℤ) - varX) * varY * signedFluxD stile left top =
            varX * (varY ^ top.length * signedBoundaryRight stile left top - signedBoundaryLeft left) +
              MvPolynomial.C (p : ℤ) * varY *
                (varX ^ left.length * signedBoundaryBottom stile left top - signedBoundaryTop top))) ∧
    -- 2. Object #2 v3: Slack-free mixed-word carry conservation + Hasse bit-moment identity
    ((∀ (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
        (∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) →
        unweightedBkCarrySum H w x + popcount (x H) =
          popcount (x 0) + onesTotal H w +
            ∑ t ∈ Finset.range H, if w t then popcount (x t) else 0) ∧
     (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
        x S = x 0 → (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        unweightedBkCarrySum S w x =
          onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
     (∀ (H : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
        (∀ t < H, IsCollatzStep (w t) (x t) (x (t + 1))) →
        (onesTotal H w : ℤ) * (2 : ℤ) ^ (onesTotal H w - 1) * (popcount (x 0) : ℤ) +
            (2 : ℤ) ^ onesTotal H w * (bitMoment (x 0) : ℤ) +
            (Polynomial.derivative (wordCPolyX1 H w)).eval 1 -
            ((H : ℤ) * (popcount (x H) : ℤ) + (bitMoment (x H) : ℤ)) =
          (Polynomial.derivative (mixedBkCarryPoly H w x)).eval 1 -
            (mixedBkCarryPoly H w x).eval 1)) ∧
    -- 3. Object #3 v3: Effective Perron-Golden two-sided sandwich + Rhin kappa=14 repulsion
    ((∀ (A S : ℕ), 1 ≤ A → 2 ≤ S → 3 ^ A < 2 ^ S →
        ∀ {ρ : ℝ}, 1 < ρ → ρ < 2 → (ρ + 1) ^ A = ρ ^ S →
        ((2 : ℝ) ^ S - (3 : ℝ) ^ A) / ((S : ℝ) * (2 : ℝ) ^ (S - 1)) < 2 - ρ ∧
        2 - ρ ≤ (6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ A)) /
          ((3 * (S : ℝ) - 2 * (A : ℝ)) * (3 : ℝ) ^ A)) ∧
     (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
        x S = x 0 → (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        1 ≤ onesTotal S w → 2 ≤ S → 3 ^ onesTotal S w < 2 ^ S →
        ∃ ρ ∈ Set.Ioo (1 : ℝ) 2,
          (ρ + 1) ^ onesTotal S w = ρ ^ S ∧
          (wordCPolyX1 S w).eval₂ (Int.castRingHom ℝ) ρ *
              ((3 * (S : ℝ) - 2 * (onesTotal S w : ℝ)) * (3 : ℝ) ^ onesTotal S w) ≤
            6 * ((2 : ℝ) ^ S - (3 : ℝ) ^ onesTotal S w) *
              (mixedBkCarryPoly S w x).eval₂ (Int.castRingHom ℝ) ρ)) ∧
    -- 4. Object #4 v2 + B-28: Multi-step k=1..4 linear barrier + joint base-2/base-3 conservation
    ((∀ (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ (g : ℕ → ℝ), Monotone g → ∀ w : Fin 14 → ℝ,
        ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
          jointBase2Base3LinearPot g w n ≤ jointBase2Base3LinearPot g w (iterSyracuse k n)) ∧
     (∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
        x S = x 0 → (∀ t < S, IsCollatzStep (w t) (x t) (x (t + 1))) →
        (unweightedBkCarrySum S w x =
          onesTotal S w + ∑ t ∈ Finset.range S, if w t then popcount (x t) else 0) ∧
        (∑ t ∈ Finset.range S, base3Sum (x t) =
          onesTotal S w + 2 * ∑ t ∈ Finset.range S, base3DoubleCarries (x (t + 1))))) ∧
    -- 5. Object #5 v2: Arbitrary-depth hierarchical {2, 3} ScalePeel cascade & 2-stage witness
    ((∀ {D r₁ r₂ : ℤ}, ScalePeel D r₁ r₂ → (D ∣ r₁ ↔ D ∣ r₂)) ∧
     (∀ {S : ℕ}, 1 ≤ S → ∀ (w : ℕ → Bool), 3 ^ onesTotal S w < 2 ^ S → ∀ (R : ℤ),
        ScalePeel ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) (wordC S w : ℤ) R →
        R ≠ 0 → |R| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w →
        ¬ (((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) ∧
        ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
          (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False) ∧
     (∃ w : ℕ → Bool, onesTotal 8 w = 5 ∧ wordC 8 w = 431 ∧ ¬ ((13 : ℤ) ∣ 431))) ∧
    -- 6. Object #6 v2: Unconditional exact post-collision ClusterTape commutation & erasure
    ((∀ t : ClusterTape,
        (t.stepExact).c0 % 2 = 1 ∧
        1 ≤ (t.stepExact).c0 ∧
        (t.stepExact).eval = syracuseStep t.eval ∧
        (t.stepExact).cells.length ≤ t.cells.length) ∧
     (∀ (c0 g1 c1 : ℕ) (rest : List (Nat × Nat)),
        2 ^ g1 ≤ 3 * c0 + 1 →
        ((ClusterTape.mk c0 ((g1, c1) :: rest)).stepExact).cells.length <
          ((ClusterTape.mk c0 ((g1, c1) :: rest)).cells).length)) := by
  refine ⟨collatz_iff_biRadixStatePot_lyapunov,
    ⟨⟨window_shielded_sieve16_density, window_shielded_sieve16_universal_sound⟩,
      odd_gt_134m_popcount_eq_eleven_tropicalV4_drop,
      ⟨tropicalV3Pot_fails_k8_on_201334303_and_drops_k9.2.2.2.2,
        tropicalV3Pot_fails_k11_on_218104767_and_drops_k12.2.2.2.2⟩,
      fun p q stile htile left top => signed_bivariate_carry_stokes_identity p q stile htile left top⟩,
    ⟨mixed_word_exact_unweighted_carry_conservation,
      closed_cycle_exact_unweighted_carry_conservation,
      mixed_word_bk_first_derivative_moment⟩,
    ⟨fun A S hA hS hr ρ hlo hhi hroot =>
        perron_cycle_root_two_sided_sandwich A S hA hS hr hlo hhi hroot,
      fun S w x hcyc hst hA hS hr =>
        let ⟨ρ, hmem, hroot, _, _, hb⟩ :=
          closed_cycle_perron_resonant_carry_lower_bound S w x hcyc hst hA hS hr
        ⟨ρ, hmem, hroot, hb⟩⟩,
    ⟨no_multi_step_joint_base2_base3_local_lyapunov_above_134m,
      joint_base2_base3_closed_cycle_conservation⟩,
    ⟨fun h => scalePeel_dvd_iff h,
      fun {S} hS w hr R hc hne hlt => split_scale_cascade_no_cycle hS w hr R hc hne hlt,
      ⟨_, w_cascade4_two_stage_peel_no_cycle.1, w_cascade4_two_stage_peel_no_cycle.2.1,
        w_cascade4_two_stage_peel_no_cycle.2.2.1⟩⟩,
    ⟨clusterTape_stepExact_sound, clusterTape_collision_erases_register⟩⟩

/-- The record as an instance of `Phase63Record`. -/
theorem phase63Record : Phase63Record :=
  let h := biradix_phase63_round2_synthesis_conj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Round-2 Unified `> 2^27` Non-Vacuity Witness Bundle Across Engines #1, #4, #6:**
    Verifies concrete witnesses strictly above `134,217,728` without `sorry` or `ofReduceBool`. -/
example :
    (let n1 := 2 ^ 16 * 2048 + 1;
      134217728 < n1 ∧ iterSyracuse (w16Witness 0) n1 < n1) ∧
    (134217728 < 201334303 ∧ popcount 201334303 = 11 ∧
      tropicalV3Pot (iterSyracuse 9 201334303) < tropicalV3Pot 201334303) ∧
    (134217728 < 218104767 ∧ popcount 218104767 = 12 ∧
      tropicalV3Pot (iterSyracuse 12 218104767) < tropicalV3Pot 218104767) ∧
    (let n4 := 150063851;
      134217728 < n4 ∧ n4 < iterSyracuse 4 n4) ∧
    (let t := ClusterTape.mk 15 [(4, 1), (10, 3), (20, 5)];
      134217728 < t.eval ∧ (t.stepExact).eval = syracuseStep t.eval ∧
      (t.stepExact).cells.length < t.cells.length) := by
  have h1 : let n1 := 2 ^ 16 * 2048 + 1;
      134217728 < n1 ∧ iterSyracuse (w16Witness 0) n1 < n1 :=
    ⟨by decide, window_shielded_sieve16_universal_sound 0 (by decide) (by decide) 2048 (by decide)⟩
  have h201 := tropicalV3Pot_fails_k8_on_201334303_and_drops_k9
  have h218 := tropicalV3Pot_fails_k11_on_218104767_and_drops_k12
  have h4 : 134217728 < (150063851 : ℕ) ∧ (150063851 : ℕ) < iterSyracuse 4 150063851 := by
    have hs1 : syracuseStep 150063851 = 225095777 := by
      unfold syracuseStep
      rw [show 3 * 150063851 + 1 = 2 ^ 1 * 225095777 by decide, oddPart_two_pow_mul_odd_62 1 _ (by decide)]
    have hs2 : syracuseStep 225095777 = 168821833 := by
      unfold syracuseStep
      rw [show 3 * 225095777 + 1 = 2 ^ 2 * 168821833 by decide, oddPart_two_pow_mul_odd_62 2 _ (by decide)]
    have hs3 : syracuseStep 168821833 = 126616375 := by
      unfold syracuseStep
      rw [show 3 * 168821833 + 1 = 2 ^ 2 * 126616375 by decide, oddPart_two_pow_mul_odd_62 2 _ (by decide)]
    have hs4 : syracuseStep 126616375 = 189924563 := by
      unfold syracuseStep
      rw [show 3 * 126616375 + 1 = 2 ^ 1 * 189924563 by decide, oddPart_two_pow_mul_odd_62 1 _ (by decide)]
    have hit4 : iterSyracuse 4 150063851 = 189924563 := by
      change syracuseStep (syracuseStep (syracuseStep (syracuseStep 150063851))) = _
      rw [hs1, hs2, hs3, hs4]
    omega
  have h6 : let t := ClusterTape.mk 15 [(4, 1), (10, 3), (20, 5)];
      134217728 < t.eval ∧ (t.stepExact).eval = syracuseStep t.eval ∧
      (t.stepExact).cells.length < t.cells.length := by
    intro t
    exact ⟨by decide, (clusterTape_stepExact_sound t).2.2.1,
      clusterTape_collision_erases_register 15 4 1 [(10, 3), (20, 5)] (by decide)⟩
  exact ⟨h1, ⟨h201.1, h201.2.2.1, h201.2.2.2.2⟩, ⟨h218.1, h218.2.2.1, h218.2.2.2.2⟩, h4, h6⟩

end
end CollatzSynthesis
