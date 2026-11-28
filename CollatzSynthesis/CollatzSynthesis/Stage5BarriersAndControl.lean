import CollatzSynthesis.Stage4ConditionalClosure
import CollatzSynthesis.LogarithmicDensity
import CollatzLean.ConwayFractran
import CollatzLean.MultiplierRigidity
import CollatzLean.Blueprint

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean Filter Topology

noncomputable section

/-!
# Stage 5: No-Go Barriers, Inverse Branching, Periodic Eisenstein Loops, & Switched Control

Formalizes both halves of the structural landscape around Collatz:

1. **No-Go Filter 1 — Conway FRACTRAN / Minsky Non-Halting Barrier (`ConwayFractran`):**
   Generalized residue-class affine maps (`fractran_rule_depends_only_on_mod`) explicitly admit
   nontrivial periodic cycles (`loopFractran` at `5 ↔ 7`) and unboundedly divergent trajectories
   (`divergeFractran`: `5 * 2^k`), proving arithmetic-blind graph arguments cannot prove Collatz.
2. **No-Go Filter 2 — Phase Transitions & Measure-Zero Blindness (`MultiplierRigidity`, `LogarithmicDensity`):**
   Formalizes that bounded sets and periodic cycles have natural and logarithmic density `0`, that
   `HasNatDensityOne` / `HasLogDensityOne` and `TaoAlmostBoundedOrbits` are completely blind to
   bounded-set exceptions (such as a finite nontrivial cycle), and packages the odd-multiplier
   phase transition trichotomy (`q = 1` vs `q = 3` vs `q ≥ 5`).
3. **Productive Engine #2 — Periodic Eisenstein Loop Cancellation & Disjoint Inverse Branches:**
   Proves the closed-orbit Breuil–Kisin Eisenstein cancellation identity
   `(bkOrbitCarryPoly o x).eval 1 = (bkOrbitPolySum o x).eval 1 + o` when `iterSyracuse o x = x`
   and counts the `Q * I` disjoint `2`-step convergent integers in `crandallConvergentGrid Q I`
   contrasted against `3ℤ` Crandall dead ends.
4. **Productive Engine #1 — Switched Network Controllability & 5-Way Equivalence:**
   Contrasts unconstrained adversarial parity switching (which diverges as `(1 + k/2) * x` on all-odd
   controls) against the `2`-adic Steiner wall (`no_infinite_odd_shortcut_rail`), and bundles the
   5-way global equivalence `switched_controllability_five_way_equivalence`.
-/

/-! ### 1. No-Go Filter 1: Conway FRACTRAN / Minsky Non-Halting Barrier -/

private theorem iterFractranOpt_add (a b : ℕ) (prog : FractranProg) (n m : ℕ)
    (ha : iterFractranOpt a prog n = some m) :
    iterFractranOpt (a + b) prog n = iterFractranOpt b prog m := by
  induction a generalizing n with
  | zero =>
    simp only [iterFractranOpt, Option.some.injEq] at ha
    subst ha
    rw [Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterFractranOpt] at ha ⊢
    cases hs : fractranStep prog n with
    | none =>
      rw [hs] at ha
      cases ha
    | some n' =>
      rw [hs] at ha
      exact ih n' ha

/-- 2-state Minsky machine toggling `s = 0 ↔ s = 1` forever. -/
def loopMinsky : ℕ → MinskyInstr
  | 0 => .jzdec0 1 1
  | 1 => .jzdec0 0 0
  | _ => .halt

def loopTags : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | _ => 11

def loopFractran : FractranProg :=
  compileRange loopTags loopMinsky 2

/-- Conway FRACTRAN Non-Halting Loop Barrier: generalized residue-class affine maps
    (`matchingRule` depending only mod `denomProd`) admit nontrivial periodic cycles (`5 → 7 → 5`). -/
theorem conway_fractran_nontrivial_loop_barrier :
    (∀ m n, m % denomProd loopFractran = n % denomProd loopFractran →
      matchingRule loopFractran m = matchingRule loopFractran n) ∧
    iterFractranOpt 1 loopFractran 5 = some 7 ∧
    iterFractranOpt 2 loopFractran 5 = some 5 ∧
    (∀ k : ℕ, iterFractranOpt (2 * k) loopFractran 5 = some 5) := by
  refine ⟨fun m n h => fractran_rule_depends_only_on_mod loopFractran m n h, by decide, by decide, ?_⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hadd : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hadd, iterFractranOpt_add 2 (2 * k) loopFractran 5 5 (by decide)]
    exact ih

/-- 1-state Minsky machine unconditionally incrementing `r0 := r0 + 1`. -/
def divergeMinsky : ℕ → MinskyInstr
  | 0 => .inc0 0
  | _ => .halt

def divergeTags : ℕ → ℕ
  | 0 => 5
  | _ => 7

def divergeFractran : FractranProg :=
  compileRange divergeTags divergeMinsky 1

private theorem validStateTags_divergeTags : ValidStateTags 1 divergeTags := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    decide
  · intro s1 s2 hs1 hs2 hne
    omega

private theorem instrBounded_divergeMinsky :
    ∀ s, s < 1 → instrBounded 1 (divergeMinsky s) := by
  intro s hs
  have hs0 : s = 0 := by omega
  subst hs0
  simp [divergeMinsky, instrBounded]

private theorem iterMinskyOpt_diverge (k r0 : ℕ) :
    iterMinskyOpt k divergeMinsky (0, r0, 0) = some (0, r0 + k, 0) := by
  induction k generalizing r0 with
  | zero => simp [iterMinskyOpt]
  | succ k ih =>
    simp only [iterMinskyOpt, minskyStep, divergeMinsky]
    rw [ih (r0 + 1), Nat.add_assoc, Nat.add_comm 1 k]

private theorem succ_lt_two_pow_succ_s5 (n : ℕ) : n + 1 < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem lt_two_pow_succ_s5 (B : ℕ) : B < 2 ^ (B + 1) :=
  Nat.lt_of_succ_lt (succ_lt_two_pow_succ_s5 B)

/-- Conway FRACTRAN Divergent Orbit Barrier: `divergeFractran` simulates unbounded counter
    growth `5 ↦ 5 * 2^k`, exceeding every bound `B : ℕ`. -/
theorem conway_fractran_divergent_orbit_barrier :
    (∀ k : ℕ, iterFractranOpt k divergeFractran 5 = some (5 * 2 ^ k)) ∧
    (∀ B : ℕ, ∃ k y : ℕ, iterFractranOpt k divergeFractran 5 = some y ∧ B < y) := by
  have hmain : ∀ k : ℕ, iterFractranOpt k divergeFractran 5 = some (5 * 2 ^ k) := by
    intro k
    have hsim := compileMinsky_simulates_steps 1 divergeTags divergeMinsky
      validStateTags_divergeTags instrBounded_divergeMinsky k (0, 0, 0) (by decide)
    have henc0 : encodeCfg divergeTags (0, 0, 0) = 5 := by decide
    have hm := iterMinskyOpt_diverge k 0
    rw [henc0, hm] at hsim
    change iterFractranOpt k divergeFractran 5 = some (encodeCfg divergeTags (0, 0 + k, 0)) at hsim
    simpa [encodeCfg, divergeTags] using hsim
  refine ⟨hmain, fun B => ⟨B + 1, 5 * 2 ^ (B + 1), hmain (B + 1), ?_⟩⟩
  have hlt := lt_two_pow_succ_s5 B
  omega

/-! ### 2. No-Go Filter 2: Phase Transitions & Measure-Zero Exception Blindness -/

theorem natCount_le_of_bounded (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
    (hB : ∀ n, P n → n ≤ B) (N : ℕ) : natCount P N ≤ B := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases le_or_gt (N + 1) B with hle | hgt
    · exact le_trans (natCount_le P (N + 1)) hle
    · have hnp : ¬ P (N + 1) := fun hp => absurd (hB (N + 1) hp) (by omega)
      simp only [natCount, Finset.sum_range_succ, hnp, ↓reduceIte, add_zero]
      exact ih

/-- Any bounded predicate has natural density `0`. -/
theorem bounded_pred_hasNatDensityZero (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
    (hB : ∀ n, P n → n ≤ B) : HasNatDensityZero P := by
  unfold HasNatDensityZero
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil ((B : ℝ) / ε) + 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hceil : (B : ℝ) / ε < (N : ℝ) := by
    have h1 : (B : ℝ) / ε ≤ (Nat.ceil ((B : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((B : ℝ) / ε) : ℝ) < (Nat.ceil ((B : ℝ) / ε) + 1 : ℕ) := by
      push_cast; linarith
    have h3 : ((Nat.ceil ((B : ℝ) / ε) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hB_lt : (B : ℝ) < ε * (N : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hceil
  have hcnt : (natCount P N : ℝ) ≤ (B : ℝ) := by exact_mod_cast natCount_le_of_bounded P B hB N
  have hnn : 0 ≤ (natCount P N : ℝ) / (N : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc
    (natCount P N : ℝ) / (N : ℝ) ≤ (B : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hcnt hN_pos.le
    _ < (ε * (N : ℝ)) / (N : ℝ) := div_lt_div_of_pos_right hB_lt hN_pos
    _ = ε := mul_div_cancel_right₀ ε (ne_of_gt hN_pos)

/-- Any bounded predicate has logarithmic density `0`. -/
theorem bounded_pred_hasLogDensityZero (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
    (hB : ∀ n, P n → n ≤ B) : HasLogDensityZero P :=
  natDensityZero_implies_logDensityZero P (bounded_pred_hasNatDensityZero P B hB)

private theorem iterCollatz_period_mul_s5 (x₀ p q : ℕ) (hcyc : iterCollatz p x₀ = x₀) :
    iterCollatz (p * q) x₀ = x₀ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterCollatz_add, hcyc, ih]

theorem cycle_orbit_bounded_by_prefixMax (x₀ p : ℕ) (hp : 1 ≤ p) (hcyc : iterCollatz p x₀ = x₀)
    (j : ℕ) : iterCollatz j x₀ ≤ prefixMax x₀ p := by
  have hmod : iterCollatz j x₀ = iterCollatz (j % p) x₀ := by
    calc
      iterCollatz j x₀ = iterCollatz (p * (j / p) + j % p) x₀ := by
        rw [Nat.div_add_mod]
      _ = iterCollatz (j % p) (iterCollatz (p * (j / p)) x₀) := iterCollatz_add _ _ _
      _ = iterCollatz (j % p) x₀ := by rw [iterCollatz_period_mul_s5 x₀ p (j / p) hcyc]
  rw [hmod]
  exact iterCollatz_le_prefixMax x₀ p (j % p) (Nat.le_of_lt (Nat.mod_lt j hp))

/-- Every periodic Collatz orbit has natural density `0` AND logarithmic density `0`. -/
theorem cycle_orbit_hasNatAndLogDensityZero (x₀ p : ℕ) (hp : 1 ≤ p)
    (hcyc : iterCollatz p x₀ = x₀) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n → ∃ j, iterCollatz j x₀ = n) :
    HasNatDensityZero P ∧ HasLogDensityZero P := by
  have hB : ∀ n, P n → n ≤ prefixMax x₀ p := by
    intro n hn
    obtain ⟨j, rfl⟩ := hP n hn
    exact cycle_orbit_bounded_by_prefixMax x₀ p hp hcyc j
  exact ⟨bounded_pred_hasNatDensityZero P _ hB, bounded_pred_hasLogDensityZero P _ hB⟩

private theorem natCount_and_not_le (Good Exc : ℕ → Prop) [DecidablePred Good] [DecidablePred Exc]
    (N : ℕ) : natCount (fun n => Good n ∧ ¬ Exc n) N ≤ natCount Good N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [natCount, Finset.sum_range_succ] at ih ⊢
    by_cases hg : Good (N + 1) <;> by_cases he : Exc (N + 1) <;>
      simp only [hg, he, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
        ↓reduceIte] <;> omega

private theorem natCount_le_and_not_add (Good Exc : ℕ → Prop) [DecidablePred Good]
    [DecidablePred Exc] (N : ℕ) :
    natCount Good N ≤ natCount (fun n => Good n ∧ ¬ Exc n) N + natCount Exc N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [natCount, Finset.sum_range_succ] at ih ⊢
    by_cases hg : Good (N + 1) <;> by_cases he : Exc (N + 1) <;>
      simp only [hg, he, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
        ↓reduceIte] <;> omega

/-- Natural density `1` and logarithmic density `1` are both blind to removing any bounded
    set `Exc` of exceptions (e.g., any finite nontrivial cycle). -/
theorem bulk_density_one_blind_to_bounded_exceptions (Good Exc : ℕ → Prop)
    [DecidablePred Good] [DecidablePred Exc] (B : ℕ) (hExc : ∀ n, Exc n → n ≤ B)
    (hGood : HasNatDensityOne Good) :
    HasNatDensityOne (fun n => Good n ∧ ¬ Exc n) ∧
    HasLogDensityOne (fun n => Good n ∧ ¬ Exc n) := by
  have hnat : HasNatDensityOne (fun n => Good n ∧ ¬ Exc n) := by
    unfold HasNatDensityOne
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hGood (ε / 2) (by linarith)
    have hExc0 := bounded_pred_hasNatDensityZero Exc B hExc
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hExc0 (ε / 2) (by linarith)
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have h1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have h2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hpos_N : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    have hg_dist : |(natCount Good N : ℝ) / (N : ℝ) - 1| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N h1
    have hle1 : (natCount (fun n => Good n ∧ ¬ Exc n) N : ℝ) / (N : ℝ) ≤
        (natCount Good N : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hpos_N.le
      exact_mod_cast natCount_and_not_le Good Exc N
    have hle2 : (natCount Good N : ℝ) / (N : ℝ) ≤
        (natCount (fun n => Good n ∧ ¬ Exc n) N : ℝ) / (N : ℝ) +
          (natCount Exc N : ℝ) / (N : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hpos_N.le
      exact_mod_cast natCount_le_and_not_add Good Exc N
    have hg_lo : -(ε / 2) < (natCount Good N : ℝ) / (N : ℝ) - 1 := (abs_lt.mp hg_dist).1
    have hg_hi : (natCount Good N : ℝ) / (N : ℝ) - 1 < ε / 2 := (abs_lt.mp hg_dist).2
    have he_lt : (natCount Exc N : ℝ) / (N : ℝ) < ε / 2 := by
      have hdist := hN₂ N h2
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨hnat, natDensityOne_implies_logDensityOne _ hnat⟩

/-- `TaoAlmostBoundedOrbits` (logarithmic-density boundedness) holds even if a finite bounded set
    of counterexamples `n ≤ B` never converges — demonstrating logarithmic-density blindness. -/
theorem tao_almost_bounded_blind_to_bounded_exceptions (B : ℕ)
    (h : ∀ n, B < n → CollatzReachesOne n) : TaoAlmostBoundedOrbits := by
  classical
  intro f hf ε hε
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf 1)
  let M₀ : ℕ := max M₁ B
  have hlw_bd : ∀ N : ℕ,
      logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N ≤ harmonic M₀ := by
    intro N
    have hsub :
        logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N ≤ logWeight (fun _ => True) M₀ := by
      unfold logWeight
      have hterm : ∀ i : ℕ, M₀ ≤ i →
          (if (¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1)) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) = 0 := by
        intro i hi
        have hf1 : 1 ≤ f (i + 1) := hM₁ (i + 1) (by omega)
        have hBi : B < i + 1 := by omega
        obtain ⟨k, hk⟩ := h (i + 1) hBi
        have hex : ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) := ⟨k, by rw [hk]; exact hf1⟩
        simp [hex]
      rcases Nat.le_total N M₀ with hNM | hMN
      · calc
          ∑ i ∈ Finset.range N,
              (if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)
              ≤ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℚ)⁻¹ := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hnot : ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1)
                · simp only [hnot]; exact le_rfl
                · simp only [hnot]; positivity
          _ ≤ ∑ i ∈ Finset.range M₀, ((i + 1 : ℕ) : ℚ)⁻¹ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) ?_
                intro _ _ _; positivity
          _ = ∑ i ∈ Finset.range M₀, if True then ((i + 1 : ℕ) : ℚ)⁻¹ else 0 := by
                refine Finset.sum_congr rfl fun _ _ => by simp
      · have hsplit : N = M₀ + (N - M₀) := by omega
        calc
          ∑ i ∈ Finset.range N,
              (if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)
              = (∑ i ∈ Finset.range M₀,
                  if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) +
                ∑ j ∈ Finset.range (N - M₀),
                  if ¬ ∃ k, iterCollatz k (M₀ + j + 1) ≤ f (M₀ + j + 1) then
                    ((M₀ + j + 1 : ℕ) : ℚ)⁻¹
                  else 0 := by
                conv_lhs => rw [hsplit, Finset.sum_range_add]
          _ = (∑ i ∈ Finset.range M₀,
                  if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) + 0 := by
                congr 1
                refine Finset.sum_eq_zero fun j _ => ?_
                exact hterm (M₀ + j) (by omega)
          _ ≤ ∑ i ∈ Finset.range M₀, if True then ((i + 1 : ℕ) : ℚ)⁻¹ else 0 := by
                rw [add_zero]
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hnot : ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1)
                · simp only [hnot]; exact le_rfl
                · simp only [hnot]; positivity
    simpa [logWeight_true] using hsub
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp tendsto_harmonic_atTop ((harmonic M₀ : ℝ) / ε))
  refine ⟨N₀, fun N hN => ?_⟩
  have hlw_real : (logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N : ℝ) ≤ (harmonic M₀ : ℝ) := by
    exact_mod_cast hlw_bd N
  have hhm : (harmonic M₀ : ℝ) / ε ≤ (harmonic N : ℝ) := hN₀ N hN
  have hmul : (harmonic M₀ : ℝ) ≤ ε * (harmonic N : ℝ) := by
    calc
      (harmonic M₀ : ℝ) = ε * ((harmonic M₀ : ℝ) / ε) := by field_simp
      _ ≤ ε * (harmonic N : ℝ) := mul_le_mul_of_nonneg_left hhm (le_of_lt hε)
  exact le_trans hlw_real hmul

/-- Odd-Multiplier Phase Transition Trichotomy (`q = 1` vs `5n + 1` cycle vs `q ≥ 5` density-1 expansion). -/
theorem odd_multiplier_phase_transition_trichotomy :
    (∀ n, 1 ≤ n → ∃ k, iterShortcutMult 1 k n = 1) ∧
    (∀ k : ℕ, iterCollatzFive k 13 ≠ 1) ∧
    (∀ q N : ℕ, q % 2 = 1 → 5 ≤ q → 1 ≤ N →
      N * countBelow (fun n => decide (n = 0 ∨ iterShortcutMult q (16 * (16 * N)) n ≤ n))
        (2 ^ (16 * (16 * N))) ≤ 2 ^ (16 * (16 * N))) :=
  ⟨collatz_one_reaches_one, thirteen_never_reaches_one_5n1,
    fun q N hq_odd hq5 hN => (supercritical_multiplier_expands_density_one q N hq_odd hq5 hN).1⟩

/-! ### 3. Productive Engine #2: Periodic Eisenstein Loop Cancellation & Inverse Branch Counting -/

private theorem iterSyracuse_succ_right_s5 (o x : ℕ) :
    iterSyracuse (o + 1) x = syracuseStep (iterSyracuse o x) := by
  rw [iterSyracuse_add]
  rfl

/-- Multi-step Syracuse step difference polynomial in `ℤ[X]` before `(2 - X)` division. -/
def bkOrbitStepDiffPoly : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | o + 1, x =>
    bkOrbitStepDiffPoly o x +
      (bkOddRaw (binPoly (iterSyracuse o x)) -
        Polynomial.X ^ syracuseVal (iterSyracuse o x) *
          binPoly (iterSyracuse (o + 1) x))

/-- Exact Eisenstein factorization of the multi-step Syracuse step difference polynomial:
    `bkOrbitStepDiffPoly o x = (2 - X) * bkOrbitCarryPoly o x`. -/
theorem bkOrbitStepDiffPoly_eq_eisenstein (o x : ℕ) :
    bkOrbitStepDiffPoly o x = (2 - Polynomial.X) * bkOrbitCarryPoly o x := by
  induction o with
  | zero => simp [bkOrbitStepDiffPoly, bkOrbitCarryPoly]
  | succ o ih =>
    simp only [bkOrbitStepDiffPoly, bkOrbitCarryPoly, iterSyracuse_succ_right_s5]
    rw [ih, syracuseStep_binPoly_eisenstein]
    ring

/-- Evaluation of `bkOrbitStepDiffPoly o x` at `X = 1` yields the telescoping Kummer popcount sum. -/
theorem eval_one_bkOrbitStepDiffPoly (o x : ℕ) :
    (bkOrbitStepDiffPoly o x).eval 1 =
      (bkOrbitPolySum o x).eval 1 + (o : ℤ) + (popcount x : ℤ) -
        (popcount (iterSyracuse o x) : ℤ) := by
  induction o with
  | zero => simp [bkOrbitStepDiffPoly, bkOrbitPolySum, iterSyracuse]
  | succ o ih =>
    simp only [bkOrbitStepDiffPoly, bkOrbitPolySum, eval_add, eval_sub, eval_mul, eval_pow,
      eval_X, one_pow, one_mul, eval_one_binPoly, bkOddRaw, eval_one] at ih ⊢
    push_cast
    linarith

/-- Periodic Repetitive Loop Cancellation Law in Breuil–Kisin `ℤ[X]`:
    whenever `iterSyracuse o x = x`, boundary Hamming weights cancel identically, yielding
    `(bkOrbitCarryPoly o x).eval 1 = (bkOrbitPolySum o x).eval 1 + o`. -/
theorem periodic_syracuse_bk_eisenstein_cancellation (o x : ℕ) (hcyc : iterSyracuse o x = x) :
    (bkOrbitCarryPoly o x).eval 1 = (bkOrbitPolySum o x).eval 1 + (o : ℤ) := by
  have heis := congrArg (Polynomial.eval 1) (bkOrbitStepDiffPoly_eq_eisenstein o x)
  rw [eval_one_bkOrbitStepDiffPoly, hcyc] at heis
  simp only [eval_mul, eval_sub, eval_ofNat, eval_X] at heis
  linarith

/-- Finite grid of `Q * I` disjoint `2`-step Crandall convergent odd integers reaching `1`. -/
def crandallConvergentGrid (Q I : ℕ) : Finset ℕ :=
  (Finset.range Q ×ˢ Finset.Ico 1 (I + 1)).image
    (fun qi => invSyracuse (2 * qi.2) (crandallNode (3 * qi.1 + 1)))

/-- Quantitative Inverse Branch Counting vs. `3ℤ` Dead-End Pruning:
    `crandallConvergentGrid Q I` packs exactly `Q * I` distinct converging odd integers (`S² n = 1`),
    while every `crandallNode (3 * q)` (`1 ≤ q`) has zero preimages in `invSyracuseStepChecked`. -/
theorem crandallConvergentGrid_card_and_reaches_one (Q I : ℕ) :
    (crandallConvergentGrid Q I).card = Q * I ∧
    (∀ n ∈ crandallConvergentGrid Q I,
      1 ≤ n ∧ n % 2 = 1 ∧ iterSyracuse 2 n = 1 ∧ CollatzReachesOne n) ∧
    (∀ q e : ℕ, 1 ≤ q → invSyracuseStepChecked e (crandallNode (3 * q)) = none) := by
  have hinj :
      Set.InjOn (fun qi : ℕ × ℕ => invSyracuse (2 * qi.2) (crandallNode (3 * qi.1 + 1)))
        ↑(Finset.range Q ×ˢ Finset.Ico 1 (I + 1)) := by
    intro ⟨q1, i1⟩ h1 ⟨q2, i2⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_Ico] at h1 h2
    have hqi := crandall_two_step_injective q1 i1 q2 i2 h1.2.1 h2.2.1 heq
    ext <;> simp [hqi]
  refine ⟨?_, ?_, crandall_three_mul_dead_end⟩
  · unfold crandallConvergentGrid
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Nat.card_Ico]
    simp
  · intro n hn
    simp only [crandallConvergentGrid, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_Ico] at hn
    rcases hn with ⟨⟨q, i⟩, ⟨_, hi1, _⟩, rfl⟩
    exact crandall_two_step_family_reaches_one q i hi1

/-! ### 4. Productive Engine #1: Switched Network Controllability & 5-Way Equivalence -/

/-- Unconstrained switched shortcut affine control over `ℚ`:
    `true` applies `(3x + 1)/2`, `false` applies `x/2`. -/
def unconstrainedShortcutCtrl (u : Bool) (x : ℚ) : ℚ :=
  if u then (3 * x + 1) / 2 else x / 2

/-- Iterate unconstrained parity control schedule `u : ℕ → Bool`. -/
def iterUnconstrainedCtrl : ℕ → (ℕ → Bool) → ℚ → ℚ
  | 0, _, x => x
  | k + 1, u, x =>
    iterUnconstrainedCtrl k (fun j => u (j + 1)) (unconstrainedShortcutCtrl (u 0) x)

/-- On legal parity inputs, `unconstrainedShortcutCtrl` coincides identically with `shortcutStep`. -/
theorem unconstrainedShortcutCtrl_agrees_on_legal_parity (n : ℕ) :
    unconstrainedShortcutCtrl (decide (n % 2 = 1)) (n : ℚ) = (shortcutStep n : ℚ) := by
  unfold unconstrainedShortcutCtrl shortcutStep
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · simp only [hpar, ↓reduceIte]
    have hneq : (0 : ℕ) ≠ 1 := by decide
    simp only [hneq, decide_false, Bool.false_eq_true]
    have hdiv : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hdiv]
    push_cast
    ring
  · have hne0 : n % 2 ≠ 0 := by omega
    simp only [hpar, decide_true, ↓reduceIte]
    have hdiv : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    have hcast : (3 * (n : ℚ) + 1) = 2 * (((3 * n + 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast hdiv
    rw [hcast]
    simp

private theorem unconstrained_all_odd_mono (k : ℕ) {x y : ℚ} (hxy : x ≤ y) :
    iterUnconstrainedCtrl k (fun _ => true) x ≤ iterUnconstrainedCtrl k (fun _ => true) y := by
  induction k generalizing x y with
  | zero => exact hxy
  | succ k ih =>
    simp only [iterUnconstrainedCtrl, unconstrainedShortcutCtrl, ↓reduceIte]
    apply ih
    linarith

private theorem unconstrained_all_odd_pow_lower (k : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    (3 / 2 : ℚ) ^ k * x ≤ iterUnconstrainedCtrl k (fun _ => true) x := by
  induction k generalizing x with
  | zero => simp [iterUnconstrainedCtrl]
  | succ k ih =>
    simp only [iterUnconstrainedCtrl, unconstrainedShortcutCtrl, ↓reduceIte]
    have hstep : (3 / 2 : ℚ) * x ≤ (3 * x + 1) / 2 := by linarith
    have hpos_step : 0 ≤ (3 / 2 : ℚ) * x := by nlinarith
    have h1 : (3 / 2 : ℚ) ^ k * ((3 / 2 : ℚ) * x) ≤
        iterUnconstrainedCtrl k (fun _ => true) ((3 / 2 : ℚ) * x) := ih _ hpos_step
    have h2 : iterUnconstrainedCtrl k (fun _ => true) ((3 / 2 : ℚ) * x) ≤
        iterUnconstrainedCtrl k (fun _ => true) ((3 * x + 1) / 2) :=
      unconstrained_all_odd_mono k hstep
    have hpow : (3 / 2 : ℚ) ^ (k + 1) * x = (3 / 2 : ℚ) ^ k * ((3 / 2 : ℚ) * x) := by
      rw [pow_succ]
      ring
    linarith

private theorem linear_le_three_halves_pow (k : ℕ) :
    (1 + (k : ℚ) / 2) ≤ (3 / 2 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have hk : 0 ≤ (k : ℚ) := Nat.cast_nonneg k
    nlinarith

/-- Unconstrained Adversarial Switching Divergence: if an adversary could choose `u = true`
    unconstrained by arithmetic carries, orbits grow without bound (`(1 + k/2) * x`). -/
theorem unconstrained_all_odd_switch_diverges {x : ℚ} (hx : 1 ≤ x) :
    (∀ k : ℕ, (1 + (k : ℚ) / 2) * x ≤ iterUnconstrainedCtrl k (fun _ => true) x) ∧
    (∀ B : ℚ, ∃ k : ℕ, B < iterUnconstrainedCtrl k (fun _ => true) x) := by
  have hlin : ∀ k : ℕ, (1 + (k : ℚ) / 2) * x ≤ iterUnconstrainedCtrl k (fun _ => true) x := by
    intro k
    have h1 := linear_le_three_halves_pow k
    have h2 := unconstrained_all_odd_pow_lower k x (by linarith)
    nlinarith
  refine ⟨hlin, fun B => ?_⟩
  let k := Nat.ceil (2 * (max B 0 + 1))
  refine ⟨k, ?_⟩
  have hceil : 2 * (max B 0 + 1) ≤ (k : ℚ) := Nat.le_ceil _
  have hk_bound := hlin k
  have hmax : B ≤ max B 0 := le_max_left _ _
  have h1 : B + 1 < 1 + (k : ℚ) / 2 := by linarith
  have hprod : 1 + (k : ℚ) / 2 ≤ (1 + (k : ℚ) / 2) * x := by
    have hnn : 0 ≤ 1 + (k : ℚ) / 2 := by positivity
    nlinarith
  linarith

/-- Arithmetic `2`-Adic Switching Wall: Steiner's rising-chain identity prohibits any `n`
    from executing `n + 1` consecutive odd shortcut steps (`¬ AllOddSteps (n + 1) n`). -/
theorem no_infinite_odd_shortcut_rail (n : ℕ) : ¬ AllOddSteps (n + 1) n := by
  intro h
  have hst := steiner_rising_chain (n + 1) n h
  have hdvd_mul : 2 ^ (n + 1) ∣ 3 ^ (n + 1) * (n + 1) :=
    ⟨iterShortcut (n + 1) n + 1, hst.symm⟩
  have hcop : Nat.Coprime (2 ^ (n + 1)) (3 ^ (n + 1)) :=
    (by decide : Nat.Coprime 2 3).pow (n + 1) (n + 1)
  have hdvd : 2 ^ (n + 1) ∣ n + 1 := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hle : 2 ^ (n + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hlt := succ_lt_two_pow_succ_s5 n
  omega

/-- Global controllability target: every positive odd integer reaches `1` via inverse Syracuse. -/
def InverseSyracuseControllable : Prop :=
  ∀ n, 1 ≤ n → n % 2 = 1 → ∃ es, invSyracusePath es = some n

private theorem iterCollatz_one_le_four_s5 (m : ℕ) : iterCollatz m 1 ≤ 4 := by
  have h3 : ∀ k, iterCollatz k 1 = 1 ∨ iterCollatz k 1 = 4 ∨ iterCollatz k 1 = 2 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      have hsucc : iterCollatz (k + 1) 1 = collatzStep (iterCollatz k 1) := by
        rw [iterCollatz_add]
        rfl
      rw [hsucc]
      rcases ih with h | h | h <;> rw [h]
      · right; left; decide
      · right; right; decide
      · left; decide
  rcases h3 m with h | h | h <;> omega

private theorem collatz_reaches_one_implies_bounded_s5 {n : ℕ} (h : CollatzReachesOne n) :
    ∃ B : ℕ, ∀ j : ℕ, iterCollatz j n ≤ B := by
  obtain ⟨k, hk⟩ := h
  refine ⟨max (prefixMax n k) 4, fun j => ?_⟩
  rcases Nat.le_total j k with hjk | hjk
  · exact le_trans (iterCollatz_le_prefixMax n k j hjk) (le_max_left _ _)
  · obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
    rw [iterCollatz_add, hk]
    exact le_trans (iterCollatz_one_le_four_s5 m) (le_max_right _ _)

/-- Five-Way Switched Controllability & Breuil–Kisin Equivalence:
    links `CollatzConjecture` iff with inverse-tree controllability, `CarryLyapunovAt 134217728`,
    `BreuilKisinDegreeDropAbove 134217728`, and the two-pillar dichotomy (`NoDivergentOrbits ∧ NoNontrivialCycles`),
    plus sufficiency of `BreuilKisinPlusOneAvalancheAbove 134217728`. -/
theorem switched_controllability_five_way_equivalence :
    (CollatzConjecture ↔ InverseSyracuseControllable) ∧
    (CollatzConjecture ↔ CarryLyapunovAt 134217728) ∧
    (CollatzConjecture ↔ BreuilKisinDegreeDropAbove 134217728) ∧
    (CollatzConjecture ↔ NoDivergentOrbits ∧ NoNontrivialCycles) ∧
    (BreuilKisinPlusOneAvalancheAbove 134217728 → CollatzConjecture) := by
  have h1 : CollatzConjecture ↔ InverseSyracuseControllable :=
    collatz_iff_inverse_syracuse_surjective
  have h2 : CollatzConjecture ↔ CarryLyapunovAt 134217728 := by
    constructor
    · intro hC
      classical
      let K : ℕ → ℕ := fun n =>
        if hn : 1 ≤ n then Classical.choose (hC n hn) else 1
      refine ⟨id, K, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := by omega
      have hK_eq : K n = Classical.choose (hC n hn1) := by simp [K, hn1]
      have hK_spec : iterCollatz (K n) n = 1 := by
        rw [hK_eq]
        exact Classical.choose_spec (hC n hn1)
      have hK_pos : 1 ≤ K n := by
        rcases Nat.eq_zero_or_pos (K n) with hz | hpos
        · rw [hz] at hK_spec
          change n = 1 at hK_spec
          omega
        · exact hpos
      exact ⟨hK_pos, by change iterCollatz (K n) n < n; omega⟩
    · exact lyapunov_134m_implies_collatz
  have h3 : CollatzConjecture ↔ BreuilKisinDegreeDropAbove 134217728 := by
    rw [breuilKisinDegreeDrop_iff_syracuseBitLenDrop]
    constructor
    · intro hC n hn hodd
      obtain ⟨es, hes⟩ := (odd_reaches_one_iff_in_inverse_tree n (by omega) hodd).mp (hC n (by omega))
      obtain ⟨_, _, hsyr, _⟩ := invSyracusePath_sound es n hes
      have hlen_pos : 1 ≤ es.length := by
        rcases Nat.eq_zero_or_pos es.length with hz | hpos
        · rw [hz] at hsyr
          change n = 1 at hsyr
          omega
        · exact hpos
      have hbl1 : bitLen 1 = 1 := by
        rw [bitLen]; simp [show (1 : ℕ) ≠ 0 by decide, show bitLen 0 = 0 by rw [bitLen]; simp]
      have hbl_n : 2 ≤ bitLen n := by
        have hlt2 := lt_two_pow_bitLen n
        rcases Nat.lt_or_ge (bitLen n) 2 with hlt | hge
        · have hle : bitLen n ≤ 1 := by omega
          have hp : 2 ^ bitLen n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle
          have h21 : 2 ^ 1 = 2 := rfl
          omega
        · exact hge
      refine ⟨es.length, hlen_pos, ?_⟩
      rw [hsyr, hbl1]
      omega
    · exact syracuse_bitLen_drop_134m_implies_collatz
  have h4 : CollatzConjecture ↔ NoDivergentOrbits ∧ NoNontrivialCycles := by
    constructor
    · intro hC
      refine ⟨fun n hn => collatz_reaches_one_implies_bounded_s5 (hC n hn),
        fun n p hn hp hcyc => periodic_reaches_one_in_trivial_cycle n p hp hcyc (hC n hn)⟩
    · rintro ⟨hdiv, hcyc⟩
      exact collatz_from_two_pillars hdiv hcyc
  exact ⟨h1, h2, h3, h4, bk_plus_one_avalanche_134m_implies_collatz⟩

end

end CollatzSynthesis
