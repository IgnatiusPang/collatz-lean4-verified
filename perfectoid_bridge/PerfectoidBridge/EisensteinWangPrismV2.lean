import PerfectoidBridge.WangEisensteinDeformation
import CollatzLean.TropicalV2Control
import CollatzAnalytic.LaxHankelCycleOperator

/-!
# Phase 60 Milestone 4: Non-Redundant `EisensteinWangPrismV2` Cross-Fiber Functor

Replaces Prototype v1's flat bundle `EisensteinWangState` with the non-redundant cross-fiber
entangled object `EisensteinWangPrismV2`:

1. **Non-Redundant Data & Algebraic Projections (`EisensteinWangPrismV2`, `toEisensteinWangPrismV2`):**
   Stores only `(raw, wangCarry, signedNafPoly, nafCarry, bitHeight, runs, motif101, motif1001)`
   without storing `binPoly`, `bkCarryPoly`, `popcount`, or `adj11Count` separately. Instead:
   - `p.derivedBinPoly = p.signedNafPoly + (2 - X) * p.nafCarry` (Euler/NAF inverse lift),
   - `p.derivedBkCarryPoly = p.wangCarry - p.derivedBinPoly` (Bridge 1),
   - `p.derivedHamming = Int.toNat (p.signedNafPoly.eval 1 + p.nafCarry.eval 1)` (Bridge 2A),
   - `p.derivedMotif11 = p.derivedHamming - p.runs` (Bridge 2B).
2. **Simultaneous Entanglement (`toEisensteinWangPrismV2_cross_fiber_entanglement`):**
   Proves that all four derived coordinates algebraically equal `binPoly n`, `bkCarryPoly n`,
   `popcount n`, and `adj11Count n` while coupling `3 * n + 1` to `(2 - X) * wangCarry`.
3. **Global Equivalence & Master v2 Synthesis (`collatz_iff_tropicalV2Pot_lyapunov`,
   `collatz_iff_eisensteinWangPrismV2_lyapunov`, `eisenstein_wang_prism_v2_synthesis`):**
   Unifies `CollatzConjecture ↔ ...` with `popcount ≤ 9` (`k ≤ 8`, defeating `268,436,223`),
   Wang–Eisenstein deformation + exponential breaking of `B-22`, Euler–NAF defect conservation, and
   all-rank `S × S` Lax + `r × r` Hankel operator factorization and vertex lower bounds.
-/

namespace PerfectoidBridge

open Polynomial CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.CubicShiftHornerResultant
open CollatzAnalytic.LaxHankelCycleOperator

noncomputable section

/-- Non-redundant cross-fiber entangled Prism v2 state: omits `binPoly`, `bkCarryPoly`, `popcount`,
    and `adj11Count` so all four are recovered algebraically via Bridges 1–3. -/
structure EisensteinWangPrismV2 where
  raw : ℕ
  wangCarry : Polynomial ℤ
  signedNafPoly : Polynomial ℤ
  nafCarry : Polynomial ℤ
  bitHeight : ℕ
  runs : ℕ
  motif101 : ℕ
  motif1001 : ℕ

/-- Derived Breuil–Kisin `{0, 1}` lift reconstructed from signed NAF + `(2 - X)` carry fiber. -/
def EisensteinWangPrismV2.derivedBinPoly (p : EisensteinWangPrismV2) : Polynomial ℤ :=
  p.signedNafPoly + (2 - Polynomial.X) * p.nafCarry

/-- Derived Breuil–Kisin odd carry polynomial reconstructed from Wang carry minus derived `binPoly`. -/
def EisensteinWangPrismV2.derivedBkCarryPoly (p : EisensteinWangPrismV2) : Polynomial ℤ :=
  p.wangCarry - p.derivedBinPoly

/-- Derived Hamming weight reconstructed at `X = 1` from signed NAF + NAF carry evaluation. -/
def EisensteinWangPrismV2.derivedHamming (p : EisensteinWangPrismV2) : ℕ :=
  Int.toNat (p.signedNafPoly.eval 1 + p.nafCarry.eval 1)

/-- Derived adjacent `11_2` Euler defect reconstructed as `derivedHamming - runs`. -/
def EisensteinWangPrismV2.derivedMotif11 (p : EisensteinWangPrismV2) : ℕ :=
  p.derivedHamming - p.runs

/-- Canonical functorial lift `ℕ → EisensteinWangPrismV2`. -/
def toEisensteinWangPrismV2 (n : ℕ) : EisensteinWangPrismV2 where
  raw := n
  wangCarry := wangCarryPoly n
  signedNafPoly := nafPoly n
  nafCarry := nafCarryPoly n
  bitHeight := bitLen n
  runs := onesRuns n
  motif101 := adj101Count n
  motif1001 := adj1001Count n

/-- **Cross-Fiber Entanglement Theorem:** all four omitted coordinates (`binPoly n`, `bkCarryPoly n`,
    `popcount n`, `adj11Count n`) are recovered algebraically from `toEisensteinWangPrismV2 n` via
    Bridges 1 and 2, and satisfy the Wang–Eisenstein `(2 - X)` step coupling. -/
theorem toEisensteinWangPrismV2_cross_fiber_entanglement (n : ℕ) :
    (toEisensteinWangPrismV2 n).derivedBinPoly = binPoly n ∧
    (toEisensteinWangPrismV2 n).derivedBkCarryPoly = bkCarryPoly n ∧
    (toEisensteinWangPrismV2 n).derivedHamming = popcount n ∧
    (toEisensteinWangPrismV2 n).derivedMotif11 = adj11Count n ∧
    3 * (toEisensteinWangPrismV2 n).derivedBinPoly + 1 -
        (toEisensteinWangPrismV2 (3 * n + 1)).derivedBinPoly =
      (2 - Polynomial.X) * (toEisensteinWangPrismV2 n).wangCarry := by
  have hbin : (toEisensteinWangPrismV2 n).derivedBinPoly = binPoly n := by
    unfold EisensteinWangPrismV2.derivedBinPoly toEisensteinWangPrismV2
    dsimp only
    linear_combination -binPoly_sub_nafPoly_eq_eisenstein n
  have hbk : (toEisensteinWangPrismV2 n).derivedBkCarryPoly = bkCarryPoly n := by
    unfold EisensteinWangPrismV2.derivedBkCarryPoly
    rw [hbin]
    change wangCarryPoly n - binPoly n = bkCarryPoly n
    rw [wangCarryPoly_eq_bkCarryPoly_add_binPoly n]
    ring
  have hham : (toEisensteinWangPrismV2 n).derivedHamming = popcount n := by
    unfold EisensteinWangPrismV2.derivedHamming toEisensteinWangPrismV2
    dsimp only
    have he := popcount_sub_eval_one_nafPoly_eq_nafCarry n
    have hz : (nafPoly n).eval 1 + (nafCarryPoly n).eval 1 = (popcount n : ℤ) := by linarith
    rw [hz]
    exact Int.toNat_natCast (popcount n)
  have hm11 : (toEisensteinWangPrismV2 n).derivedMotif11 = adj11Count n := by
    unfold EisensteinWangPrismV2.derivedMotif11
    rw [hham]
    change popcount n - onesRuns n = adj11Count n
    exact (adj11Count_eq_popcount_sub_onesRuns n).symm
  have hbin3 : (toEisensteinWangPrismV2 (3 * n + 1)).derivedBinPoly = binPoly (3 * n + 1) := by
    unfold EisensteinWangPrismV2.derivedBinPoly toEisensteinWangPrismV2
    dsimp only
    linear_combination -binPoly_sub_nafPoly_eq_eisenstein (3 * n + 1)
  refine ⟨hbin, hbk, hham, hm11, ?_⟩
  rw [hbin, hbin3]
  exact three_mul_binPoly_sub_eq_wang_eisenstein n

/-- First v2 tropical branch evaluated purely on derived prism motif coordinates. -/
def ewV2Branch1 (p : EisensteinWangPrismV2) : ℕ :=
  8 * Nat.min p.derivedHamming 24 + Nat.min p.motif101 24 +
    Nat.min p.derivedMotif11 24 + Nat.min p.motif1001 24

/-- Second v2 tropical branch evaluated purely on derived prism motif coordinates. -/
def ewV2Branch2 (p : EisensteinWangPrismV2) : ℕ :=
  7 * Nat.min p.derivedHamming 24 + 2 * Nat.min p.motif101 24 +
    2 * Nat.min p.derivedMotif11 24 + 2 * Nat.min p.motif1001 24

/-- Third v2 tropical branch evaluated purely on derived prism motif coordinates. -/
def ewV2Branch3 (p : EisensteinWangPrismV2) : ℕ :=
  6 * Nat.min p.derivedHamming 24 + 3 * Nat.min p.motif101 24 +
    3 * Nat.min p.derivedMotif11 24 + 2 * Nat.min p.motif1001 24

/-- General piecewise-maximum tropical potential over a list of `EisensteinWangPrismV2 → ℕ` branches. -/
def EisensteinWangPrismV2Pot (fs : List (EisensteinWangPrismV2 → ℕ)) (C : ℕ) (n : ℕ) : ℕ :=
  16 * (toEisensteinWangPrismV2 n).bitHeight + C -
    fs.foldl (fun acc f => Nat.max acc (f (toEisensteinWangPrismV2 n))) 0

theorem tropicalV2Pot_eq_prismV2Pot (n : ℕ) :
    tropicalV2Pot n =
      EisensteinWangPrismV2Pot [ewV2Branch1, ewV2Branch2, ewV2Branch3] 512 n := by
  have hfold :
      [ewV2Branch1, ewV2Branch2, ewV2Branch3].foldl
          (fun acc f => Nat.max acc (f (toEisensteinWangPrismV2 n))) 0 =
        tropicalV2BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n) := by
    have hent := toEisensteinWangPrismV2_cross_fiber_entanglement n
    have hh : (toEisensteinWangPrismV2 n).derivedHamming = popcount n := hent.2.2.1
    have hm : (toEisensteinWangPrismV2 n).derivedMotif11 = adj11Count n := hent.2.2.2.1
    simp only [List.foldl_cons, List.foldl_nil]
    have hz0 : Nat.max 0 (ewV2Branch1 (toEisensteinWangPrismV2 n)) =
        ewV2Branch1 (toEisensteinWangPrismV2 n) := by
      simp only [Nat.max_def]
      split <;> omega
    rw [hz0]
    unfold ewV2Branch1 ewV2Branch2 ewV2Branch3 tropicalV2BonusFrom toEisensteinWangPrismV2
    dsimp only
    change Nat.max
        (Nat.max
          (8 * Nat.min (toEisensteinWangPrismV2 n).derivedHamming 24 + Nat.min (adj101Count n) 24 +
            Nat.min (toEisensteinWangPrismV2 n).derivedMotif11 24 + Nat.min (adj1001Count n) 24)
          (7 * Nat.min (toEisensteinWangPrismV2 n).derivedHamming 24 + 2 * Nat.min (adj101Count n) 24 +
            2 * Nat.min (toEisensteinWangPrismV2 n).derivedMotif11 24 + 2 * Nat.min (adj1001Count n) 24))
        (6 * Nat.min (toEisensteinWangPrismV2 n).derivedHamming 24 + 3 * Nat.min (adj101Count n) 24 +
          3 * Nat.min (toEisensteinWangPrismV2 n).derivedMotif11 24 + 2 * Nat.min (adj1001Count n) 24) = _
    rw [hh, hm]
  unfold EisensteinWangPrismV2Pot tropicalV2Pot
  rw [hfold]
  rfl

private theorem iterCollatz_val2_eq_oddPart_p60 (z : ℕ) (hz : 1 ≤ z) :
    iterCollatz (val2 z) z = oddPart z := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ih hm
  have hval : val2 m = if h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0 := by rw [val2]
  have hodd : oddPart m = if h : 0 < m ∧ m % 2 = 0 then oddPart (m / 2) else m := by rw [oddPart]
  rw [hval, hodd]
  split
  · have hstep : collatzStep m = m / 2 := by unfold collatzStep; split <;> omega
    have ih' := ih (m / 2) (by omega) (by omega)
    calc
      iterCollatz (val2 (m / 2) + 1) m = iterCollatz (val2 (m / 2)) (collatzStep m) := by
          rw [Nat.add_comm, iterCollatz_add]; rfl
      _ = iterCollatz (val2 (m / 2)) (m / 2) := by rw [hstep]
      _ = oddPart (m / 2) := ih'
  · rfl

private theorem halving_prefix_even_p60 :
    ∀ j z : ℕ, 1 ≤ z → j < val2 z → iterCollatz j z % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro z _ hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · exact hc.2
    · omega
  | succ j ih =>
    intro z _ hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · have hstep : collatzStep z = z / 2 := by unfold collatzStep; split <;> omega
      rw [Nat.add_comm j 1, iterCollatz_add]
      change iterCollatz j (collatzStep z) % 2 = 0
      rw [hstep]
      have hz2 : 1 ≤ z / 2 := by
        rcases Nat.eq_zero_or_pos (z / 2) with h0 | hpos <;> omega
      exact ih (z / 2) hz2 (by omega)
    · omega

private theorem odd_reaches_one_syracuse_of_collatz_60 (hC : CollatzConjecture) :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ iterSyracuse k n = 1 := by
  intro n hn1 hodd
  obtain ⟨t, ht⟩ := hC n (by omega)
  refine Nat.strongRecOn
    (motive := fun t => ∀ m : ℕ, 1 < m → m % 2 = 1 → iterCollatz t m = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ iterSyracuse k m = 1) t ?_ n hn1 hodd ht
  intro t ih m hm1 hm_odd htm
  have h1step : collatzStep m = 3 * m + 1 := by unfold collatzStep; split <;> omega
  let v := val2 (3 * m + 1)
  have hv_pos : 1 ≤ v := by
    dsimp [v]
    have hv_eq : val2 (3 * m + 1) =
        if h : 0 < 3 * m + 1 ∧ (3 * m + 1) % 2 = 0 then val2 ((3 * m + 1) / 2) + 1 else 0 := by
      rw [val2]
    rw [hv_eq]
    split_ifs <;> omega
  have hembed : iterCollatz (1 + v) m = syracuseStep m := by
    rw [iterCollatz_add]
    change iterCollatz v (collatzStep m) = syracuseStep m
    rw [h1step]
    exact iterCollatz_val2_eq_oddPart_p60 (3 * m + 1) (by omega)
  have ht_ge : 1 + v ≤ t := by
    by_contra hlt
    have ht_lt : t < 1 + v := Nat.lt_of_not_ge hlt
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [iterCollatz] at htm; omega
    · obtain ⟨j, hj⟩ : ∃ j, t = 1 + j := ⟨t - 1, by omega⟩
      have hev : iterCollatz t m % 2 = 0 := by
        rw [hj, iterCollatz_add]
        change iterCollatz j (collatzStep m) % 2 = 0
        rw [h1step]
        exact halving_prefix_even_p60 j (3 * m + 1) (by omega) (by omega)
      rw [htm] at hev
      omega
  have hrem : iterCollatz (t - (1 + v)) (syracuseStep m) = 1 := by
    rw [← hembed, ← iterCollatz_add, show 1 + v + (t - (1 + v)) = t by omega]
    exact htm
  let m' := syracuseStep m
  have hm'_odd : m' % 2 = 1 := oddPart_odd (3 * m + 1) (by omega)
  have hm'_pos : 1 ≤ m' := oddPart_pos (3 * m + 1) (by omega)
  rcases eq_or_lt_of_le hm'_pos with hm'_one | hm'_gt1
  · refine ⟨1, le_rfl, ?_⟩
    change syracuseStep m = 1
    exact hm'_one.symm
  · obtain ⟨k', hk'1, hk'eq⟩ := ih (t - (1 + v)) (by omega) m' hm'_gt1 hm'_odd hrem
    refine ⟨k' + 1, by omega, ?_⟩
    rw [show k' + 1 = 1 + k' by omega, iterSyracuse_add]
    exact hk'eq

private theorem bitLen_ge_28_of_gt_134m_60 {n : ℕ} (hn : 134217728 < n) : 28 ≤ bitLen n := by
  have hlt := lt_two_pow_bitLen n
  rcases Nat.lt_or_ge (bitLen n) 28 with _ | h28
  · exfalso
    have hpow : 2 ^ bitLen n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
    have h27v : 2 ^ 27 = 134217728 := by decide
    omega
  · exact h28

/-- **Global Tropical v2 Equivalence (`tropicalV2Pot`):**
    `CollatzConjecture` holds iff `tropicalV2Pot` is a `SyracuseControlLyapunovAbove 134217728` potential. -/
theorem collatz_iff_tropicalV2Pot_lyapunov :
    CollatzConjecture ↔ SyracuseControlLyapunovAbove 134217728 tropicalV2Pot := by
  constructor
  · intro hC n hn hodd
    obtain ⟨k, hk1, hk_one⟩ := odd_reaches_one_syracuse_of_collatz_60 hC n (by omega) hodd
    refine ⟨k, hk1, ?_⟩
    rw [hk_one]
    have hv1 : tropicalV2Pot 1 = 520 := by
      rw [← tropicalV2PotFast64_eq]
      decide
    have hbl := bitLen_ge_28_of_gt_134m_60 hn
    have h1 : Nat.min (popcount n) 24 ≤ 24 := by simp only [Nat.min_def]; split <;> omega
    have h2 : Nat.min (adj101Count n) 24 ≤ 24 := by simp only [Nat.min_def]; split <;> omega
    have h3 : Nat.min (adj11Count n) 24 ≤ 24 := by simp only [Nat.min_def]; split <;> omega
    have h4 : Nat.min (adj1001Count n) 24 ≤ 24 := by simp only [Nat.min_def]; split <;> omega
    have hbonus_ub :
        tropicalV2BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n) ≤ 336 := by
      unfold tropicalV2BonusFrom
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩
    have hpot_ge : 624 ≤ tropicalV2Pot n := by
      change 624 ≤ 16 * bitLen n + 512 -
        tropicalV2BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n)
      omega
    omega
  · intro hL
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr ⟨tropicalV2Pot, hL⟩

/-- **Prism v2 Equivalence (`EisensteinWangPrismV2Pot`):**
    `CollatzConjecture` holds iff some piecewise-maximum `EisensteinWangPrismV2Pot fs C`
    over non-redundant derived coordinates satisfies `SyracuseControlLyapunovAbove 134217728`. -/
theorem collatz_iff_eisensteinWangPrismV2_lyapunov :
    CollatzConjecture ↔
      ∃ (fs : List (EisensteinWangPrismV2 → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (EisensteinWangPrismV2Pot fs C) := by
  constructor
  · intro hC
    refine ⟨[ewV2Branch1, ewV2Branch2, ewV2Branch3], 512, ?_⟩
    have hpot :
        EisensteinWangPrismV2Pot [ewV2Branch1, ewV2Branch2, ewV2Branch3] 512 = tropicalV2Pot :=
      funext fun m => (tropicalV2Pot_eq_prismV2Pot m).symm
    rw [hpot]
    exact collatz_iff_tropicalV2Pot_lyapunov.mp hC
  · rintro ⟨fs, C, hL⟩
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr
      ⟨EisensteinWangPrismV2Pot fs C, hL⟩

/-- **Phase 60 Master Synthesis (`eisenstein_wang_prism_v2_synthesis`):**
    unifies all four cross-fiber Phase 60 milestones into one verified theorem:
    1. Global `CollatzConjecture ↔ ∃ fs C, SyracuseControlLyapunovAbove 134217728 (EisensteinWangPrismV2Pot fs C)`.
    2. **Bridge 1:** Wang–Eisenstein `(2 - X)` isomorphism `wangCarryPoly n = bkCarryPoly n + binPoly n`
       and exponential `(X = 2)` discrepancy `< 0` on `B-22`'s active Wang torus.
    3. **Bridge 2:** Euler defect `popcount n = onesRuns n + adj11Count n`, unconditional
       `popcount ≤ 9` contraction within `1 ≤ k ≤ 8` above `2^27`, and `268,436,223` (`popcount = 10`)
       hard-wall separation against v1's `tropicalTwoBodyPot` (`1 ≤ k ≤ 9`).
    4. **Bridge 3:** Universal `S × S` Lax determinant `(-1)^(S - 1) * (2^S - 3^A)`, arbitrary-rank
       `r × r` Hankel `D^r` divisibility, mod-`D` `slopeMat` factorization, and rank vertex lower
       bound `∃ u, r ≤ x (idx u)`. -/
theorem eisenstein_wang_prism_v2_synthesis :
    (CollatzConjecture ↔
      ∃ (fs : List (EisensteinWangPrismV2 → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (EisensteinWangPrismV2Pot fs C)) ∧
    (∀ n : ℕ, wangCarryPoly n = bkCarryPoly n + binPoly n) ∧
    (∀ k : ℕ,
      ((2 : ℤ) ^ (wangTorusLeft k).length - (3 : ℤ) ^ (wangTorusTop k).length) *
        (bitsVal (wangTorusLeft k) : ℤ) < 0) ∧
    (∀ n : ℕ, popcount n = onesRuns n + adj11Count n) ∧
    (∀ x : ℕ, 134217728 < x → x % 2 = 1 → popcount x ≤ 9 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ tropicalV2Pot (iterSyracuse k x) < tropicalV2Pot x) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 9 →
      tropicalTwoBodyPot 268436223 ≤ tropicalTwoBodyPot (iterSyracuse k 268436223)) ∧
    tropicalV2Pot (iterSyracuse 5 268436223) < tropicalV2Pot 268436223 ∧
    (∀ (S : ℕ), 2 ≤ S → ∀ (w : ℕ → Bool),
      (laxMatrix S w).det = (-1 : ℤ) ^ (S - 1) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (w : ℕ → Bool), (∀ k, w (k + S) = w k) →
      ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) →
      3 ^ onesTotal S w < 2 ^ S →
      ∀ {r : ℕ}, 1 ≤ r → ∀ (idx : Fin r → ℕ),
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ r ∣ (hankelShift S w r idx).det ∧
        ((hankelShift S w r idx).det ≠ 0 → ∃ u : Fin r, r ≤ x (idx u))) := by
  refine ⟨collatz_iff_eisensteinWangPrismV2_lyapunov,
    wangCarryPoly_eq_bkCarryPoly_add_binPoly,
    fun k => (wang_exponential_torus_obstruction.2 k).2,
    popcount_eq_onesRuns_add_adj11Count,
    odd_gt_134m_popcount_le_nine_tropicalV2_drop,
    tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.2.2.1,
    tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.2.2.2,
    fun _ hS w => laxMatrix_det hS w,
    ?_⟩
  intro S hS w h_per x hx_pos hx_per h_step hratio r hr idx
  refine ⟨integer_cycle_hankelShift_pow_dvd hS w h_per x hx_per h_step r idx, ?_⟩
  intro hdet
  exact (integer_cycle_hankelShift_rank_vertex_lower_bound hS w h_per x hx_pos hx_per h_step
    hratio hr idx hdet).2

/-- Explicit Non-Vacuity Witness unifying all non-redundant `EisensteinWangPrismV2` projections on
    the `popcount = 10` hard-wall seed `268,436,223`. -/
example :
    134217728 < 268436223 ∧
    (toEisensteinWangPrismV2 268436223).derivedHamming = 10 ∧
    (toEisensteinWangPrismV2 268436223).derivedBinPoly = binPoly 268436223 ∧
    (toEisensteinWangPrismV2 268436223).derivedBkCarryPoly = bkCarryPoly 268436223 ∧
    tropicalV2Pot (iterSyracuse 5 268436223) < tropicalV2Pot 268436223 := by
  have hent := toEisensteinWangPrismV2_cross_fiber_entanglement 268436223
  refine ⟨by decide, ?_, hent.1, hent.2.1, tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.2.2.2⟩
  rw [hent.2.2.1]
  exact tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.2.1

end

end PerfectoidBridge
