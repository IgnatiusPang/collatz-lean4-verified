import PerfectoidBridge.NAFEisensteinTransducer
import PerfectoidBridge.AdelicProductRigidity
import CollatzLean.TropicalTwoBodyControl
import CollatzLean.WangTileCylinderDischarging
import CollatzAnalytic.CubicShiftHornerResultant

/-!
# Phase 59 Milestone 3: Unified Eisenstein–Wang–Tropical Object Prototype v1

Packages the three proven Phase 59 engines into a single geometric/arithmetic fibered state
`EisensteinWangState` equipped with an explicit `↔` equivalence to `CollatzConjecture` and
end-to-end "Pay Rent on `ℕ`" theorems:

1. **Fibered Object `EisensteinWangState` & `toEisensteinWangState (n : ℕ)`:**
   Unifies the Breuil–Kisin `{0, 1}` lift `binPoly n`, the signed `{-1, 0, +1}` NAF lift `nafPoly n`
   congruent modulo `(2 - X)` (`binPoly_sub_nafPoly_eq_eisenstein`), the 6-tile Wang column transition
   `colPass 2`, and the tropical 2-body motif coordinates `(bitLen, popcount, adj101Count, adj11Count)`.
2. **Real-Valued Barrier `B-22` (`no_doubly_periodic_wang_real_edge_discharging_barrier`):**
   Every `φH φV : ℕ → ℝ` coboundary sum over the `4(k+1) × 4(k+1)` active-tile doubly-periodic Wang
   torus `(wangTorusLeft k, wangTorusTop k)` (strictly inside `{(0, 1), (0, 2), (1, 0), (1, 1)}`)
   vanishes identically in `ℝ`.
3. **Global Tropical Equivalence (`collatz_iff_tropicalTwoBodyPot_lyapunov`,
   `collatz_iff_eisensteinWang_tropical_lyapunov`):**
   `CollatzConjecture` holds iff `tropicalTwoBodyPot`—and equivalently, some piecewise-maximum
   `EisensteinWangTropicalPot fs C`—is a `SyracuseControlLyapunovAbove 134217728` potential.
4. **Master Prototype v1 Synthesis (`eisenstein_wang_tropical_prototype_v1`):**
   Combines the global equivalence, unconditional `popcount ≤ 8` control (`k ≤ 8`) defeating
   `805,306,399`, `3 × 3` cubic resultant cycle dichotomy, and 6-tile Wang column balance + `B-22`.
-/

namespace PerfectoidBridge

open Polynomial CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.CubicShiftHornerResultant

noncomputable section

/-- Binary digit list (LSB-first `Nat` in `{0, 1}`) for Wang-tile column actions. -/
def natToBits : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let q := (n + 1) / 2
    have : q < n + 1 := by omega
    ((n + 1) % 2) :: natToBits q

theorem bitsVal_natToBits (n : ℕ) : bitsVal (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, bitsVal]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := by omega
      rw [natToBits]
      simp only [bitsVal, ih ((m + 1) / 2) hdiv]
      omega

theorem natToBits_digits (n : ℕ) : ∀ b ∈ natToBits n, b < 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => intro b hb; simp [natToBits] at hb
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := by omega
      intro b hb
      rw [natToBits] at hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · omega
      · exact ih ((m + 1) / 2) hdiv b hb'

/-- Unified Eisenstein–Wang–Tropical state carrying arithmetic, polynomial, 2-adic/Wang-tile,
    and 2-body motif fibers. -/
structure EisensteinWangState where
  raw : ℕ
  bkPoly : Polynomial ℤ
  signedNafPoly : Polynomial ℤ
  wangOddCol : List ℕ × ℕ
  bitHeight : ℕ
  hamming : ℕ
  motif101 : ℕ
  motif11 : ℕ

/-- Canonical lift `ℕ → EisensteinWangState`. -/
def toEisensteinWangState (n : ℕ) : EisensteinWangState where
  raw := n
  bkPoly := binPoly n
  signedNafPoly := nafPoly n
  wangOddCol := colPass 2 (natToBits (n / 2))
  bitHeight := bitLen n
  hamming := popcount n
  motif101 := adj101Count n
  motif11 := adj11Count n

/-- Simultaneous fiber specializations of `toEisensteinWangState n`:
    `X = 2` (`n`), `X = 1` (`popcount n`), `(2 - X)` NAF carry equivalence, and 6-tile column
    arithmetic on odd `n`. -/
theorem eisensteinWangState_fibers (n : ℕ) :
    (toEisensteinWangState n).bkPoly.eval 2 = (n : ℤ) ∧
    (toEisensteinWangState n).bkPoly.eval 1 = (popcount n : ℤ) ∧
    (toEisensteinWangState n).signedNafPoly.eval 2 = (n : ℤ) ∧
    (toEisensteinWangState n).bkPoly - (toEisensteinWangState n).signedNafPoly =
      (2 - Polynomial.X) * nafCarryPoly n ∧
    (n % 2 = 1 →
      bitsVal (toEisensteinWangState n).wangOddCol.1 +
          2 ^ (natToBits (n / 2)).length * (toEisensteinWangState n).wangOddCol.2 =
        3 * (n / 2) + 2) := by
  refine ⟨eval_two_binPoly n, eval_one_binPoly n, eval_two_nafPoly n,
    binPoly_sub_nafPoly_eq_eisenstein n, ?_⟩
  intro _hodd
  have hcol := colPass_spec 2 (natToBits (n / 2))
  rw [bitsVal_natToBits] at hcol
  exact hcol.symm

/-- Real-valued edge-potential sum along a vertex list. -/
def wangRealEdgeSum (φ : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | d :: ds => φ d + wangRealEdgeSum φ ds

/-- Real-valued edge-coboundary charge sum across a tile list. -/
def wangRealCoboundarySum (φH φV : ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (r, d) :: ts =>
    (φH (tile r d).2 - φH r) + (φV (tile r d).1 - φV d) + wangRealCoboundarySum φH φV ts

private lemma wangRealEdgeSum_append (φ : ℕ → ℝ) (xs ys : List ℕ) :
    wangRealEdgeSum φ (xs ++ ys) = wangRealEdgeSum φ xs + wangRealEdgeSum φ ys := by
  induction xs with
  | nil => simp [wangRealEdgeSum]
  | cons x xs ih =>
    simp only [List.cons_append, wangRealEdgeSum, ih]
    ring

private lemma wangRealCoboundarySum_append (φH φV : ℕ → ℝ) (xs ys : List (ℕ × ℕ)) :
    wangRealCoboundarySum φH φV (xs ++ ys) =
      wangRealCoboundarySum φH φV xs + wangRealCoboundarySum φH φV ys := by
  induction xs with
  | nil => simp [wangRealCoboundarySum]
  | cons rd xs ih =>
    rcases rd with ⟨r, d⟩
    simp only [List.cons_append, wangRealCoboundarySum, ih]
    ring

private lemma wangRealCoboundarySum_rowPass (φH φV : ℕ → ℝ) :
    ∀ (r : ℕ) (ds : List ℕ),
      wangRealCoboundarySum φH φV (rowPassTiles r ds) =
        (φH (rowPass r ds).2 - φH r) +
          (wangRealEdgeSum φV (rowPass r ds).1 - wangRealEdgeSum φV ds)
  | _, [] => by simp [rowPassTiles, wangRealCoboundarySum, rowPass, wangRealEdgeSum]
  | r, d :: ds => by
    have ih := wangRealCoboundarySum_rowPass φH φV (tile r d).2 ds
    simp only [rowPassTiles, wangRealCoboundarySum, rowPass, wangRealEdgeSum, ih]
    ring

private lemma wangRealCoboundarySum_gridRows (φH φV : ℕ → ℝ) :
    ∀ (left top : List ℕ),
      wangRealCoboundarySum φH φV (gridRowsTiles left top) =
        (wangRealEdgeSum φH (gridRows left top).2 - wangRealEdgeSum φH left) +
          (wangRealEdgeSum φV (gridRows left top).1 - wangRealEdgeSum φV top)
  | [], top => by simp [gridRowsTiles, wangRealCoboundarySum, gridRows, wangRealEdgeSum]
  | l :: ls, top => by
    have hrow := wangRealCoboundarySum_rowPass φH φV l top
    have ih := wangRealCoboundarySum_gridRows φH φV ls (rowPass l top).1
    simp only [gridRowsTiles, gridRows, wangRealEdgeSum, wangRealCoboundarySum_append, hrow, ih]
    ring

/-- **Barrier `B-22` (Real-Valued Doubly-Periodic Active-Tile Wang Discharging Obstruction):**
    for every `k : ℕ` and every real edge potentials `φH φV : ℕ → ℝ`, the `4(k+1) × 4(k+1)` torus
    is doubly-periodic (`gridRows (wangTorusLeft k) (wangTorusTop k) = (wangTorusTop k, wangTorusLeft k)`),
    supported strictly on the 4 active tiles `{(0, 1), (0, 2), (1, 0), (1, 1)}`, and satisfies
    `wangRealCoboundarySum φH φV (gridRowsTiles (wangTorusLeft k) (wangTorusTop k)) = 0`. -/
theorem no_doubly_periodic_wang_real_edge_discharging_barrier (k : ℕ) (φH φV : ℕ → ℝ) :
    gridRows (wangTorusLeft k) (wangTorusTop k) = (wangTorusTop k, wangTorusLeft k) ∧
    (∀ t ∈ gridRowsTiles (wangTorusLeft k) (wangTorusTop k),
      t = (0, 1) ∨ t = (0, 2) ∨ t = (1, 0) ∨ t = (1, 1)) ∧
    wangRealCoboundarySum φH φV (gridRowsTiles (wangTorusLeft k) (wangTorusTop k)) = 0 := by
  refine ⟨wangTorus_is_doubly_periodic k, wangTorus_active_interior_tiles k, ?_⟩
  rw [wangRealCoboundarySum_gridRows, wangTorus_is_doubly_periodic]
  dsimp only
  ring

/-- First piecewise-maximum tropical branch evaluated on `EisensteinWangState`. -/
def ewBranch1 (s : EisensteinWangState) : ℕ :=
  7 * Nat.min s.hamming 24 + 2 * Nat.min s.motif101 24 + 2 * Nat.min s.motif11 24

/-- Second piecewise-maximum tropical branch evaluated on `EisensteinWangState`. -/
def ewBranch2 (s : EisensteinWangState) : ℕ :=
  6 * Nat.min s.hamming 24 + 3 * Nat.min s.motif101 24 + 3 * Nat.min s.motif11 24

/-- General piecewise-maximum tropical potential over a finite list of `EisensteinWangState → ℕ`
    motif detectors. -/
def EisensteinWangTropicalPot (fs : List (EisensteinWangState → ℕ)) (C : ℕ) (n : ℕ) : ℕ :=
  16 * (toEisensteinWangState n).bitHeight + C -
    fs.foldl (fun acc f => Nat.max acc (f (toEisensteinWangState n))) 0

theorem tropicalTwoBodyPot_eq_eisensteinWangTropicalPot (n : ℕ) :
    tropicalTwoBodyPot n = EisensteinWangTropicalPot [ewBranch1, ewBranch2] 512 n := by
  unfold tropicalTwoBodyPot tropicalBonusFrom EisensteinWangTropicalPot ewBranch1 ewBranch2
    toEisensteinWangState
  simp

private theorem iterCollatz_val2_eq_oddPart_p59 (z : ℕ) (hz : 1 ≤ z) :
    iterCollatz (val2 z) z = oddPart z := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ih hm
  have hval : val2 m = if h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0 := by rw [val2]
  have hodd : oddPart m = if h : 0 < m ∧ m % 2 = 0 then oddPart (m / 2) else m := by rw [oddPart]
  rw [hval, hodd]
  split
  · rename_i hc
    have hstep : collatzStep m = m / 2 := by unfold collatzStep; split <;> omega
    have ih' := ih (m / 2) (by omega) (by omega)
    calc
      iterCollatz (val2 (m / 2) + 1) m = iterCollatz (val2 (m / 2)) (collatzStep m) := by
          rw [Nat.add_comm, iterCollatz_add]; rfl
      _ = iterCollatz (val2 (m / 2)) (m / 2) := by rw [hstep]
      _ = oddPart (m / 2) := ih'
  · rfl

private theorem halving_prefix_even_p59 :
    ∀ j z : ℕ, 1 ≤ z → j < val2 z → iterCollatz j z % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro z hz hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · exact hc.2
    · omega
  | succ j ih =>
    intro z hz hj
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

private theorem odd_reaches_one_syracuse_of_collatz (hC : CollatzConjecture) :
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
    exact iterCollatz_val2_eq_oddPart_p59 (3 * m + 1) (by omega)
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
        exact halving_prefix_even_p59 j (3 * m + 1) (by omega) (by omega)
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

private theorem bitLen_ge_28_of_gt_134m {n : ℕ} (hn : 134217728 < n) : 28 ≤ bitLen n := by
  have hlt := lt_two_pow_bitLen n
  rcases Nat.lt_or_ge (bitLen n) 28 with h27 | h28
  · exfalso
    have hpow : 2 ^ bitLen n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
    have h27v : 2 ^ 27 = 134217728 := by decide
    omega
  · exact h28

/-- **Global Tropical Control-Lyapunov Equivalence (`tropicalTwoBodyPot`):**
    `CollatzConjecture` holds iff the concrete piecewise-maximum tropical potential
    `tropicalTwoBodyPot` satisfies `SyracuseControlLyapunovAbove 134217728`. -/
theorem collatz_iff_tropicalTwoBodyPot_lyapunov :
    CollatzConjecture ↔ SyracuseControlLyapunovAbove 134217728 tropicalTwoBodyPot := by
  constructor
  · intro hC n hn hodd
    obtain ⟨k, hk1, hk_one⟩ := odd_reaches_one_syracuse_of_collatz hC n (by omega) hodd
    refine ⟨k, hk1, ?_⟩
    rw [hk_one]
    have hv1 : tropicalTwoBodyPot 1 = 521 := by
      rw [← tropicalTwoBodyPotFast64_eq]
      decide
    have hbl := bitLen_ge_28_of_gt_134m hn
    have h1 : Nat.min (popcount n) 24 ≤ 24 := by simp only [Nat.min_def]; split <;> omega
    have h2 : Nat.min (adj101Count n) 24 ≤ 24 := by simp only [Nat.min_def]; split <;> omega
    have h3 : Nat.min (adj11Count n) 24 ≤ 24 := by simp only [Nat.min_def]; split <;> omega
    have hbonus_ub : tropicalBonusFrom (popcount n) (adj101Count n) (adj11Count n) ≤ 288 := by
      unfold tropicalBonusFrom
      exact Nat.max_le.mpr ⟨by omega, by omega⟩
    have hpot_ge : 672 ≤ tropicalTwoBodyPot n := by
      change 672 ≤ 16 * bitLen n + 512 -
        tropicalBonusFrom (popcount n) (adj101Count n) (adj11Count n)
      omega
    omega
  · intro hL
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr ⟨tropicalTwoBodyPot, hL⟩

/-- **Unified Object Equivalence (`EisensteinWangTropicalPot`):**
    `CollatzConjecture` holds iff there exist finite piecewise-maximum tropical detector branches
    `fs : List (EisensteinWangState → ℕ)` and offset `C : ℕ` giving a `SyracuseControlLyapunovAbove`
    certificate above `134,217,728`. -/
theorem collatz_iff_eisensteinWang_tropical_lyapunov :
    CollatzConjecture ↔
      ∃ (fs : List (EisensteinWangState → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (EisensteinWangTropicalPot fs C) := by
  constructor
  · intro hC
    refine ⟨[ewBranch1, ewBranch2], 512, ?_⟩
    have hpot : EisensteinWangTropicalPot [ewBranch1, ewBranch2] 512 = tropicalTwoBodyPot :=
      funext fun m => (tropicalTwoBodyPot_eq_eisensteinWangTropicalPot m).symm
    rw [hpot]
    exact collatz_iff_tropicalTwoBodyPot_lyapunov.mp hC
  · rintro ⟨fs, C, hL⟩
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr
      ⟨EisensteinWangTropicalPot fs C, hL⟩

/-- **Prototype v1 Master Synthesis (`eisenstein_wang_tropical_prototype_v1`):**
    unifies all four Phase 59 milestones:
    1. Exact `↔` global equivalence via `EisensteinWangTropicalPot` / `tropicalTwoBodyPot`.
    2. Milestone 1 (`popcount ≤ 8` in `k ≤ 8` above `2^27`, defeating Phase-55 wall `805,306,399`).
    3. Milestone 2a (`3 × 3` `circShift3` cubic resultant cycle dichotomy + 4-foil separation).
    4. Milestone 2b (Barrier `B-22` real active-tile Wang torus coboundary vanishing +
       zero-west periodic cylinder rigidity + 6-tile column carry/popcount balance). -/
theorem eisenstein_wang_tropical_prototype_v1 :
    (CollatzConjecture ↔
      ∃ (fs : List (EisensteinWangState → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (EisensteinWangTropicalPot fs C)) ∧
    (∀ x : ℕ, 134217728 < x → x % 2 = 1 → popcount x ≤ 8 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ tropicalTwoBodyPot (iterSyracuse k x) < tropicalTwoBodyPot x) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 8 → twoBodyPot 805306399 ≤ twoBodyPot (iterSyracuse k 805306399)) ∧
    tropicalTwoBodyPot (iterSyracuse 8 805306399) < tropicalTwoBodyPot 805306399 ∧
    (∀ (k : ℕ) (φH φV : ℕ → ℝ),
      wangRealCoboundarySum φH φV (gridRowsTiles (wangTorusLeft k) (wangTorusTop k)) = 0) ∧
    (∀ (H : ℕ), 1 ≤ H → ∀ (top right : List ℕ),
      gridRows (List.replicate H 0) top = (top, right) → tritsVal top = 0 ∧ bitsVal right = 0) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (w : ℕ → Bool), (∀ k, w (k + S) = w k) →
      ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) →
      3 ^ onesTotal S w < 2 ^ S →
      ((x 0 = 1 ∨ x 0 = 2) ∧ ∀ a b c : ℕ, (circShift3 S w a b c).det = 0) ∨
        (∃ a b c : ℕ, 0 < (circShift3 S w a b c).det ∧
          ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 3 ∣ (circShift3 S w a b c).det)) := by
  refine ⟨collatz_iff_eisensteinWang_tropical_lyapunov,
    odd_gt_134m_popcount_le_eight_tropical_drop,
    twoBodyPot_fails_on_805306399_and_tropical_drops.2.2.1,
    twoBodyPot_fails_on_805306399_and_tropical_drops.2.2.2,
    fun k φH φV => (no_doubly_periodic_wang_real_edge_discharging_barrier k φH φV).2.2,
    zero_west_periodic_cylinder_trivial,
    fun _ hS w h_per x hx_pos hx_per h_step hratio =>
      integer_cycle_circShift3_dichotomy hS w h_per x hx_pos hx_per h_step hratio⟩

/-- Explicit Non-Vacuity Witness unifying all fibers of `toEisensteinWangState` on `805,306,399`. -/
example :
    134217728 < 805306399 ∧
    (toEisensteinWangState 805306399).hamming = 7 ∧
    tropicalTwoBodyPot (iterSyracuse 8 805306399) < tropicalTwoBodyPot 805306399 ∧
    (toEisensteinWangState 805306399).bkPoly.eval 2 = (805306399 : ℤ) ∧
    (toEisensteinWangState 805306399).bkPoly - (toEisensteinWangState 805306399).signedNafPoly =
      (2 - Polynomial.X) * nafCarryPoly 805306399 :=
  ⟨by decide, twoBodyPot_fails_on_805306399_and_tropical_drops.2.1,
   twoBodyPot_fails_on_805306399_and_tropical_drops.2.2.2,
   (eisensteinWangState_fibers 805306399).1,
   (eisensteinWangState_fibers 805306399).2.2.2.1⟩

end

end PerfectoidBridge
