import PerfectoidBridge.AdelicProductRigidity
import CollatzLean.SyracuseTwoBodyControl

/-!
# Phase 55 Track B (Part B): 1-Step 2-Body Run-Gap Farkas Barrier (`B-09`), Arbitrary-Horizon Mersenne Rising, & Control-Lyapunov Bridge

Complements the pure-kernel variable-horizon `popcount ≤ 6` drop theorem (`CollatzLean.odd_gt_134m_popcount_le_six_twoBody_drop`) with two universally quantified impossibility barriers and the bridge into `SyracuseControlLyapunovAbove 134217728`:

1. **Barrier `B-09a` — Universal 1-Step 2-Body Run-Gap Farkas Barrier (`no_one_step_two_body_run_gap_lyapunov_above_134m`):**
   Even expanding `B-07`'s 1-body basis to full `k = 1` 2-body run-gap potentials
   `bitLen n + ∑ ψ(min l_i 3) + ∑ K(min g_i 3, min l_i 2, min l_{i+1} 2)` over **arbitrary**
   weights `ψ : ℕ → ℝ` and `K : ℕ → ℕ → ℕ → ℝ`, an exact `15`-seed integer Farkas dual ray above
   `2^27` (`∑ w_i · Δfeat_i = 0`, `∑ w_i · ΔbitLen_i = 551,641 > 0`) forces at least one
   non-decreasing Syracuse step (`∀ ψ K, ∃ n > 134217728, V(n) ≤ V(syracuseStep n)`).
2. **Barrier `B-09b` — Arbitrary-Horizon Mersenne Rising Theorem (`mersenne_rising_bitLen_all_steps_above_134m`):**
   For **every** horizon bound `K_max ≥ 1`, `n = 2 ^ (K_max + 28) - 1 > 134,217,728` strictly rises
   in both value and `bitLen` for every `1 ≤ k ≤ K_max`.
3. **Control-Lyapunov Bridge (`twoBodyPot_controlLyapunov_on_popcount_le_six`):**
   Embeds `odd_gt_134m_popcount_le_six_twoBody_drop` into `PerfectoidBridge`'s `SyracuseControlLyapunovAbove`
   framework (+ non-vacuity witness at `134,217,759`).
-/

namespace PerfectoidBridge

open scoped BigOperators
open CollatzLean

noncomputable section

/-- Auxiliary scanner returning `(trailingRunLength b n, quotientAfterRun)` for `b ∈ {0, 1}`. -/
def countBitRun (b n : ℕ) : ℕ × ℕ :=
  if _hn : n = 0 then (0, 0)
  else if n % 2 = b then
    let res := countBitRun b (n / 2)
    (res.1 + 1, res.2)
  else (0, n)
termination_by n
decreasing_by omega

/-- Exact LSB-first `(runs, gaps)` binary decomposition matching `wall_climbing_lab.py`. -/
def runsAndGaps (n : ℕ) : List ℕ × List ℕ :=
  if _hn : n = 0 then ([], [])
  else if n % 2 = 0 then
    let gRes := countBitRun 0 n
    runsAndGaps gRes.2
  else
    let rRes := countBitRun 1 n
    if _hm : rRes.2 = 0 then ([rRes.1], [])
    else
      let gRes := countBitRun 0 rRes.2
      let rest := runsAndGaps gRes.2
      (rRes.1 :: rest.1, gRes.1 :: rest.2)
termination_by n
decreasing_by
  · have hstep : ∀ (b x : ℕ), 0 < x → x % 2 = b → (countBitRun b x).2 < x := by
      intro b x hx hb
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        have hne : x ≠ 0 := by omega
        rw [countBitRun]
        simp only [hne, ↓reduceDIte, hb, ↓reduceIte]
        rcases Nat.eq_zero_or_pos (x / 2) with h0 | hpos
        · rw [h0, countBitRun]
          simp
          exact hx
        · by_cases hb2 : (x / 2) % 2 = b
          · have hsub := ih (x / 2) (by omega) hpos hb2
            omega
          · have hne2 : x / 2 ≠ 0 := by omega
            rw [countBitRun]
            simp only [hne2, ↓reduceDIte, hb2, ↓reduceIte]
            omega
    exact hstep 0 n (by omega) (by assumption)
  · have hle : ∀ (b x : ℕ), (countBitRun b x).2 ≤ x := by
      intro b x
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        rw [countBitRun]
        split_ifs
        · omega
        · exact Nat.le_trans (ih (x / 2) (by omega)) (by omega)
        · exact Nat.le_refl _
    have hlt_r : (countBitRun 1 n).2 < n := by
      rw [countBitRun]
      have hne : n ≠ 0 := by omega
      have h1 : n % 2 = 1 := by omega
      simp only [hne, ↓reduceDIte, h1, ↓reduceIte]
      change (countBitRun 1 (n / 2)).2 < n
      exact Nat.lt_of_le_of_lt (hle 1 (n / 2)) (by omega)
    exact Nat.lt_of_le_of_lt (hle 0 (countBitRun 1 n).2) hlt_r

/-- Pair adjacent run lengths with each gap: `[(g₀, l₀, l₁), ...]`. -/
def adjRunGapTriples : List ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | l1 :: l2 :: ls, g :: gs => (g, l1, l2) :: adjRunGapTriples (l2 :: ls) gs
  | _, _ => []

/-- Exact `15`-dimensional 2-body run-gap integer feature vector (`L₁ = 3, L₂ = 2, G = 3`). -/
def feat15Vec (n : ℕ) (j : Fin 15) : ℕ :=
  let rg := runsAndGaps n
  if _hj : j.1 < 3 then
    rg.1.countP (fun l => decide (Nat.min l 3 = j.1 + 1))
  else
    let idx := j.1 - 3
    let gi := idx / 4 + 1
    let rem := idx % 4
    let l1 := rem / 2 + 1
    let l2 := rem % 2 + 1
    (adjRunGapTriples rg.1 rg.2).countP (fun t =>
      decide (Nat.min t.1 3 = gi ∧ Nat.min t.2.1 2 = l1 ∧ Nat.min t.2.2 2 = l2))

/-- Arbitrary-weight 1-step capped 2-body run-gap potential over `ℝ`. -/
def twoBodyRealPot (ψ : ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  let rg := runsAndGaps n
  (bitLen n : ℝ) +
    (rg.1.map (fun l => ψ (Nat.min l 3))).sum +
    ((adjRunGapTriples rg.1 rg.2).map (fun t => K (Nat.min t.1 3) (Nat.min t.2.1 2) (Nat.min t.2.2 2))).sum

private theorem sum_map_eq_feat15_runs (ψ : ℕ → ℝ) (rs : List ℕ) :
    (∀ l ∈ rs, 1 ≤ l) →
    (rs.map (fun l => ψ (Nat.min l 3))).sum =
      ∑ i ∈ Finset.range 3,
        (rs.countP (fun l => decide (Nat.min l 3 = i + 1)) : ℝ) * ψ (i + 1) := by
  intro hpos
  induction rs with
  | nil => simp
  | cons l rs ih =>
    have hl1 : 1 ≤ l := hpos l (by simp)
    have hrest : ∀ l' ∈ rs, 1 ≤ l' := fun l' hl' => hpos l' (by simp [hl'])
    rw [List.map_cons, List.sum_cons, ih hrest]
    have hm13 : Nat.min l 3 = 1 ∨ Nat.min l 3 = 2 ∨ Nat.min l 3 = 3 := by
      simp only [Nat.min_def]
      split_ifs <;> omega
    have hsplit : ∀ k ∈ Finset.range 3,
        ((l :: rs).countP (fun x => decide (Nat.min x 3 = k + 1)) : ℝ) * ψ (k + 1) =
          (rs.countP (fun x => decide (Nat.min x 3 = k + 1)) : ℝ) * ψ (k + 1) +
            (if Nat.min l 3 = k + 1 then ψ (k + 1) else 0) := by
      intro k _
      rw [List.countP_cons]
      by_cases hcond : Nat.min l 3 = k + 1
      · simp only [hcond, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · simp [hcond]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h_delta : (∑ k ∈ Finset.range 3, if Nat.min l 3 = k + 1 then ψ (k + 1) else 0) =
        ψ (Nat.min l 3) := by
      rcases hm13 with h1 | h2 | h3
      · rw [h1, Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp; omega
        · simp
      · rw [h2, Finset.sum_eq_single 1]
        · simp
        · intro b _ hb; simp; omega
        · simp
      · rw [h3, Finset.sum_eq_single 2]
        · simp
        · intro b _ hb; simp; omega
        · simp
    rw [h_delta]
    ring

private theorem sum_map_eq_feat15_triples (K : ℕ → ℕ → ℕ → ℝ) (ts : List (ℕ × ℕ × ℕ)) :
    (∀ t ∈ ts, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) →
    (ts.map (fun t => K (Nat.min t.1 3) (Nat.min t.2.1 2) (Nat.min t.2.2 2))).sum =
      ∑ idx ∈ Finset.range 12,
        (ts.countP (fun t =>
          decide (Nat.min t.1 3 = idx / 4 + 1 ∧ Nat.min t.2.1 2 = (idx % 4) / 2 + 1 ∧
            Nat.min t.2.2 2 = (idx % 4) % 2 + 1)) : ℝ) *
          K (idx / 4 + 1) ((idx % 4) / 2 + 1) ((idx % 4) % 2 + 1) := by
  intro hpos
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := hpos t (by simp)
    have hrest : ∀ t' ∈ ts, 1 ≤ t'.1 ∧ 1 ≤ t'.2.1 ∧ 1 ≤ t'.2.2 := fun t' ht' => hpos t' (by simp [ht'])
    rw [List.map_cons, List.sum_cons, ih hrest]
    have hg_rng : 1 ≤ Nat.min t.1 3 ∧ Nat.min t.1 3 ≤ 3 := by
      simp only [Nat.min_def]; split_ifs <;> omega
    have hl1_rng : 1 ≤ Nat.min t.2.1 2 ∧ Nat.min t.2.1 2 ≤ 2 := by
      simp only [Nat.min_def]; split_ifs <;> omega
    have hl2_rng : 1 ≤ Nat.min t.2.2 2 ∧ Nat.min t.2.2 2 ≤ 2 := by
      simp only [Nat.min_def]; split_ifs <;> omega
    let idx0 : ℕ :=
      (Nat.min t.1 3 - 1) * 4 + (Nat.min t.2.1 2 - 1) * 2 + (Nat.min t.2.2 2 - 1)
    have hidx0_lt : idx0 < 12 := by omega
    have hidx0_g : idx0 / 4 + 1 = Nat.min t.1 3 := by omega
    have hidx0_l1 : (idx0 % 4) / 2 + 1 = Nat.min t.2.1 2 := by omega
    have hidx0_l2 : (idx0 % 4) % 2 + 1 = Nat.min t.2.2 2 := by omega
    have hsplit : ∀ idx ∈ Finset.range 12,
        ((t :: ts).countP (fun u =>
          decide (Nat.min u.1 3 = idx / 4 + 1 ∧ Nat.min u.2.1 2 = (idx % 4) / 2 + 1 ∧
            Nat.min u.2.2 2 = (idx % 4) % 2 + 1)) : ℝ) *
          K (idx / 4 + 1) ((idx % 4) / 2 + 1) ((idx % 4) % 2 + 1) =
          (ts.countP (fun u =>
            decide (Nat.min u.1 3 = idx / 4 + 1 ∧ Nat.min u.2.1 2 = (idx % 4) / 2 + 1 ∧
              Nat.min u.2.2 2 = (idx % 4) % 2 + 1)) : ℝ) *
            K (idx / 4 + 1) ((idx % 4) / 2 + 1) ((idx % 4) % 2 + 1) +
            (if idx = idx0 then K (Nat.min t.1 3) (Nat.min t.2.1 2) (Nat.min t.2.2 2) else 0) := by
      intro idx hmem
      rw [List.countP_cons]
      by_cases heq : idx = idx0
      · subst heq
        have hidx0_l2' : Nat.min t.2.2 2 = idx0 % 2 + 1 := by omega
        simp [hidx0_g, hidx0_l1, hidx0_l2']
        ring
      · have hne : ¬ (Nat.min t.1 3 = idx / 4 + 1 ∧ Nat.min t.2.1 2 = (idx % 4) / 2 + 1 ∧
            Nat.min t.2.2 2 = idx % 2 + 1) := by
          intro hcon
          have : idx = idx0 := by omega
          exact heq this
        simp [heq]
        left
        intro h1 h2 h3
        exact hne ⟨h1, h2, h3⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdelta :
        (∑ idx ∈ Finset.range 12,
          if idx = idx0 then K (Nat.min t.1 3) (Nat.min t.2.1 2) (Nat.min t.2.2 2) else 0) =
          K (Nat.min t.1 3) (Nat.min t.2.1 2) (Nat.min t.2.2 2) := by
      rw [Finset.sum_eq_single idx0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hidx0_lt))
    rw [hdelta]
    ring

private theorem countBitRun_ge_one (b x : ℕ) (hx : 0 < x) (hb : x % 2 = b) :
    1 ≤ (countBitRun b x).1 ∧ (∀ m, (countBitRun b x).2 = m → m = 0 ∨ m % 2 ≠ b) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have hne : x ≠ 0 := by omega
    rw [countBitRun]
    simp only [hne, ↓reduceDIte, hb, ↓reduceIte]
    rcases Nat.eq_zero_or_pos (x / 2) with h0 | hpos
    · have hc : countBitRun b 0 = (0, 0) := by rw [countBitRun]; simp
      rw [h0, hc]
      exact ⟨by omega, fun m hm => Or.inl hm.symm⟩
    · by_cases hb2 : (x / 2) % 2 = b
      · obtain ⟨ih1, ih2⟩ := ih (x / 2) (by omega) hpos hb2
        exact ⟨by omega, fun m hm => ih2 m hm⟩
      · have hne2 : x / 2 ≠ 0 := by omega
        have hc : countBitRun b (x / 2) = (0, x / 2) := by
          rw [countBitRun]
          simp only [hne2, ↓reduceDIte, hb2, ↓reduceIte]
        rw [hc]
        exact ⟨by omega, fun m hm => Or.inr (by subst hm; exact hb2)⟩

private theorem runsAndGaps_pos (n : ℕ) :
    (∀ l ∈ (runsAndGaps n).1, 1 ≤ l) ∧ (∀ g ∈ (runsAndGaps n).2, 1 ≤ g) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [runsAndGaps]
    · have hne : n ≠ 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · rw [runsAndGaps]
        simp only [hne, ↓reduceDIte, hev, ↓reduceIte]
        have hlt : (countBitRun 0 n).2 < n := by
          have hle : ∀ (b x : ℕ), (countBitRun b x).2 ≤ x := by
            intro b x
            induction x using Nat.strong_induction_on with
            | ind x ihx =>
              rw [countBitRun]
              split_ifs
              · omega
              · exact Nat.le_trans (ihx (x / 2) (by omega)) (by omega)
              · exact Nat.le_refl _
          have hstep : (countBitRun 0 n).2 ≤ n / 2 := by
            rw [countBitRun]
            simp only [hne, ↓reduceDIte, hev, ↓reduceIte]
            exact hle 0 (n / 2)
          omega
        exact ih (countBitRun 0 n).2 hlt
      · have hne2 : n % 2 ≠ 0 := by omega
        rw [runsAndGaps]
        simp only [hne, ↓reduceDIte, hne2, ↓reduceIte]
        obtain ⟨hr1, _⟩ := countBitRun_ge_one 1 n hn hodd
        by_cases hm0 : (countBitRun 1 n).2 = 0
        · simp [hm0, hr1]
        · simp only [hm0, ↓reduceDIte]
          have h10 : (countBitRun 1 n).2 % 2 = 0 := by
            obtain ⟨_, hmod⟩ := countBitRun_ge_one 1 n hn hodd
            rcases hmod _ rfl with hz | hne1
            · exact absurd hz hm0
            · omega
          have hpos_r : 0 < (countBitRun 1 n).2 := Nat.pos_of_ne_zero hm0
          obtain ⟨hg1, _⟩ := countBitRun_ge_one 0 (countBitRun 1 n).2 hpos_r h10
          have hlt2 : (countBitRun 0 (countBitRun 1 n).2).2 < n := by
            have hle : ∀ (b x : ℕ), (countBitRun b x).2 ≤ x := by
              intro b x
              induction x using Nat.strong_induction_on with
              | ind x ihx =>
                rw [countBitRun]
                split_ifs
                · omega
                · exact Nat.le_trans (ihx (x / 2) (by omega)) (by omega)
                · exact Nat.le_refl _
            have hle_r : (countBitRun 1 n).2 ≤ n / 2 := by
              rw [countBitRun]
              simp only [hne, ↓reduceDIte, hodd, ↓reduceIte]
              exact hle 1 (n / 2)
            exact Nat.lt_of_le_of_lt (hle 0 _) (by omega)
          obtain ⟨ihr, ihg⟩ := ih (countBitRun 0 (countBitRun 1 n).2).2 hlt2
          constructor
          · intro l hl
            simp only [List.mem_cons] at hl
            rcases hl with rfl | hl'
            · exact hr1
            · exact ihr l hl'
          · intro g hg
            simp only [List.mem_cons] at hg
            rcases hg with rfl | hg'
            · exact hg1
            · exact ihg g hg'

private theorem adjRunGapTriples_pos (rs gs : List ℕ)
    (hr : ∀ l ∈ rs, 1 ≤ l) (hg : ∀ g ∈ gs, 1 ≤ g) :
    ∀ t ∈ adjRunGapTriples rs gs, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 := by
  induction rs generalizing gs with
  | nil => intro t ht; simp [adjRunGapTriples] at ht
  | cons l1 rs ih =>
    cases rs with
    | nil => intro t ht; simp [adjRunGapTriples] at ht
    | cons l2 rs' =>
      cases gs with
      | nil => intro t ht; simp [adjRunGapTriples] at ht
      | cons g gs' =>
        intro t ht
        simp only [adjRunGapTriples, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact ⟨hg g (by simp), hr l1 (by simp), hr l2 (by simp)⟩
        · exact ih gs' (fun x hx => hr x (by simp [hx])) (fun x hx => hg x (by simp [hx])) t ht'

private def weightBasis15 (ψ : ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ) (j : Fin 15) : ℝ :=
  if _hj : j.1 < 3 then ψ (j.1 + 1)
  else K ((j.1 - 3) / 4 + 1) (((j.1 - 3) % 4) / 2 + 1) (((j.1 - 3) % 4) % 2 + 1)

private theorem twoBodyRealPot_eq_sum_feat15 (ψ : ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    twoBodyRealPot ψ K n =
      (bitLen n : ℝ) + ∑ j : Fin 15, (feat15Vec n j : ℝ) * weightBasis15 ψ K j := by
  dsimp only [twoBodyRealPot]
  have hpos := runsAndGaps_pos n
  have htr_pos := adjRunGapTriples_pos _ _ hpos.1 hpos.2
  rw [sum_map_eq_feat15_runs ψ (runsAndGaps n).1 hpos.1,
    sum_map_eq_feat15_triples K (adjRunGapTriples (runsAndGaps n).1 (runsAndGaps n).2) htr_pos]
  have hcast : (∑ j : Fin 15, (feat15Vec n j : ℝ) * weightBasis15 ψ K j) =
      ∑ x ∈ Finset.range 15, if hx : x < 15 then
        (feat15Vec n ⟨x, hx⟩ : ℝ) * weightBasis15 ψ K ⟨x, hx⟩ else 0 := by
    symm
    refine Finset.sum_bij (fun x hx => ⟨x, Finset.mem_range.mp hx⟩)
      (fun x _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ h
      exact congrArg Fin.val h
    · intro j _
      exact ⟨j.1, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩
    · intro x hx
      simp [Finset.mem_range.mp hx]
  have hsplit15 :
      (∑ x ∈ Finset.range 15, if hx : x < 15 then
        (feat15Vec n ⟨x, hx⟩ : ℝ) * weightBasis15 ψ K ⟨x, hx⟩ else 0) =
      (∑ x ∈ Finset.range 3, if hx : x < 15 then
        (feat15Vec n ⟨x, hx⟩ : ℝ) * weightBasis15 ψ K ⟨x, hx⟩ else 0) +
      (∑ x ∈ Finset.range 12, if hx : 3 + x < 15 then
        (feat15Vec n ⟨3 + x, hx⟩ : ℝ) * weightBasis15 ψ K ⟨3 + x, hx⟩ else 0) :=
    Finset.sum_range_add
      (fun x => if hx : x < 15 then (feat15Vec n ⟨x, hx⟩ : ℝ) * weightBasis15 ψ K ⟨x, hx⟩ else 0)
      3 12
  rw [hcast, hsplit15]
  have h1 : (∑ i ∈ Finset.range 3,
      ((runsAndGaps n).1.countP (fun l => decide (Nat.min l 3 = i + 1)) : ℝ) * ψ (i + 1)) =
      ∑ x ∈ Finset.range 3,
        if hx : x < 15 then (feat15Vec n ⟨x, hx⟩ : ℝ) * weightBasis15 ψ K ⟨x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx3 : x < 3 := Finset.mem_range.mp hx
    have hx15 : x < 15 := by omega
    simp [hx15, feat15Vec, weightBasis15, hx3]
  have h2 : (∑ idx ∈ Finset.range 12,
      ((adjRunGapTriples (runsAndGaps n).1 (runsAndGaps n).2).countP (fun t =>
        decide (Nat.min t.1 3 = idx / 4 + 1 ∧ Nat.min t.2.1 2 = (idx % 4) / 2 + 1 ∧
          Nat.min t.2.2 2 = (idx % 4) % 2 + 1)) : ℝ) *
        K (idx / 4 + 1) ((idx % 4) / 2 + 1) ((idx % 4) % 2 + 1)) =
      ∑ x ∈ Finset.range 12,
        if hx : 3 + x < 15 then (feat15Vec n ⟨3 + x, hx⟩ : ℝ) * weightBasis15 ψ K ⟨3 + x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx12 : x < 12 := Finset.mem_range.mp hx
    have hx15 : 3 + x < 15 := by omega
    have hnot : ¬ (3 + x < 3) := by omega
    simp [hx15, feat15Vec, weightBasis15, hnot]
  rw [← h1, ← h2]
  ring

private def b09Seeds : Fin 15 → ℕ :=
  ![134238503, 134296095, 268435455, 1655757935, 1723392435,
    1882654479, 1548611519, 1875179145, 1595256905, 1100912103,
    1707029919, 1594686991, 1838273863, 1968355127, 1263848103]

private def b09Vals : Fin 15 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1]

private def b09Targets : Fin 15 → ℕ :=
  ![201357755, 201444143, 402653183, 2483636903, 2585088653,
    2823981719, 2322917279, 1406384359, 1196442679, 1651368155,
    2560544879, 2392030487, 2757410795, 2952532691, 1895772155]

private def b09Weights : Fin 15 → ℕ :=
  ![148016, 107570, 85095, 42487, 28083,
    99521, 124706, 19659, 8424, 44046,
    104325, 8850, 3245, 55329, 138112]

private def countBitRunFuel : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | k + 1, b, n =>
    if n = 0 then (0, 0)
    else if n % 2 = b then
      let res := countBitRunFuel k b (n / 2)
      (res.1 + 1, res.2)
    else (0, n)

private theorem countBitRunFuel_eq (b : ℕ) :
    ∀ k n : ℕ, n < 2 ^ k → countBitRunFuel k b n = countBitRun b n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    rw [countBitRun]; rfl
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [countBitRun]; simp [countBitRunFuel]
    · have hne : n ≠ 0 := Nat.ne_of_gt hn_pos
      rw [countBitRunFuel, countBitRun]
      simp only [hne, ↓reduceIte, ↓reduceDIte]
      split_ifs with hb
      · have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hn; omega
        rw [ih (n / 2) hdiv]
      · rfl

private theorem countBitRun_snd_le (b x : ℕ) : (countBitRun b x).2 ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [countBitRun]
    split_ifs
    · omega
    · exact Nat.le_trans (ih (x / 2) (by omega)) (by omega)
    · exact Nat.le_refl _

private theorem countBitRun_snd_lt {b x : ℕ} (hx : 0 < x) (hb : x % 2 = b) :
    (countBitRun b x).2 < x := by
  have hne : x ≠ 0 := Nat.ne_of_gt hx
  rw [countBitRun]
  simp only [hne, ↓reduceDIte, hb, ↓reduceIte]
  exact Nat.lt_of_le_of_lt (countBitRun_snd_le b (x / 2)) (by omega)

private def runsAndGapsFuel : ℕ → ℕ → List ℕ × List ℕ
  | 0, _ => ([], [])
  | k + 1, n =>
    if n = 0 then ([], [])
    else if n % 2 = 0 then
      let gRes := countBitRunFuel (k + 1) 0 n
      runsAndGapsFuel k gRes.2
    else
      let rRes := countBitRunFuel (k + 1) 1 n
      if rRes.2 = 0 then ([rRes.1], [])
      else
        let gRes := countBitRunFuel (k + 1) 0 rRes.2
        let rest := runsAndGapsFuel k gRes.2
        (rRes.1 :: rest.1, gRes.1 :: rest.2)

private theorem runsAndGapsFuel_eq :
    ∀ k n : ℕ, n < 2 ^ k → runsAndGapsFuel k n = runsAndGaps n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    rw [runsAndGaps]; rfl
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [runsAndGaps]; simp [runsAndGapsFuel]
    · have hne : n ≠ 0 := Nat.ne_of_gt hn_pos
      rw [runsAndGapsFuel, runsAndGaps]
      simp only [hne, ↓reduceIte, ↓reduceDIte]
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · simp only [hev, ↓reduceIte]
        rw [countBitRunFuel_eq 0 (k + 1) n hn]
        have hlt_pow : (countBitRun 0 n).2 < 2 ^ k := by
          have hstep : (countBitRun 0 n).2 ≤ n / 2 := by
            rw [countBitRun]; simp only [hne, ↓reduceDIte, hev, ↓reduceIte]
            exact countBitRun_snd_le 0 (n / 2)
          rw [Nat.pow_succ'] at hn
          omega
        exact ih _ hlt_pow
      · have hne2 : n % 2 ≠ 0 := by omega
        simp only [hne2, ↓reduceIte]
        rw [countBitRunFuel_eq 1 (k + 1) n hn]
        have hr_lt_pow : (countBitRun 1 n).2 < 2 ^ k := by
          have hstep : (countBitRun 1 n).2 ≤ n / 2 := by
            rw [countBitRun]; simp only [hne, ↓reduceDIte, hodd, ↓reduceIte]
            exact countBitRun_snd_le 1 (n / 2)
          rw [Nat.pow_succ'] at hn
          omega
        by_cases hr0 : (countBitRun 1 n).2 = 0
        · simp [hr0]
        · simp only [hr0, ↓reduceIte, ↓reduceDIte]
          have hr_lt_pow1 : (countBitRun 1 n).2 < 2 ^ (k + 1) := by
            rw [Nat.pow_succ']; omega
          rw [countBitRunFuel_eq 0 (k + 1) (countBitRun 1 n).2 hr_lt_pow1]
          have hg_lt_pow : (countBitRun 0 (countBitRun 1 n).2).2 < 2 ^ k :=
            Nat.lt_of_le_of_lt (countBitRun_snd_le 0 _) hr_lt_pow
          rw [ih _ hg_lt_pow]

private def feat15VecFast32 (n : ℕ) (j : Fin 15) : ℕ :=
  let rg := runsAndGapsFuel 32 n
  if _hj : j.1 < 3 then
    rg.1.countP (fun l => decide (Nat.min l 3 = j.1 + 1))
  else
    let idx := j.1 - 3
    let gi := idx / 4 + 1
    let rem := idx % 4
    let l1 := rem / 2 + 1
    let l2 := rem % 2 + 1
    (adjRunGapTriples rg.1 rg.2).countP (fun t =>
      decide (Nat.min t.1 3 = gi ∧ Nat.min t.2.1 2 = l1 ∧ Nat.min t.2.2 2 = l2))

private theorem feat15VecFast32_eq {n : ℕ} (hn : n < 2 ^ 32) (j : Fin 15) :
    feat15VecFast32 n j = feat15Vec n j := by
  unfold feat15VecFast32 feat15Vec
  rw [runsAndGapsFuel_eq 32 n hn]

private theorem b09_step_eq (i : Fin 15) : syracuseStep (b09Seeds i) = b09Targets i := by
  have hodd : (b09Targets i) % 2 = 1 := by
    fin_cases i <;> decide
  have hfac : 3 * b09Seeds i + 1 = 2 ^ b09Vals i * b09Targets i := by
    fin_cases i <;> decide
  unfold syracuseStep
  rw [hfac]
  exact oddPart_two_pow_mul_odd (b09Vals i) (b09Targets i) hodd

private theorem b09_farkas_ortho (j : Fin 15) :
    (∑ i : Fin 15, (b09Weights i : ℤ) *
      ((feat15Vec (b09Targets i) j : ℤ) - (feat15Vec (b09Seeds i) j : ℤ))) = 0 := by
  have hfast : ∀ i : Fin 15,
      feat15Vec (b09Targets i) j = feat15VecFast32 (b09Targets i) j ∧
      feat15Vec (b09Seeds i) j = feat15VecFast32 (b09Seeds i) j := by
    intro i
    have ht : b09Targets i < 2 ^ 32 := by fin_cases i <;> decide
    have hs : b09Seeds i < 2 ^ 32 := by fin_cases i <;> decide
    exact ⟨(feat15VecFast32_eq ht j).symm, (feat15VecFast32_eq hs j).symm⟩
  have hsum_eq :
      (∑ i : Fin 15, (b09Weights i : ℤ) *
        ((feat15Vec (b09Targets i) j : ℤ) - (feat15Vec (b09Seeds i) j : ℤ))) =
      ∑ i : Fin 15, (b09Weights i : ℤ) *
        ((feat15VecFast32 (b09Targets i) j : ℤ) - (feat15VecFast32 (b09Seeds i) j : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(hfast i).1, (hfast i).2]
  rw [hsum_eq]
  fin_cases j <;> decide

private theorem b09_farkas_bitLen :
    (∑ i : Fin 15, (b09Weights i : ℤ) *
      ((bitLen (b09Targets i) : ℤ) - (bitLen (b09Seeds i) : ℤ))) = 551641 := by
  have hsum_eq :
      (∑ i : Fin 15, (b09Weights i : ℤ) *
        ((bitLen (b09Targets i) : ℤ) - (bitLen (b09Seeds i) : ℤ))) =
      ∑ i : Fin 15, (b09Weights i : ℤ) *
        ((bitLenFast64 (b09Targets i) : ℤ) - (bitLenFast64 (b09Seeds i) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [bitLenFast64_eq_bitLen, bitLenFast64_eq_bitLen]
  rw [hsum_eq]
  decide

/-- **Barrier `B-09a` (Universal `k = 1` 2-Body Run-Gap Farkas Barrier Above `2^27`):**
    for **every** run-length potential `ψ : ℕ → ℝ` and 2-body run-gap interaction kernel
    `K : ℕ → ℕ → ℕ → ℝ`, there exists an odd integer `n > 134,217,728` where `twoBodyRealPot ψ K`
    fails to strictly decrease in one Syracuse step. -/
theorem no_one_step_two_body_run_gap_lyapunov_above_134m
    (ψ : ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      twoBodyRealPot ψ K n ≤ twoBodyRealPot ψ K (syracuseStep n) := by
  by_contra h_all
  push Not at h_all
  have h_seeds_lt : ∀ i : Fin 15,
      twoBodyRealPot ψ K (b09Targets i) - twoBodyRealPot ψ K (b09Seeds i) < 0 := by
    intro i
    have hgt : 134217728 < b09Seeds i := by fin_cases i <;> decide
    have hodd : b09Seeds i % 2 = 1 := by fin_cases i <;> decide
    have hlt := h_all (b09Seeds i) hgt hodd
    rw [b09_step_eq i] at hlt
    linarith
  have h_weighted :
      ∑ i : Fin 15, (b09Weights i : ℝ) *
        (twoBodyRealPot ψ K (b09Targets i) - twoBodyRealPot ψ K (b09Seeds i)) < 0 := by
    have hlt0 :
        ∑ i : Fin 15, (b09Weights i : ℝ) *
          (twoBodyRealPot ψ K (b09Targets i) - twoBodyRealPot ψ K (b09Seeds i)) <
        ∑ _i : Fin 15, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        have hw : (0 : ℝ) ≤ (b09Weights i : ℝ) := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hw (le_of_lt (h_seeds_lt i))
      · refine ⟨0, Finset.mem_univ 0, ?_⟩
        have hw0 : (0 : ℝ) < (b09Weights 0 : ℝ) := by norm_num [b09Weights]
        exact mul_neg_of_pos_of_neg hw0 (h_seeds_lt 0)
    simpa using hlt0
  have h_expand :
      (∑ i : Fin 15, (b09Weights i : ℝ) *
        (twoBodyRealPot ψ K (b09Targets i) - twoBodyRealPot ψ K (b09Seeds i))) =
      (∑ i : Fin 15, (b09Weights i : ℝ) *
        ((bitLen (b09Targets i) : ℝ) - (bitLen (b09Seeds i) : ℝ))) +
      ∑ j : Fin 15, weightBasis15 ψ K j *
        (∑ i : Fin 15, (b09Weights i : ℝ) *
          ((feat15Vec (b09Targets i) j : ℝ) - (feat15Vec (b09Seeds i) j : ℝ))) := by
    have hpt : ∀ i : Fin 15,
        (b09Weights i : ℝ) * (twoBodyRealPot ψ K (b09Targets i) - twoBodyRealPot ψ K (b09Seeds i)) =
          (b09Weights i : ℝ) * ((bitLen (b09Targets i) : ℝ) - (bitLen (b09Seeds i) : ℝ)) +
            ∑ j : Fin 15, weightBasis15 ψ K j *
              ((b09Weights i : ℝ) * ((feat15Vec (b09Targets i) j : ℝ) - (feat15Vec (b09Seeds i) j : ℝ))) := by
      intro i
      rw [twoBodyRealPot_eq_sum_feat15 ψ K (b09Targets i),
        twoBodyRealPot_eq_sum_feat15 ψ K (b09Seeds i)]
      have hd :
          (bitLen (b09Targets i) : ℝ) + ∑ j, (feat15Vec (b09Targets i) j : ℝ) * weightBasis15 ψ K j -
            ((bitLen (b09Seeds i) : ℝ) + ∑ j, (feat15Vec (b09Seeds i) j : ℝ) * weightBasis15 ψ K j) =
            ((bitLen (b09Targets i) : ℝ) - (bitLen (b09Seeds i) : ℝ)) +
              ∑ j, ((feat15Vec (b09Targets i) j : ℝ) - (feat15Vec (b09Seeds i) j : ℝ)) *
                weightBasis15 ψ K j := by
        rw [show (bitLen (b09Targets i) : ℝ) + ∑ j, (feat15Vec (b09Targets i) j : ℝ) * weightBasis15 ψ K j -
              ((bitLen (b09Seeds i) : ℝ) + ∑ j, (feat15Vec (b09Seeds i) j : ℝ) * weightBasis15 ψ K j) =
              ((bitLen (b09Targets i) : ℝ) - (bitLen (b09Seeds i) : ℝ)) +
                ((∑ j, (feat15Vec (b09Targets i) j : ℝ) * weightBasis15 ψ K j) -
                  (∑ j, (feat15Vec (b09Seeds i) j : ℝ) * weightBasis15 ψ K j)) by ring]
        rw [← Finset.sum_sub_distrib]
        have hs : ∀ j,
            (feat15Vec (b09Targets i) j : ℝ) * weightBasis15 ψ K j -
              (feat15Vec (b09Seeds i) j : ℝ) * weightBasis15 ψ K j =
              ((feat15Vec (b09Targets i) j : ℝ) - (feat15Vec (b09Seeds i) j : ℝ)) *
                weightBasis15 ψ K j := by
          intro j; ring
        rw [Finset.sum_congr rfl (fun j _ => hs j)]
      rw [hd, mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
  have h_bl_real :
      (∑ i : Fin 15, (b09Weights i : ℝ) *
        ((bitLen (b09Targets i) : ℝ) - (bitLen (b09Seeds i) : ℝ))) = 551641 := by
    exact_mod_cast b09_farkas_bitLen
  have h_ortho_real : ∀ j : Fin 15,
      (∑ i : Fin 15, (b09Weights i : ℝ) *
        ((feat15Vec (b09Targets i) j : ℝ) - (feat15Vec (b09Seeds i) j : ℝ))) = 0 := by
    intro j
    exact_mod_cast b09_farkas_ortho j
  rw [h_expand, h_bl_real] at h_weighted
  simp only [h_ortho_real, mul_zero, Finset.sum_const_zero, add_zero] at h_weighted
  norm_num at h_weighted

/-- **Barrier `B-09b` (Arbitrary-Horizon Mersenne Rising Theorem Above `2^27`):**
    for **every** horizon bound `K_max ≥ 1`, there exists an odd integer `n > 134,217,728`
    (namely `n = 2 ^ (K_max + 28) - 1`) that strictly grows in BOTH numeric value and binary
    `bitLen` across all `1 ≤ k ≤ K_max` Syracuse steps. -/
theorem mersenne_rising_bitLen_all_steps_above_134m (K_max : ℕ) (hK : 1 ≤ K_max) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ K_max →
        n < iterSyracuse k n ∧ bitLen n < bitLen (iterSyracuse k n) := by
  let a := K_max + 28
  let n := 2 ^ a - 1
  have ha29 : 29 ≤ a := by omega
  have h2a_gt : 536870912 ≤ 2 ^ a := by
    have hsp : a = 29 + (a - 29) := by omega
    rw [hsp, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (a - 29) := Nat.one_le_pow (a - 29) 2 (by decide)
    have h229 : 2 ^ 29 = 536870912 := by decide
    nlinarith
  have hn_gt : 134217728 < n := by dsimp [n]; omega
  have h2a_ev : (2 ^ a) % 2 = 0 := by
    rw [show a = (a - 1) + 1 by omega, Nat.pow_succ']
    omega
  have hn_odd : n % 2 = 1 := by dsimp [n]; omega
  refine ⟨n, hn_gt, hn_odd, fun k hk1 hkK => ?_⟩
  have hke : k + 1 ≤ a := by dsimp [a]; omega
  have hrail := (iterSyracuse_two_pow_mul_sub_one_rail k a 1 (by decide) hke).1
  simp only [Nat.mul_one] at hrail
  rw [Nat.mul_comm (2 ^ (a - k)) (3 ^ k)] at hrail
  have hm_eq : iterSyracuse k n = 3 ^ k * 2 ^ (a - k) - 1 := by
    simpa [n] using hrail
  have h2k_lt_3k : 2 ^ k + 1 ≤ 3 ^ k := by
    clear hrail hm_eq
    induction k with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · decide
      · have ih' := ih hj
        rw [Nat.pow_succ 2 j, Nat.pow_succ 3 j]
        have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        omega
  have h2ak : 2 ≤ 2 ^ (a - k) := by
    have hsp : a - k = 1 + (a - k - 1) := by omega
    rw [hsp, Nat.pow_add, Nat.pow_one]
    have hp := Nat.one_le_pow (a - k - 1) 2 (by decide)
    omega
  have h_mul_ge : 2 ^ a + 2 ^ (a - k) ≤ 3 ^ k * 2 ^ (a - k) := by
    calc
      2 ^ a + 2 ^ (a - k) = 2 ^ k * 2 ^ (a - k) + 1 * 2 ^ (a - k) := by
          rw [← Nat.pow_add, show k + (a - k) = a by omega, Nat.one_mul]
      _ = (2 ^ k + 1) * 2 ^ (a - k) := by ring
      _ ≤ 3 ^ k * 2 ^ (a - k) := Nat.mul_le_mul_right _ h2k_lt_3k
  have hm_gt_2a : 2 ^ a < iterSyracuse k n := by
    rw [hm_eq]
    omega
  have hlt_n : n < iterSyracuse k n := by
    have : n < 2 ^ a := by dsimp [n]; omega
    exact Nat.lt_trans this hm_gt_2a
  have hbl_n_le : bitLen n ≤ a := by
    have hn_pos : 1 ≤ n := by omega
    have hlo := two_pow_bitLen_sub_one_le n hn_pos
    have hlt_pow : 2 ^ (bitLen n - 1) < 2 ^ a := by
      have : n < 2 ^ a := by dsimp [n]; omega
      omega
    have hexp : bitLen n - 1 < a := by
      by_contra hge
      have : a ≤ bitLen n - 1 := by omega
      have : 2 ^ a ≤ 2 ^ (bitLen n - 1) := Nat.pow_le_pow_right (by decide) this
      omega
    omega
  have hbl_m_gt : a < bitLen (iterSyracuse k n) := by
    have hm_lt := lt_two_pow_bitLen (iterSyracuse k n)
    have hpow_lt : 2 ^ a < 2 ^ bitLen (iterSyracuse k n) := Nat.lt_trans hm_gt_2a hm_lt
    by_contra hle
    have : bitLen (iterSyracuse k n) ≤ a := by omega
    have : 2 ^ bitLen (iterSyracuse k n) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) this
    omega
  exact ⟨hlt_n, lt_of_le_of_lt hbl_n_le hbl_m_gt⟩

/-- **Track B Control-Lyapunov Bridge:** re-exports the pure-kernel variable-horizon `1 ≤ k ≤ 8`
    2-body drop cover for every odd `n > 134,217,728` with `popcount n ≤ 6` inside `PerfectoidBridge`. -/
theorem twoBodyPot_controlLyapunov_on_popcount_le_six (n : ℕ)
    (hn : 134217728 < n) (hodd : n % 2 = 1) (hpop : popcount n ≤ 6) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ twoBodyPot (iterSyracuse k n) < twoBodyPot n :=
  odd_gt_134m_popcount_le_six_twoBody_drop n hn hodd hpop

/-- Explicit Non-Vacuity Witness for `twoBodyPot_controlLyapunov_on_popcount_le_six`
    (`n = 2^27 + 31 = 134,217,759`). -/
example : ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧ popcount n ≤ 6 ∧
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ twoBodyPot (iterSyracuse k n) < twoBodyPot n) :=
  ⟨134217759, by decide, by decide, by decide,
    twoBodyPot_controlLyapunov_on_popcount_le_six 134217759 (by decide) (by decide) (by decide)⟩

end
end PerfectoidBridge
