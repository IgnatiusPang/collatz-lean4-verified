import CollatzLean.SyracuseLagAutomaton

namespace CollatzLean

/-!
# Phase 32D: Reflected 9-Lag **`(35/6)`** Syracuse Credit Automaton (`SyracuseThirtyFiveSixthAutomaton`)

Upgrades Phase 31D (`SyracuseLagAutomaton.lean`: 7-lag `11/2 = 5.5` credits) to a
**reflected 9-lag `(35/6 = 5.8333...)` Syracuse credit-verification automaton** above `2^26 = 67,108,864`:

1. **Multi-Lag Credit Table (`creditLag35_6`):**
   tracks `(maxStep = 11)` credit transfers over lags `{1, 3, 5, 6, 7, 8, 9, 10, 11}` tailored to
   the target amortized threshold **`35/6 = 5.8333...`** bits per Syracuse odd step (surplus bound
   `∑_{k=1}^{11} creditLag35_6 k p + (1 if 10 ≤ p else 0) ≤ 6 * p - 35` for all `p ≥ 6`).
2. **Gap-Width-Aware Symbolic Splitting (`certifySyracuse35_6`):**
   propagates `remBits = 26` (`67,108,865 ≤ x < 2^(sumGaps + 1)` implies `26 ≤ sumGaps`) across
   cluster merges and even halvings using `splitOverlapRem` and `popFast64`.
3. **Unconditional Soundness & `(35/6)` Credit-Cover Certificate (`odd_ge_67m_syracuse_35_6_credit_cover`):**
   for EVERY odd `x ≥ 67,108,865`, proves in the pure Lean kernel (`by decide` on `q ∈ {2, 3, 4, 5}`,
   `need = 23, 17, 11, 5`):
   **`35 - 6 * popcount x ≤ sumSyracuseCredits35_6 x`**.
-/

private theorem popFast64_eq_popcount_32d (n : Nat) : popFast64 n = popcount n :=
  popFast64_eq_popcount n

private theorem isDisjoint_of_splitOverlapRem_none_32d :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat),
      splitOverlapRem c0 rest = none → isDisjoint c0 rest = true
  | [], _, _ => rfl
  | (gmin, c1) :: rs, c0, hsp => by
    dsimp [splitOverlapRem] at hsp
    split at hsp
    · rename_i hlt
      cases hsub : splitOverlapRem c1 rs with
      | some _ => rw [hsub] at hsp; cases hsp
      | none =>
        have ih := isDisjoint_of_splitOverlapRem_none_32d rs c1 hsub
        simp [isDisjoint, hlt, ih]
    · cases hsp

private theorem pow_le_pow_32d {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (b - a) := one_le_pow_pos 2 _ (by decide)
  exact Nat.le_mul_of_pos_right (2 ^ a) hpos

private theorem disjoint_popcount64_eq_32d :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjoint c0 rest = true →
      ValidGaps rest gs →
      popcount (evalClusters c0 rest gs) = sumClusterPop64 c0 rest
  | [], c0, [], _, _ => by
    simp [evalClusters, sumClusterPop64, popFast64_eq_popcount_32d]
  | [], _, _ :: _, _, hv => by cases hv
  | _ :: _, _, [], _, hv => by cases hv
  | (gmin, c1) :: rs, c0, g :: gs', hdisj, hv => by
    obtain ⟨_, hle, hv_rs⟩ := hv
    simp only [isDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hdisj
    have hc0_lt : c0 < 2 ^ g := Nat.lt_of_lt_of_le hdisj.1 (pow_le_pow_32d hle)
    have ih := disjoint_popcount64_eq_32d rs c1 gs' hdisj.2 hv_rs
    simp only [evalClusters, sumClusterPop64]
    rw [Nat.add_comm c0 (2 ^ g * evalClusters c1 rs gs'),
        popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_lt,
        ih, popFast64_eq_popcount_32d, Nat.add_comm]

private def mergeDrop32d (gmin : Nat) : List (Nat × Nat) → Nat
  | [] => gmin
  | _ :: _ => 0

private theorem evalClusters_merge_head_32d (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
    (gs' : List Nat) (hv : ValidGaps rs gs') :
    ∃ gsA, ValidGaps (bumpHeadGap gmin rs) gsA ∧
      sumGaps (gmin :: gs') = sumGaps gsA + mergeDrop32d gmin rs ∧
      evalClusters c0 ((gmin, c1) :: rs) (gmin :: gs') =
        evalClusters (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) gsA := by
  cases rs with
  | nil =>
    cases gs' with
    | nil =>
      refine ⟨[], trivial, ?_, ?_⟩
      · simp [sumGaps, mergeDrop32d]
      · simp [bumpHeadGap, evalClusters]
    | cons _ _ => cases hv
  | cons p2 rs2 =>
    rcases p2 with ⟨gmin2, c2⟩
    cases gs' with
    | nil => cases hv
    | cons g2 gs2 =>
      obtain ⟨hg2_pos, hg2_le, hv2⟩ := hv
      refine ⟨(gmin + g2) :: gs2, ⟨by omega, by omega, hv2⟩, ?_, ?_⟩
      · simp only [sumGaps, mergeDrop32d]
        omega
      · simp only [bumpHeadGap, evalClusters, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ gmin) (2 ^ g2) (evalClusters c2 rs2 gs2),
            Nat.mul_add (2 ^ gmin) c1 (2 ^ g2 * evalClusters c2 rs2 gs2),
            ← Nat.add_assoc]

private theorem splitOverlapRem_sound_32d :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat)
      (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat)),
      splitOverlapRem c0 rest = some ((cA, rsA, dropA), (cB, rsB)) →
      ValidGaps rest gs →
      (∃ gsA, ValidGaps rsA gsA ∧ sumGaps gs = sumGaps gsA + dropA ∧
        evalClusters c0 rest gs = evalClusters cA rsA gsA) ∨
      (∃ gsB, ValidGaps rsB gsB ∧ sumGaps gs = sumGaps gsB ∧
        evalClusters c0 rest gs = evalClusters cB rsB gsB) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs cA rsA dropA cB rsB hs _
    cases hs
  | cons p rs ih =>
    intro c0 gs cA rsA dropA cB rsB hs hv
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨hg_pos, hg_le, hv_rs⟩ := hv
      dsimp only [splitOverlapRem] at hs
      by_cases hc0 : c0 < 2 ^ gmin
      · simp only [hc0, ↓reduceIte] at hs
        cases hsub : splitOverlapRem c1 rs with
        | none => rw [hsub] at hs; cases hs
        | some pair =>
          rcases pair with ⟨⟨c1A, rs1A, drop1A⟩, ⟨c1B, rs1B⟩⟩
          rw [hsub] at hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
          rcases ih c1 gs' c1A rs1A drop1A c1B rs1B hsub hv_rs with
            ⟨gsA, hvA, hgapA, heqA⟩ | ⟨gsB, hvB, hgapB, heqB⟩
          · refine Or.inl ⟨g :: gsA, ⟨hg_pos, hg_le, hvA⟩, ?_, ?_⟩
            · simp only [sumGaps]
              omega
            · simp only [evalClusters, heqA]
          · refine Or.inr ⟨g :: gsB, ⟨hg_pos, hg_le, hvB⟩, ?_, ?_⟩
            · simp only [sumGaps, hgapB]
            · simp only [evalClusters, heqB]
      · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
        rcases Nat.lt_or_ge gmin g with hgt | hle
        · exact Or.inr ⟨g :: gs', ⟨by omega, by omega, hv_rs⟩, rfl, rfl⟩
        · have hgeq : g = gmin := by omega
          obtain ⟨gsA, hvA, hgapA, heqA⟩ := evalClusters_merge_head_32d c0 gmin c1 rs gs' hv_rs
          rw [hgeq]
          exact Or.inl ⟨gsA, hvA, hgapA, heqA⟩

private theorem evalClusters_mul3_32d :
    ∀ (rs : List (Nat × Nat)) (c : Nat) (gs : List Nat),
      ValidGaps rs gs →
      ValidGaps (mul3Clusters rs) gs ∧
      3 * evalClusters c rs gs = evalClusters (3 * c) (mul3Clusters rs) gs
  | [], c, [], _ => ⟨trivial, rfl⟩
  | [], _, _ :: _, hv => by cases hv
  | _ :: _, _, [], hv => by cases hv
  | (gmin, c1) :: rs, c, g :: gs', hv => by
    obtain ⟨hpos, hle, hv_rs⟩ := hv
    obtain ⟨ih_v, ih_eq⟩ := evalClusters_mul3_32d rs c1 gs' hv_rs
    refine ⟨⟨hpos, hle, ih_v⟩, ?_⟩
    simp only [mul3Clusters, evalClusters]
    rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g), ih_eq]

private theorem evalClusters_odd_step_32d (c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat)
    (_hc0_odd : c0 % 2 = 1) (hv : ValidGaps rest gs) :
    ValidGaps (mul3Clusters rest) gs ∧
    3 * evalClusters c0 rest gs + 1 = evalClusters (3 * c0 + 1) (mul3Clusters rest) gs := by
  cases rest with
  | nil =>
    cases gs with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => cases hv
  | cons p rs =>
    rcases p with ⟨gmin1, c1⟩
    cases gs with
    | nil => cases hv
    | cons g1 gs' =>
      obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
      obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_32d rs c1 gs' hv_rs
      refine ⟨⟨hg1_pos, hg1_le, h3_v⟩, ?_⟩
      simp only [evalClusters, mul3Clusters]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g1), h3_eq]
      omega

private theorem evalClusters_even_halve_32d (c0 gmin1 c1 : Nat) (rs : List (Nat × Nat))
    (g1 : Nat) (gs' : List Nat) (hc0_ev : c0 % 2 = 0) (hg1 : 1 ≤ g1) :
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 0 ∧
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) / 2 =
      c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
  have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hq :
      evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') =
        c0 + 2 * (2 ^ (g1 - 1) * evalClusters c1 rs gs') := by
    simp only [evalClusters]
    rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
  rw [hq]
  constructor <;> omega

private theorem evalClusters_odd_of_c0_odd_32d (c0 : Nat) (rest : List (Nat × Nat))
    (gs : List Nat) (hc0 : c0 % 2 = 1) (hv : ValidGaps rest gs) :
    (evalClusters c0 rest gs) % 2 = 1 := by
  cases rest with
  | nil =>
    cases gs with
    | nil => simpa [evalClusters] using hc0
    | cons _ _ => cases hv
  | cons p rs =>
    rcases p with ⟨gmin1, c1⟩
    cases gs with
    | nil => cases hv
    | cons g1 gs' =>
      obtain ⟨hg1_pos, _, _⟩ := hv
      have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      simp only [evalClusters]
      rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
      omega

private theorem oddPart_half_of_even_32d (m : Nat) (hm : 1 ≤ m) (hev : m % 2 = 0) :
    oddPart (m / 2) = oddPart m := by
  have h : oddPart m = oddPart (m / 2) := by
    rw [oddPart]
    split
    · rfl
    · omega
  exact h.symm

private theorem oddPart_of_odd_32d (m : Nat) (hodd : m % 2 = 1) :
    oddPart m = m := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_zero_eq_zero_32d : oddPart 0 = 0 := by
  rw [oddPart]
  split <;> omega

/-- Exact 9-lag multi-step credit transfer table for threshold `35/6` (`maxStep = 11`,
    lags `{1, 3, 5, 6, 7, 8, 9, 10, 11}`, Hamming weights capped at `pCap = 16`). -/
def creditLag35_6 (k p0 : Nat) : Nat :=
  let p := if 16 ≤ p0 then 16 else p0
  match k with
  | 1 => if p == 7 then 4 else 0
  | 3 => if p == 8 then 3 else if p == 9 then 5 else if p == 11 then 3 else if p == 12 then 1 else if p == 13 then 1 else if p == 15 then 4 else 0
  | 5 => if p == 7 then 2 else if p == 8 then 5 else if p == 9 then 3 else if p == 10 then 3 else if p == 11 then 5 else if p == 12 then 1 else if p == 13 then 12 else if p == 14 then 5 else if p == 15 then 5 else if p == 16 then 5 else 0
  | 6 => if p == 9 then 6 else if p == 10 then 6 else if p == 11 then 1 else if p == 12 then 4 else if p == 13 then 3 else if p == 15 then 4 else if p == 16 then 1 else 0
  | 7 => if p == 9 then 1 else if p == 10 then 5 else if p == 11 then 2 else if p == 12 then 8 else if p == 15 then 1 else 0
  | 8 => if p == 10 then 3 else if p == 11 then 3 else if p == 12 then 2 else if p == 14 then 1 else if p == 15 then 5 else if p == 16 then 3 else 0
  | 9 => if p == 9 then 3 else if p == 10 then 3 else if p == 11 then 1 else if p == 13 then 5 else if p == 14 then 7 else if p == 15 then 2 else 0
  | 10 => if p == 8 then 3 else if p == 11 then 4 else if p == 14 then 8 else if p == 15 then 1 else if p == 16 then 9 else 0
  | 11 => if p == 11 then 9 else if p == 12 then 16 else if p == 13 then 17 else if p == 14 then 23 else if p == 15 then 17 else if p == 16 then 17 else 0
  | _ => 0

/-- Accumulated 9-lag backward credits collected from `syr^1 z0 ... syr^(k-1) z0`. -/
def creditsBefore35_6 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, z0 =>
      creditsBefore35_6 k z0 + (if k == 0 then 0 else creditLag35_6 k (popcount (iterSyracuse k z0)))

/-- Total 9-lag `(35/6)` Syracuse credits transferred into vertex `z0` over steps `1..11`. -/
def sumSyracuseCredits35_6 (z0 : Nat) : Nat :=
  creditsBefore35_6 12 z0

private theorem creditsBefore35_6_mono_32d {a b : Nat} (z0 : Nat) (h : a ≤ b) :
    creditsBefore35_6 a z0 ≤ creditsBefore35_6 b z0 := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp]
  induction (b - a) with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.add_succ]
    simp only [creditsBefore35_6]
    omega

/-- Reflected Symbolic 9-Lag `(35/6)` Syracuse Credit Automaton. -/
def certifySyracuse35_6 : Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, need, acc, _, _, _, _ => decide (need ≤ acc)
  | fuel + 1, need, acc, step, remBits, c0, rest =>
    if need ≤ acc then true
    else
      match rest with
      | [] =>
        if 1 ≤ remBits then true
        else if c0 % 2 == 0 then
          if c0 == 0 then false else certifySyracuse35_6 fuel need acc step 0 (c0 / 2) []
        else
          let p := popFast64 c0
          let acc' := if step == 0 then acc else acc + creditLag35_6 step p
          if need ≤ acc' then true
          else if 11 ≤ step then false
          else certifySyracuse35_6 fuel need acc' (step + 1) 0 (3 * c0 + 1) []
      | (gmin1, c1) :: rs =>
        match splitOverlapRem c0 ((gmin1, c1) :: rs) with
        | some ((cA, rsA, dropA), (cB, rsB)) =>
          certifySyracuse35_6 fuel need acc step (remBits - dropA) cA rsA &&
          certifySyracuse35_6 fuel need acc step remBits cB rsB
        | none =>
          if c0 % 2 == 0 then
            if 2 ≤ gmin1 then
              certifySyracuse35_6 fuel need acc step (remBits - 1) (c0 / 2) ((gmin1 - 1, c1) :: rs)
            else
              certifySyracuse35_6 fuel need acc step (remBits - 1) (c0 / 2 + c1) rs &&
              certifySyracuse35_6 fuel need acc step (remBits - 1) (c0 / 2) ((1, c1) :: rs)
          else
            let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
            let acc' := if step == 0 then acc else acc + creditLag35_6 step curPop
            if need ≤ acc' then true
            else if 11 ≤ step then false
            else certifySyracuse35_6 fuel need acc' (step + 1) remBits (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs))

/-- Soundness of the Reflected 9-Lag `(35/6)` Syracuse Credit Automaton:
    every configuration certified by `certifySyracuse35_6` forces `need ≤ sumSyracuseCredits35_6 z0`
    whenever `ValidGaps rest gs`, `remBits ≤ sumGaps gs`, and
    `oddPart (evalClusters c0 rest gs) = iterSyracuse step z0`. -/
theorem certifySyracuse35_6_sound :
    ∀ (fuel need acc step remBits c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat) (z0 : Nat),
      certifySyracuse35_6 fuel need acc step remBits c0 rest = true →
      z0 % 2 = 1 →
      ValidGaps rest gs →
      remBits ≤ sumGaps gs →
      oddPart (evalClusters c0 rest gs) = iterSyracuse step z0 →
      step ≤ 11 →
      acc ≤ creditsBefore35_6 step z0 →
      need ≤ sumSyracuseCredits35_6 z0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro need acc step _ _ _ _ z0 hcert _ _ _ _ hstep hacc
    simp only [certifySyracuse35_6, decide_eq_true_eq] at hcert
    exact Nat.le_trans hcert (Nat.le_trans hacc (creditsBefore35_6_mono_32d z0 (by omega : step ≤ 12)))
  | succ fuel ih =>
    intro need acc step remBits c0 rest gs z0 hcert hz0_odd hv hrem hoddPart hstep hacc
    have hiter_odd : (iterSyracuse step z0) % 2 = 1 := iterSyracuse_odd step z0 hz0_odd
    have hm_pos : 1 ≤ evalClusters c0 rest gs := by
      rcases Nat.eq_zero_or_pos (evalClusters c0 rest gs) with h0 | hpos
      · rw [h0, oddPart_zero_eq_zero_32d] at hoddPart
        rw [← hoddPart] at hiter_odd
        omega
      · exact hpos
    unfold certifySyracuse35_6 at hcert
    by_cases hneed : need ≤ acc
    · exact Nat.le_trans hneed (Nat.le_trans hacc (creditsBefore35_6_mono_32d z0 (by omega : step ≤ 12)))
    · simp only [hneed, ↓reduceIte] at hcert
      cases rest with
      | nil =>
        cases gs with
        | cons _ _ => cases hv
        | nil =>
          dsimp only at hcert
          by_cases hrem1 : 1 ≤ remBits
          · simp only [sumGaps] at hrem
            omega
          · simp only [hrem1, ↓reduceIte] at hcert
            rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
            · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
              have hc0_ne : (c0 == 0) = false := by
                have hm_eq : evalClusters c0 [] [] = c0 := rfl
                rw [hm_eq] at hm_pos
                exact beq_false_of_ne (by omega)
              simp only [hbeq, ↓reduceIte, hc0_ne, Bool.false_eq_true] at hcert
              have hhalf : oddPart (evalClusters (c0 / 2) [] []) = iterSyracuse step z0 := by
                change oddPart (c0 / 2) = iterSyracuse step z0
                rw [oddPart_half_of_even_32d c0 hm_pos hc0_ev]
                exact hoddPart
              exact ih need acc step 0 (c0 / 2) [] [] z0 hcert hz0_odd trivial (by omega)
                hhalf hstep hacc
            · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              have hev_eq : evalClusters c0 [] [] = c0 := rfl
              rw [hev_eq, oddPart_of_odd_32d c0 hc0_odd] at hoddPart
              have hpop_eq : popFast64 c0 = popcount (iterSyracuse step z0) := by
                rw [popFast64_eq_popcount_32d, hoddPart]
              have hacc' :
                  (if step == 0 then acc else acc + creditLag35_6 step (popFast64 c0)) ≤
                    creditsBefore35_6 (step + 1) z0 := by
                rw [hpop_eq]
                cases step with
                | zero =>
                  change acc ≤ creditsBefore35_6 0 z0 + 0
                  rw [Nat.add_zero]
                  exact hacc
                | succ s =>
                  change acc + creditLag35_6 (s + 1) (popcount (iterSyracuse (s + 1) z0)) ≤
                    creditsBefore35_6 (s + 1) z0 + creditLag35_6 (s + 1) (popcount (iterSyracuse (s + 1) z0))
                  omega
              by_cases hdone : need ≤ (if step == 0 then acc else acc + creditLag35_6 step (popFast64 c0))
              · exact Nat.le_trans hdone
                  (Nat.le_trans hacc' (creditsBefore35_6_mono_32d z0 (by omega : step + 1 ≤ 12)))
              · simp only [hdone, ↓reduceIte] at hcert
                by_cases h11 : 11 ≤ step
                · simp only [h11, ↓reduceIte] at hcert
                  cases hcert
                · simp only [h11, ↓reduceIte] at hcert
                  have hnext : oddPart (evalClusters (3 * c0 + 1) [] []) = iterSyracuse (step + 1) z0 := by
                    change oddPart (3 * c0 + 1) = iterSyracuse (step + 1) z0
                    rw [hoddPart, iterSyracuse_add step 1 z0]
                    rfl
                  exact ih need (if step == 0 then acc else acc + creditLag35_6 step (popFast64 c0))
                    (step + 1) 0 (3 * c0 + 1) [] [] z0 hcert hz0_odd trivial
                    (by omega) hnext (by omega) hacc'
      | cons p rs =>
        rcases p with ⟨gmin1, c1⟩
        dsimp only at hcert
        cases hsp : splitOverlapRem c0 ((gmin1, c1) :: rs) with
        | some pair =>
          rcases pair with ⟨⟨cA, rsA, dropA⟩, ⟨cB, rsB⟩⟩
          simp only [hsp, Bool.and_eq_true] at hcert
          rcases splitOverlapRem_sound_32d ((gmin1, c1) :: rs) c0 gs cA rsA dropA cB rsB hsp hv with
            ⟨gsA, hvA, hgapA, heqA⟩ | ⟨gsB, hvB, hgapB, heqB⟩
          · rw [heqA] at hoddPart
            exact ih need acc step (remBits - dropA) cA rsA gsA z0 hcert.1 hz0_odd hvA
              (by omega) hoddPart hstep hacc
          · rw [heqB] at hoddPart
            exact ih need acc step remBits cB rsB gsB z0 hcert.2 hz0_odd hvB
              (by omega) hoddPart hstep hacc
        | none =>
          simp only [hsp] at hcert
          have hdisj : isDisjoint c0 ((gmin1, c1) :: rs) = true :=
            isDisjoint_of_splitOverlapRem_none_32d ((gmin1, c1) :: rs) c0 hsp
          cases gs with
          | nil => cases hv
          | cons g1 gs' =>
            obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
            rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
            · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
              simp only [hbeq, ↓reduceIte] at hcert
              obtain ⟨hev_tot, hhalf_tot⟩ :=
                evalClusters_even_halve_32d c0 gmin1 c1 rs g1 gs' hc0_ev (by omega)
              have hhalf_odd :
                  oddPart (c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs') =
                    iterSyracuse step z0 := by
                rw [← hhalf_tot, oddPart_half_of_even_32d _ hm_pos hev_tot]
                exact hoddPart
              by_cases hg2 : 2 ≤ gmin1
              · simp only [hg2, ↓reduceIte] at hcert
                have hv_next : ValidGaps ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') :=
                  ⟨by omega, by omega, hv_rs⟩
                have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
                  simp only [sumGaps] at hrem ⊢
                  omega
                exact ih need acc step (remBits - 1) (c0 / 2) ((gmin1 - 1, c1) :: rs)
                  ((g1 - 1) :: gs') z0 hcert hz0_odd hv_next hrem_next hhalf_odd hstep hacc
              · simp only [hg2, ↓reduceIte, Bool.and_eq_true] at hcert
                rcases Nat.lt_or_ge g1 2 with hg1_lt | hg1_ge2
                · have hg1_eq : g1 = 1 := by omega
                  have hsub0 : g1 - 1 = 0 := by omega
                  have hnext_ev :
                      evalClusters (c0 / 2 + c1) rs gs' =
                        c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
                    rw [hsub0, Nat.pow_zero, Nat.one_mul]
                    cases rs with
                    | nil =>
                      cases gs' with
                      | nil => rfl
                      | cons _ _ => cases hv_rs
                    | cons p2 rs2 =>
                      cases gs' with
                      | nil => cases hv_rs
                      | cons g2 gs2 =>
                        simp only [evalClusters]
                        omega
                  have hrem_next : remBits - 1 ≤ sumGaps gs' := by
                    simp only [sumGaps, hg1_eq] at hrem
                    omega
                  rw [← hnext_ev] at hhalf_odd
                  exact ih need acc step (remBits - 1) (c0 / 2 + c1) rs gs' z0 hcert.1 hz0_odd
                    hv_rs hrem_next hhalf_odd hstep hacc
                · have hv_next : ValidGaps ((1, c1) :: rs) ((g1 - 1) :: gs') :=
                    ⟨by omega, by omega, hv_rs⟩
                  have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
                    simp only [sumGaps] at hrem ⊢
                    omega
                  exact ih need acc step (remBits - 1) (c0 / 2) ((1, c1) :: rs) ((g1 - 1) :: gs')
                    z0 hcert.2 hz0_odd hv_next hrem_next hhalf_odd hstep hacc
            · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              have hev_odd :
                  (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 1 :=
                evalClusters_odd_of_c0_odd_32d c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                  ⟨hg1_pos, hg1_le, hv_rs⟩
              have hev_eq :
                  evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') = iterSyracuse step z0 := by
                rw [← oddPart_of_odd_32d _ hev_odd]
                exact hoddPart
              have hpop_eq :
                  sumClusterPop64 c0 ((gmin1, c1) :: rs) =
                    popcount (iterSyracuse step z0) := by
                rw [← hev_eq]
                exact (disjoint_popcount64_eq_32d ((gmin1, c1) :: rs) c0 (g1 :: gs') hdisj
                  ⟨hg1_pos, hg1_le, hv_rs⟩).symm
              have hacc' :
                  (if step == 0 then acc else
                    acc + creditLag35_6 step (sumClusterPop64 c0 ((gmin1, c1) :: rs))) ≤
                    creditsBefore35_6 (step + 1) z0 := by
                rw [hpop_eq]
                cases step with
                | zero =>
                  change acc ≤ creditsBefore35_6 0 z0 + 0
                  rw [Nat.add_zero]
                  exact hacc
                | succ s =>
                  change acc + creditLag35_6 (s + 1) (popcount (iterSyracuse (s + 1) z0)) ≤
                    creditsBefore35_6 (s + 1) z0 + creditLag35_6 (s + 1) (popcount (iterSyracuse (s + 1) z0))
                  omega
              by_cases hdone : need ≤
                  (if step == 0 then acc else
                    acc + creditLag35_6 step (sumClusterPop64 c0 ((gmin1, c1) :: rs)))
              · exact Nat.le_trans hdone
                  (Nat.le_trans hacc' (creditsBefore35_6_mono_32d z0 (by omega : step + 1 ≤ 12)))
              · simp only [hdone, ↓reduceIte] at hcert
                by_cases h11 : 11 ≤ step
                · simp only [h11, ↓reduceIte] at hcert
                  cases hcert
                · simp only [h11, ↓reduceIte] at hcert
                  obtain ⟨hv_next, hstep_eq⟩ :=
                    evalClusters_odd_step_32d c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                      ⟨hg1_pos, hg1_le, hv_rs⟩
                  have hoddPart' :
                      oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                        (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                    rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                    rfl
                  exact ih need
                    (if step == 0 then acc else
                      acc + creditLag35_6 step (sumClusterPop64 c0 ((gmin1, c1) :: rs)))
                    (step + 1) remBits (3 * c0 + 1)
                    (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') z0 hcert hz0_odd hv_next
                    hrem hoddPart' (by omega) hacc'

private theorem evalClusters_unit_lt_two_pow_succ_32d :
    ∀ (k : Nat) (gs : List Nat),
      ValidGaps (List.replicate k (1, 1)) gs →
      evalClusters 1 (List.replicate k (1, 1)) gs < 2 ^ (sumGaps gs + 1)
  | 0, [], _ => by simp [evalClusters, sumGaps]
  | 0, _ :: _, hv => by cases hv
  | _ + 1, [], hv => by cases hv
  | k + 1, g :: gs', hv => by
    obtain ⟨hg1, _, hv'⟩ := hv
    have ih := evalClusters_unit_lt_two_pow_succ_32d k gs' hv'
    have h2g : 2 ≤ 2 ^ g := by
      have hg_sp : g = 1 + (g - 1) := by omega
      rw [hg_sp, Nat.pow_add, Nat.pow_one]
      have hpos : 1 ≤ 2 ^ (g - 1) := one_le_pow_pos 2 _ (by decide)
      omega
    have hmul : 2 ^ g * (evalClusters 1 (List.replicate k (1, 1)) gs' + 1) ≤
        2 ^ g * 2 ^ (sumGaps gs' + 1) :=
      Nat.mul_le_mul_left (2 ^ g) ih
    have hexp : 2 ^ g * 2 ^ (sumGaps gs' + 1) = 2 ^ (sumGaps (g :: gs') + 1) := by
      rw [← Nat.pow_add]
      simp only [sumGaps, Nat.add_assoc]
    simp only [List.replicate_succ, evalClusters]
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [hexp] at hmul
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
private theorem syr35_6_q2_cert_32d :
    certifySyracuse35_6 200 23 0 0 26 1 [(1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
private theorem syr35_6_q3_cert_32d :
    certifySyracuse35_6 200 17 0 0 26 1 [(1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
private theorem syr35_6_q4_cert_32d :
    certifySyracuse35_6 200 11 0 0 26 1 [(1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
private theorem syr35_6_q5_cert_32d :
    certifySyracuse35_6 200 5 0 0 26 1 [(1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

/-- Universal `(35/6)` Credit-Cover Certificate Above `2^26 = 67,108,864`:
    for **every** odd `x ≥ 67,108,865`, the 9-lag future credit sum collected across steps `1..11`
    covers `x`'s deficit against `35/6`:
    **`35 - 6 * popcount x ≤ sumSyracuseCredits35_6 x`**. -/
theorem odd_ge_67m_syracuse_35_6_credit_cover (x : Nat) (hx_odd : x % 2 = 1) (hx67 : 67108865 ≤ x) :
    35 - 6 * popcount x ≤ sumSyracuseCredits35_6 x := by
  rcases Nat.lt_or_ge (popcount x) 6 with hlt6 | h6
  · have hge2 : 2 ≤ popcount x := by
      rcases Nat.eq_zero_or_pos (x / 2) with h0 | _
      · omega
      · have hp_nz : popcount (x / 2) ≠ 0 := by
          intro hz
          have := (popcount_eq_zero_iff (x / 2)).mp hz
          omega
        rw [popcount_step x (by omega), hx_odd]
        omega
    have run_cert : ∀ (k need : Nat),
        popcount x = k + 1 →
        certifySyracuse35_6 200 need 0 0 26 1 (List.replicate k (1, 1)) = true →
        need ≤ sumSyracuseCredits35_6 x := by
      intro k need hpk hcert
      obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp k x hx_odd hpk
      have hlt_pow := evalClusters_unit_lt_two_pow_succ_32d k gs hv
      rw [← heq] at hlt_pow
      have hpow26 : 2 ^ 26 < 2 ^ (sumGaps gs + 1) := by
        have h26 : 2 ^ 26 = 67108864 := by decide
        omega
      have hrem26 : 26 ≤ sumGaps gs := by
        rcases Nat.lt_or_ge (sumGaps gs) 26 with hbad | hok
        · have hle_exp : sumGaps gs + 1 ≤ 26 := hbad
          have hpow_le := pow_le_pow_32d hle_exp
          omega
        · exact hok
      have hodd_ev : oddPart (evalClusters 1 (List.replicate k (1, 1)) gs) = iterSyracuse 0 x := by
        rw [← heq]
        exact oddPart_of_odd_32d x hx_odd
      exact certifySyracuse35_6_sound 200 need 0 0 26 1 (List.replicate k (1, 1)) gs x
        hcert hx_odd hv hrem26 hodd_ev (by omega) (Nat.le_refl 0)
    rcases (show popcount x = 2 ∨ popcount x = 3 ∨ popcount x = 4 ∨ popcount x = 5 by omega) with
      hp | hp | hp | hp
    · rw [hp]
      exact run_cert 1 23 hp syr35_6_q2_cert_32d
    · rw [hp]
      exact run_cert 2 17 hp syr35_6_q3_cert_32d
    · rw [hp]
      exact run_cert 3 11 hp syr35_6_q4_cert_32d
    · rw [hp]
      exact run_cert 4 5 hp syr35_6_q5_cert_32d
  · have hzero : 35 - 6 * popcount x = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _

end CollatzLean
