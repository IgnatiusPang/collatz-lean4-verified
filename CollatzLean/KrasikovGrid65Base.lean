namespace CollatzLean

/-!
## References & Attribution
- Mathematical method: I. Krasikov and J. C. Lagarias, "Bounds for the 3x+1 problem using
  difference inequalities", *Acta Arithmetica* 109 (2003), 237–258 (`krasikov-lagarias2003`).
- Lean 4 LP-certificate inspiration (`Grid50` / `Krasikov50`, exponent `0.8676`):
  M. Sharpe, `msharpe248/collatz`, licensed under the MIT License (`sharpe-collatz`).
  Independent clean-room Lean 4 formalization adapted to `CollatzLean.reachesOneCount`.
-/

/-- Ternary tree storing `54`-slot (`UInt16`-packed, `864`-bit `Nat`) blocks at leaves. -/
inductive T3 where
  | leaf (w : Nat)
  | node (t0 t1 t2 : T3)

/-- Base-3 path lookup into a ternary `T3` tree. -/
def lookup7 (t : T3) (b : Nat) : Nat :=
  match t with
  | .leaf w => w
  | .node t0 t1 t2 =>
    let r := b % 3
    let q := b / 3
    if r == 0 then lookup7 t0 q
    else if r == 1 then lookup7 t1 q
    else lookup7 t2 q

/-- Extract `k`-th `16`-bit weight slot from an `864`-bit packed block word. -/
def getSlot (w k : Nat) : Nat :=
  (w >>> (16 * k)) &&& 0xFFFF

/-- Extract slot `off ∈ [0, 108)` across two consecutive `54`-slot blocks `(w0, w1)`. -/
def getSlot2 (w0 w1 off : Nat) : Nat :=
  if off < 54 then getSlot w0 off else getSlot w1 (off - 54)

/-- Global block word lookup across the three depth-7 subtrees (`2187` blocks each). -/
def getGlobalBlk (t0 t1 t2 : T3) (gb : Nat) : Nat :=
  if gb < 2187 then lookup7 t0 gb
  else if gb < 4374 then lookup7 t1 (gb - 2187)
  else lookup7 t2 (gb - 4374)

/-- Canonical `UInt16` certificate weight lookup at unit index `idx ∈ [0, 354294)`. -/
def getW3 (t0 t1 t2 : T3) (idx : Nat) : Nat :=
  getSlot (getGlobalBlk t0 t1 t2 (idx / 54)) (idx % 54)

theorem getSlot2_eq_getW3 (t0 t1 t2 : T3) (gb off : Nat) (hoff : off < 108) :
    getSlot2 (getGlobalBlk t0 t1 t2 gb) (getGlobalBlk t0 t1 t2 (gb + 1)) off =
      getW3 t0 t1 t2 (54 * gb + off) := by
  unfold getSlot2 getW3
  by_cases h54 : off < 54
  · have hdiv : (54 * gb + off) / 54 = gb := by omega
    have hmod : (54 * gb + off) % 54 = off := by omega
    simp only [h54, ↓reduceIte, hdiv, hmod]
  · have hdiv : (54 * gb + off) / 54 = gb + 1 := by omega
    have hmod : (54 * gb + off) % 54 = off - 54 := by omega
    simp only [h54, ↓reduceIte, hdiv, hmod]

theorem getSlot2_lookup7_t0_eq_getW3 (t0 t1 t2 : T3) (fb off : Nat)
    (hfb : fb < 2186) (hoff : off < 108) :
    getSlot2 (lookup7 t0 fb) (lookup7 t0 (fb + 1)) off =
      getW3 t0 t1 t2 (54 * fb + off) := by
  have hb0 : getGlobalBlk t0 t1 t2 fb = lookup7 t0 fb := by
    unfold getGlobalBlk
    have h0 : fb < 2187 := by omega
    simp only [h0, ↓reduceIte]
  have hb1 : getGlobalBlk t0 t1 t2 (fb + 1) = lookup7 t0 (fb + 1) := by
    unfold getGlobalBlk
    have h1 : fb + 1 < 2187 := by omega
    simp only [h1, ↓reduceIte]
  rw [← hb0, ← hb1]
  exact getSlot2_eq_getW3 t0 t1 t2 fb off hoff

theorem getSlot2_lookup7_t1_eq_getW3 (t0 t1 t2 : T3) (fb off : Nat)
    (hfb : fb < 2186) (hoff : off < 108) :
    getSlot2 (lookup7 t1 fb) (lookup7 t1 (fb + 1)) off =
      getW3 t0 t1 t2 (118098 + 54 * fb + off) := by
  have hb0 : getGlobalBlk t0 t1 t2 (2187 + fb) = lookup7 t1 fb := by
    unfold getGlobalBlk
    have h0 : ¬ 2187 + fb < 2187 := by omega
    have h1 : 2187 + fb < 4374 := by omega
    simp only [h0, ↓reduceIte, h1]
    have hs : 2187 + fb - 2187 = fb := by omega
    rw [hs]
  have hb1 : getGlobalBlk t0 t1 t2 (2187 + fb + 1) = lookup7 t1 (fb + 1) := by
    unfold getGlobalBlk
    have h0 : ¬ 2187 + fb + 1 < 2187 := by omega
    have h1 : 2187 + fb + 1 < 4374 := by omega
    simp only [h0, ↓reduceIte, h1]
    have hs : 2187 + fb + 1 - 2187 = fb + 1 := by omega
    rw [hs]
  have hid : 54 * (2187 + fb) + off = 118098 + 54 * fb + off := by omega
  rw [← hb0, ← hb1, getSlot2_eq_getW3 t0 t1 t2 (2187 + fb) off hoff, hid]

theorem getSlot2_lookup7_t2_eq_getW3 (t0 t1 t2 : T3) (fb off : Nat)
    (hfb : fb < 2186) (hoff : off < 108) :
    getSlot2 (lookup7 t2 fb) (lookup7 t2 (fb + 1)) off =
      getW3 t0 t1 t2 (236196 + 54 * fb + off) := by
  have hb0 : getGlobalBlk t0 t1 t2 (4374 + fb) = lookup7 t2 fb := by
    unfold getGlobalBlk
    have h0 : ¬ 4374 + fb < 2187 := by omega
    have h1 : ¬ 4374 + fb < 4374 := by omega
    simp only [h0, ↓reduceIte, h1]
    have hs : 4374 + fb - 4374 = fb := by omega
    rw [hs]
  have hb1 : getGlobalBlk t0 t1 t2 (4374 + fb + 1) = lookup7 t2 (fb + 1) := by
    unfold getGlobalBlk
    have h0 : ¬ 4374 + fb + 1 < 2187 := by omega
    have h1 : ¬ 4374 + fb + 1 < 4374 := by omega
    simp only [h0, ↓reduceIte, h1]
    have hs : 4374 + fb + 1 - 4374 = fb + 1 := by omega
    rw [hs]
  have hid : 54 * (4374 + fb) + off = 236196 + 54 * fb + off := by omega
  rw [← hb0, ← hb1, getSlot2_eq_getW3 t0 t1 t2 (4374 + fb) off hoff, hid]

/-- Bijection from unit index `i ∈ [0, 354294)` to residue `m ∈ [1, 531441)` coprime to `3`. -/
def unitToRes (i : Nat) : Nat :=
  3 * (i / 2) + if i % 2 = 0 then 1 else 2

/-- Inverse bijection from residue `m` coprime to `3` to unit index. -/
def resToUnit (m : Nat) : Nat :=
  2 * (m / 3) + if m % 3 = 1 then 0 else 1

/-- Even preimage transition `2 * m (mod 3^12)` in unit coordinates. -/
def dblIdx (i : Nat) : Nat :=
  resToUnit ((2 * unitToRes i) % 531441)

/-- Whether residue `m = unitToRes i` has an odd Collatz shortcut preimage (`m % 9 ∈ {2, 8}`). -/
def hasOddPred (i : Nat) : Bool :=
  let r := (unitToRes i) % 9
  (r == 2) || (r == 8)

/-- Base fiber index (`< 118098 = 2 * 3^10`) of the odd preimage `(2 * m - 1) / 3 (mod 3^11)`. -/
def oddIdx0 (i : Nat) : Nat :=
  resToUnit (((2 * unitToRes i - 1) / 3) % 177147)

/-- Single-state reference checker for `Grid65` (`μ = 332 / 329`) at unit index `i`. -/
def checkSingleState (t0 t1 t2 : T3) (i : Nat) : Bool :=
  let cm := getW3 t0 t1 t2 i
  let c2 := getW3 t0 t1 t2 (dblIdx i)
  let bnd := decide (1 ≤ cm) && decide (cm ≤ 65000)
  if hasOddPred i then
    let f0 := oddIdx0 i
    let cr0 := getW3 t0 t1 t2 f0
    let cr1 := getW3 t0 t1 t2 (f0 + 118098)
    let cr2 := getW3 t0 t1 t2 (f0 + 236196)
    let cmin := min cr0 (min cr1 cr2)
    bnd && decide (1000000 * cm ≤ 554316 * c2 + 1411897 * cmin)
  else
    bnd && decide (1000000 * cm ≤ 554316 * c2)

/-- Slow reference checker over all `54` states in block `b`. -/
def checkBlkSlow (t0 t1 t2 : T3) (b : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => checkSingleState t0 t1 t2 (54 * b + j) && checkBlkSlow t0 t1 t2 b j

private theorem checkBlkSlow_sound (t0 t1 t2 : T3) (b : Nat) :
    ∀ k, checkBlkSlow t0 t1 t2 b k = true → ∀ j < k, checkSingleState t0 t1 t2 (54 * b + j) = true
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    simp only [checkBlkSlow, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
    · exact checkBlkSlow_sound t0 t1 t2 b k h.2 j hjlt
    · exact h.1

/-- Fast block-cached loop checking `54` consecutive unit states using pre-fetched `T3` words. -/
def checkBlkFastLoop (wm w2a w2b wf0a wf0b wf1a wf1b wf2a wf2b : Nat) (frem : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let cm := getSlot wm j
    let off2 := resToUnit (2 * unitToRes j)
    let c2 := getSlot2 w2a w2b off2
    let bnd := decide (1 ≤ cm) && decide (cm ≤ 65000)
    let ok :=
      if hasOddPred j then
        let off_f := frem + resToUnit ((2 * unitToRes j - 1) / 3)
        let cr0 := getSlot2 wf0a wf0b off_f
        let cr1 := getSlot2 wf1a wf1b off_f
        let cr2 := getSlot2 wf2a wf2b off_f
        let cmin := min cr0 (min cr1 cr2)
        bnd && decide (1000000 * cm ≤ 554316 * c2 + 1411897 * cmin)
      else
        bnd && decide (1000000 * cm ≤ 554316 * c2)
    ok && checkBlkFastLoop wm w2a w2b wf0a wf0b wf1a wf1b wf2a wf2b frem j

/-- Block-cached verifier over `54` consecutive unit indices `54 * b + j` (`j < 54`). -/
def checkOneBlkFast (t0 t1 t2 : T3) (b : Nat) : Bool :=
  if b = 3279 ∨ b = 3280 ∨ b = 6559 ∨ b = 6560 ∨ 6561 ≤ b then
    checkBlkSlow t0 t1 t2 b 54
  else
    let wm := getGlobalBlk t0 t1 t2 b
    let gb2 := if b < 3279 then 2 * b else 2 * b - 6561
    let w2a := getGlobalBlk t0 t1 t2 gb2
    let w2b := getGlobalBlk t0 t1 t2 (gb2 + 1)
    let fbase := if b < 3279 then 36 * b else 36 * b - 118098
    let fb := fbase / 54
    let frem := fbase % 54
    let wf0a := lookup7 t0 fb
    let wf0b := lookup7 t0 (fb + 1)
    let wf1a := lookup7 t1 fb
    let wf1b := lookup7 t1 (fb + 1)
    let wf2a := lookup7 t2 fb
    let wf2b := lookup7 t2 (fb + 1)
    checkBlkFastLoop wm w2a w2b wf0a wf0b wf1a wf1b wf2a wf2b frem 54

private theorem unitToRes_block_shift (b j : Nat) :
    unitToRes (54 * b + j) = 81 * b + unitToRes j := by
  unfold unitToRes
  have hdiv : (54 * b + j) / 2 = 27 * b + j / 2 := by omega
  have hmod : (54 * b + j) % 2 = j % 2 := by omega
  rw [hdiv, hmod]
  split <;> omega

private theorem unitToRes_bounds (j : Nat) (hj : j < 54) :
    1 ≤ unitToRes j ∧ unitToRes j ≤ 80 := by
  unfold unitToRes
  split <;> omega

private theorem resToUnit_two_mul_lt_108 (j : Nat) (hj : j < 54) :
    resToUnit (2 * unitToRes j) < 108 := by
  have ⟨_, h80⟩ := unitToRes_bounds j hj
  unfold resToUnit
  split <;> omega

private theorem hasOddPred_block_shift (b j : Nat) :
    hasOddPred (54 * b + j) = hasOddPred j := by
  unfold hasOddPred
  rw [unitToRes_block_shift]
  have h9 : (81 * b + unitToRes j) % 9 = unitToRes j % 9 := by omega
  rw [h9]

private theorem oddStep_bounds (b j : Nat) (hj : j < 54) :
    (2 * unitToRes j - 1) / 3 ≤ 53 ∧
    resToUnit ((2 * unitToRes j - 1) / 3) < 54 ∧
    (2 * (81 * b + unitToRes j) - 1) / 3 = 54 * b + (2 * unitToRes j - 1) / 3 := by
  have ⟨h1, h80⟩ := unitToRes_bounds j hj
  refine ⟨by omega, ?_, by omega⟩
  unfold resToUnit
  split <;> omega

private theorem resToUnit_shift_54 (k r : Nat) :
    resToUnit (81 * k + r) = 54 * k + resToUnit r := by
  unfold resToUnit
  have hmod3 : (81 * k + r) % 3 = r % 3 := by omega
  have hdiv3 : (81 * k + r) / 3 = 27 * k + r / 3 := by omega
  rw [hmod3, hdiv3]
  split <;> omega

private theorem resToUnit_shift_54_half (b r : Nat) :
    resToUnit (54 * b + r) = 36 * b + resToUnit r := by
  unfold resToUnit
  have hmod3 : (54 * b + r) % 3 = r % 3 := by omega
  have hdiv3 : (54 * b + r) / 3 = 18 * b + r / 3 := by omega
  rw [hmod3, hdiv3]
  split <;> omega

private theorem resToUnit_sub_177147 (m : Nat) (hm : 177147 ≤ m) :
    resToUnit (m - 177147) = resToUnit m - 118098 := by
  unfold resToUnit
  have hmod3 : (m - 177147) % 3 = m % 3 := by omega
  have hdiv3 : (m - 177147) / 3 = m / 3 - 59049 := by omega
  have hd : 59049 ≤ m / 3 := by omega
  rw [hmod3, hdiv3]
  split <;> omega

private theorem dblIdx_lt_3279 (b j : Nat) (hb : b < 3279) (hj : j < 54) :
    dblIdx (54 * b + j) = 54 * (2 * b) + resToUnit (2 * unitToRes j) := by
  have ⟨_, h80⟩ := unitToRes_bounds j hj
  unfold dblIdx
  rw [unitToRes_block_shift]
  have hmod : (2 * (81 * b + unitToRes j)) % 531441 = 81 * (2 * b) + 2 * unitToRes j := by omega
  rw [hmod, resToUnit_shift_54]

private theorem dblIdx_gt_3280 (b j : Nat) (hb1 : 3281 ≤ b) (hb2 : b ≤ 6558) (hj : j < 54) :
    dblIdx (54 * b + j) = 54 * (2 * b - 6561) + resToUnit (2 * unitToRes j) := by
  have ⟨_, h80⟩ := unitToRes_bounds j hj
  unfold dblIdx
  rw [unitToRes_block_shift]
  have hmod : (2 * (81 * b + unitToRes j)) % 531441 = 81 * (2 * b - 6561) + 2 * unitToRes j := by omega
  rw [hmod, resToUnit_shift_54]

private theorem oddIdx0_lt_3279 (b j : Nat) (hb : b < 3279) (hj : j < 54) :
    oddIdx0 (54 * b + j) = 36 * b + resToUnit ((2 * unitToRes j - 1) / 3) := by
  obtain ⟨hr53, _, hdiv⟩ := oddStep_bounds b j hj
  unfold oddIdx0
  rw [unitToRes_block_shift, hdiv]
  have hmod : (54 * b + (2 * unitToRes j - 1) / 3) % 177147 =
      54 * b + (2 * unitToRes j - 1) / 3 := by omega
  rw [hmod, resToUnit_shift_54_half]

private theorem oddIdx0_gt_3280 (b j : Nat) (hb1 : 3281 ≤ b) (hb2 : b ≤ 6558) (hj : j < 54) :
    oddIdx0 (54 * b + j) = (36 * b - 118098) + resToUnit ((2 * unitToRes j - 1) / 3) := by
  obtain ⟨hr53, _, hdiv⟩ := oddStep_bounds b j hj
  unfold oddIdx0
  rw [unitToRes_block_shift, hdiv]
  have hge : 177147 ≤ 54 * b + (2 * unitToRes j - 1) / 3 := by omega
  have hlt : 54 * b + (2 * unitToRes j - 1) / 3 < 2 * 177147 := by omega
  have hmod : (54 * b + (2 * unitToRes j - 1) / 3) % 177147 =
      (54 * b + (2 * unitToRes j - 1) / 3) - 177147 := by omega
  rw [hmod, resToUnit_sub_177147 _ hge, resToUnit_shift_54_half]
  omega

private theorem checkBlkFastLoop_sound (t0 t1 t2 : T3) (b gb2 fbase : Nat)
    (hb_no_wrap : b < 3279 ∨ (3281 ≤ b ∧ b ≤ 6558))
    (hgb2 : gb2 = if b < 3279 then 2 * b else 2 * b - 6561)
    (hfbase : fbase = if b < 3279 then 36 * b else 36 * b - 118098) :
    ∀ k, k ≤ 54 →
      checkBlkFastLoop
        (getGlobalBlk t0 t1 t2 b)
        (getGlobalBlk t0 t1 t2 gb2)
        (getGlobalBlk t0 t1 t2 (gb2 + 1))
        (lookup7 t0 (fbase / 54)) (lookup7 t0 (fbase / 54 + 1))
        (lookup7 t1 (fbase / 54)) (lookup7 t1 (fbase / 54 + 1))
        (lookup7 t2 (fbase / 54)) (lookup7 t2 (fbase / 54 + 1))
        (fbase % 54) k = true →
      ∀ j < k, checkSingleState t0 t1 t2 (54 * b + j) = true
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk54, hloop, j, hj => by
    simp only [checkBlkFastLoop, Bool.and_eq_true] at hloop
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
    · exact checkBlkFastLoop_sound t0 t1 t2 b gb2 fbase hb_no_wrap hgb2 hfbase k
        (by omega) hloop.2 j hjlt
    · have hj54 : j < 54 := by omega
      have hok := hloop.1
      have hcm :
          getSlot (getGlobalBlk t0 t1 t2 b) j = getW3 t0 t1 t2 (54 * b + j) := by
        unfold getW3
        have hdiv : (54 * b + j) / 54 = b := by omega
        have hmod : (54 * b + j) % 54 = j := by omega
        rw [hdiv, hmod]
      have hoff2 : resToUnit (2 * unitToRes j) < 108 := resToUnit_two_mul_lt_108 j hj54
      have hdbl_idx : dblIdx (54 * b + j) = 54 * gb2 + resToUnit (2 * unitToRes j) := by
        rcases hb_no_wrap with hb1 | ⟨hb1, hb2⟩
        · have hgb : gb2 = 2 * b := by rw [hgb2]; simp only [hb1, ↓reduceIte]
          rw [hgb]
          exact dblIdx_lt_3279 b j hb1 hj54
        · have hnot : ¬ b < 3279 := by omega
          have hgb : gb2 = 2 * b - 6561 := by rw [hgb2]; simp only [hnot, ↓reduceIte]
          rw [hgb]
          exact dblIdx_gt_3280 b j hb1 hb2 hj54
      have hc2 :
          getSlot2 (getGlobalBlk t0 t1 t2 gb2) (getGlobalBlk t0 t1 t2 (gb2 + 1))
            (resToUnit (2 * unitToRes j)) = getW3 t0 t1 t2 (dblIdx (54 * b + j)) := by
        rw [getSlot2_eq_getW3 t0 t1 t2 gb2 (resToUnit (2 * unitToRes j)) hoff2, hdbl_idx]
      have hfb_lt : fbase / 54 < 2186 := by
        rcases hb_no_wrap with hb1 | ⟨hb1, hb2⟩
        · have hfb : fbase = 36 * b := by rw [hfbase]; simp only [hb1, ↓reduceIte]
          rw [hfb]; omega
        · have hnot : ¬ b < 3279 := by omega
          have hfb : fbase = 36 * b - 118098 := by rw [hfbase]; simp only [hnot, ↓reduceIte]
          rw [hfb]; omega
      unfold checkSingleState
      rw [hasOddPred_block_shift]
      by_cases hodd : hasOddPred j = true
      · have hr54 : resToUnit ((2 * unitToRes j - 1) / 3) < 54 := (oddStep_bounds b j hj54).2.1
        have hoff_f_lt : fbase % 54 + resToUnit ((2 * unitToRes j - 1) / 3) < 108 := by omega
        have hodd_idx : oddIdx0 (54 * b + j) = fbase + resToUnit ((2 * unitToRes j - 1) / 3) := by
          rcases hb_no_wrap with hb1 | ⟨hb1, hb2⟩
          · have hfb : fbase = 36 * b := by rw [hfbase]; simp only [hb1, ↓reduceIte]
            rw [hfb]
            exact oddIdx0_lt_3279 b j hb1 hj54
          · have hnot : ¬ b < 3279 := by omega
            have hfb : fbase = 36 * b - 118098 := by rw [hfbase]; simp only [hnot, ↓reduceIte]
            rw [hfb]
            exact oddIdx0_gt_3280 b j hb1 hb2 hj54
        have hsum_eq :
            54 * (fbase / 54) + (fbase % 54 + resToUnit ((2 * unitToRes j - 1) / 3)) =
              oddIdx0 (54 * b + j) := by
          rw [hodd_idx]; omega
        have hcr0 :
            getSlot2 (lookup7 t0 (fbase / 54)) (lookup7 t0 (fbase / 54 + 1))
              (fbase % 54 + resToUnit ((2 * unitToRes j - 1) / 3)) =
              getW3 t0 t1 t2 (oddIdx0 (54 * b + j)) := by
          rw [getSlot2_lookup7_t0_eq_getW3 t0 t1 t2 (fbase / 54) _ hfb_lt hoff_f_lt, hsum_eq]
        have hcr1 :
            getSlot2 (lookup7 t1 (fbase / 54)) (lookup7 t1 (fbase / 54 + 1))
              (fbase % 54 + resToUnit ((2 * unitToRes j - 1) / 3)) =
              getW3 t0 t1 t2 (oddIdx0 (54 * b + j) + 118098) := by
          rw [getSlot2_lookup7_t1_eq_getW3 t0 t1 t2 (fbase / 54) _ hfb_lt hoff_f_lt]
          have hid : 118098 + 54 * (fbase / 54) + (fbase % 54 + resToUnit ((2 * unitToRes j - 1) / 3)) =
              oddIdx0 (54 * b + j) + 118098 := by omega
          rw [hid]
        have hcr2 :
            getSlot2 (lookup7 t2 (fbase / 54)) (lookup7 t2 (fbase / 54 + 1))
              (fbase % 54 + resToUnit ((2 * unitToRes j - 1) / 3)) =
              getW3 t0 t1 t2 (oddIdx0 (54 * b + j) + 236196) := by
          rw [getSlot2_lookup7_t2_eq_getW3 t0 t1 t2 (fbase / 54) _ hfb_lt hoff_f_lt]
          have hid : 236196 + 54 * (fbase / 54) + (fbase % 54 + resToUnit ((2 * unitToRes j - 1) / 3)) =
              oddIdx0 (54 * b + j) + 236196 := by omega
          rw [hid]
        simp only [hodd, ↓reduceIte] at hok ⊢
        rw [← hcm, ← hc2, ← hcr0, ← hcr1, ← hcr2]
        exact hok
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        rw [← hcm, ← hc2]
        exact hok

/-- Soundness of the block-cached verifier against `checkSingleState` for every index in block `b < 6561`. -/
theorem checkOneBlkFast_sound (t0 t1 t2 : T3) (b : Nat) (hb : b < 6561)
    (h : checkOneBlkFast t0 t1 t2 b = true) :
    ∀ j < 54, checkSingleState t0 t1 t2 (54 * b + j) = true := by
  unfold checkOneBlkFast at h
  by_cases hwrap : b = 3279 ∨ b = 3280 ∨ b = 6559 ∨ b = 6560 ∨ 6561 ≤ b
  · simp only [hwrap, ↓reduceIte] at h
    exact checkBlkSlow_sound t0 t1 t2 b 54 h
  · simp only [hwrap, ↓reduceIte] at h
    have hb_no_wrap : b < 3279 ∨ (3281 ≤ b ∧ b ≤ 6558) := by omega
    exact checkBlkFastLoop_sound t0 t1 t2 b
      (if b < 3279 then 2 * b else 2 * b - 6561)
      (if b < 3279 then 36 * b else 36 * b - 118098)
      hb_no_wrap rfl rfl 54 (Nat.le_refl 54) h

/-- Ternary range aggregator calling `checkOneBlkFast` across `[base, base + 3^d)`. -/
def checkPow3 (t0 t1 t2 : T3) : Nat → Nat → Bool
  | 0, base => checkOneBlkFast t0 t1 t2 base
  | d + 1, base =>
    let step := 3 ^ d
    checkPow3 t0 t1 t2 d base &&
      checkPow3 t0 t1 t2 d (base + step) &&
      checkPow3 t0 t1 t2 d (base + 2 * step)

theorem checkPow3_sound (t0 t1 t2 : T3) :
    ∀ d base, checkPow3 t0 t1 t2 d base = true →
      ∀ k < 3 ^ d, checkOneBlkFast t0 t1 t2 (base + k) = true
  | 0, base, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkPow3] using h
  | d + 1, base, h, k, hk => by
    simp only [checkPow3, Bool.and_eq_true] at h
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hk1 : k < 3 ^ d
    · exact checkPow3_sound t0 t1 t2 d base h0 k hk1
    · by_cases hk2 : k < 2 * 3 ^ d
      · have heq : base + k = (base + 3 ^ d) + (k - 3 ^ d) := by omega
        rw [heq]
        exact checkPow3_sound t0 t1 t2 d (base + 3 ^ d) h1 (k - 3 ^ d) (by omega)
      · have heq : base + k = (base + 2 * 3 ^ d) + (k - 2 * 3 ^ d) := by omega
        rw [heq]
        exact checkPow3_sound t0 t1 t2 d (base + 2 * 3 ^ d) h2 (k - 2 * 3 ^ d) (by omega)

theorem checkPow3_combine7 (t0 t1 t2 : T3) (base b1 b2 : Nat)
    (hb1 : base + 3 ^ 6 = b1) (hb2 : base + 2 * 3 ^ 6 = b2)
    (h0 : checkPow3 t0 t1 t2 6 base = true)
    (h1 : checkPow3 t0 t1 t2 6 b1 = true)
    (h2 : checkPow3 t0 t1 t2 6 b2 = true) :
    checkPow3 t0 t1 t2 7 base = true := by
  change (checkPow3 t0 t1 t2 6 base && checkPow3 t0 t1 t2 6 (base + 3 ^ 6) &&
    checkPow3 t0 t1 t2 6 (base + 2 * 3 ^ 6)) = true
  rw [hb1, hb2, h0, h1, h2]
  rfl

end CollatzLean
