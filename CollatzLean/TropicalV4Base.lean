import CollatzLean.WideTightGapPartition
import CollatzLean.WindowLocalizedDrop

namespace CollatzLean

/-!
# Phase 63 Milestone 1B Base: Variable-Horizon (`1 ≤ k ≤ 9`) `certifyV3Drop9` & Hard Walls

Extends `WideTightGapPartition` without modifying it (preserving `TropicalV3Cert10` caches):
1. **`certifyV3Drop9` & `certifyV3Drop9_sound`:** Variable-horizon `1 ≤ k ≤ 9` symbolic
   `tropicalV3Pot` drop automaton, plus `certifyV3Drop9_split_eq`.
2. **Genuine `ℕ` Hard-Wall Witnesses (`> 2^27`):**
   - `popcount = 11`: **`201,334,303`** strictly increases `tropicalV3Pot` on **all `1 ≤ k ≤ 8`**
     Syracuse steps (`[+14, +4, +18, +34, +4, +6, +2, +6]`) before dropping **`-24` at `k = 9`**.
   - `popcount = 12`: **`218,104,767`** strictly increases `tropicalV3Pot` on **all `1 ≤ k ≤ 11`**
     Syracuse steps before dropping **`-54` at `k = 12`**.
-/

private theorem pow_le_pow_63 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsp : b = a + (b - a) := by omega
  calc
    2 ^ a ≤ 2 ^ a * 2 ^ (b - a) := Nat.le_mul_of_pos_right _ (one_le_pow_pos 2 _ (by decide))
    _ = 2 ^ (a + (b - a)) := (Nat.pow_add 2 a (b - a)).symm
    _ = 2 ^ b := by rw [← hsp]

private theorem syracuseStep_eq_of_two_pow_mul_63 {v s t : Nat} (ht_odd : t % 2 = 1)
    (heq : 2 ^ v * t = 3 * s + 1) : syracuseStep s = t := by
  unfold syracuseStep
  rw [← heq, oddPart_two_pow_mul_odd_62 v t ht_odd]

private theorem oddPart_of_odd_63 {n : Nat} (hodd : n % 2 = 1) : oddPart n = n := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_half_of_even_63 (m : Nat) (_hm : 1 ≤ m) (hev : m % 2 = 0) :
    oddPart (m / 2) = oddPart m := by
  have h : oddPart m = oddPart (m / 2) := by
    rw [oddPart]
    split
    · rfl
    · omega
  exact h.symm

private theorem oddPart_zero_eq_zero_63 : oddPart 0 = 0 := by
  rw [oddPart]; split <;> omega

private theorem bitLen_succ_63 (z : Nat) (hz : z ≠ 0) : bitLen z = bitLen (z / 2) + 1 := by
  rw [bitLen]; simp only [hz, ↓reduceDIte]

private theorem bitLen_lt_of_lt_pow2_63 (n k : Nat) (h : n < 2 ^ k) : bitLen n ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at h; omega
    subst hn0; rw [bitLen]; simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [bitLen]; simp
    · rw [bitLen_succ_63 n (by omega)]
      have hd : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (ih (n / 2) hd)

private theorem two_pow_pred_le_of_eq_bitLen_63 :
    ∀ (k n : Nat), bitLen n = k → 1 ≤ n → 2 ^ (k - 1) ≤ n
  | 0, n, hk, hn => by
    have hlt := lt_two_pow_bitLen n
    rw [hk, Nat.pow_zero] at hlt
    omega
  | k + 1, n, hk, hn => by
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst hn1
      have hbl1 : bitLen 1 = 1 := by rw [← bitLenFast64_eq_bitLen]; decide
      rw [hbl1] at hk
      have hk0 : k = 0 := by omega
      subst hk0; simp
    · have hm_pos : 1 ≤ n / 2 := by omega
      rw [bitLen_succ_63 n (by omega)] at hk
      have hk' : bitLen (n / 2) = k := by omega
      have hbl_pos : 1 ≤ k := by
        rcases Nat.lt_or_ge k 1 with h0 | h1
        · have hk0 : k = 0 := by omega
          have hlt := lt_two_pow_bitLen (n / 2)
          rw [hk', hk0, Nat.pow_zero] at hlt
          omega
        · exact h1
      have ih := two_pow_pred_le_of_eq_bitLen_63 k (n / 2) hk' hm_pos
      have hk_sub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk_sub, Nat.pow_succ]
      omega

private theorem two_pow_pred_bitLen_le_63 (n : Nat) (hn : 1 ≤ n) :
    2 ^ (bitLen n - 1) ≤ n :=
  two_pow_pred_le_of_eq_bitLen_63 (bitLen n) n rfl hn

private theorem bitLen_of_gap_bracket_63 (S_gap L m : Nat) (hL : 1 ≤ L)
    (hlo : 2 ^ S_gap * L ≤ m) (hhi : m < 2 ^ S_gap * (L + 1)) :
    bitLen m = S_gap + bitLen L := by
  have hbL := lt_two_pow_bitLen L
  have hlb : 2 ^ (bitLen L - 1) ≤ L := two_pow_pred_bitLen_le_63 L hL
  have hpow_lo : 2 ^ (S_gap + (bitLen L - 1)) ≤ m := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hlb) hlo
  have hpow_hi : m < 2 ^ (S_gap + bitLen L) := by
    rw [Nat.pow_add]
    have hmul : 2 ^ S_gap * (L + 1) ≤ 2 ^ S_gap * 2 ^ bitLen L :=
      Nat.mul_le_mul_left _ hbL
    omega
  have hle_hi : bitLen m ≤ S_gap + bitLen L := bitLen_lt_of_lt_pow2_63 m _ hpow_hi
  have hbl_pos : 1 ≤ bitLen L := by
    rcases Nat.lt_or_ge (bitLen L) 1 with h0 | h1
    · have hz : bitLen L = 0 := by omega
      rw [hz, Nat.pow_zero] at hbL; omega
    · exact h1
  have hle_lo : S_gap + (bitLen L - 1) < bitLen m := by
    rcases Nat.lt_or_ge (S_gap + (bitLen L - 1)) (bitLen m) with hlt | hge
    · exact hlt
    · exfalso
      have hpow : 2 ^ bitLen m ≤ 2 ^ (S_gap + (bitLen L - 1)) := pow_le_pow_63 hge
      have hm_lt := lt_two_pow_bitLen m
      omega
  omega

private theorem lastCluster_mul3_63 (rest : List (Nat × Nat)) (c0 : Nat) :
    lastCluster (3 * c0 + 1) (mul3Clusters rest) =
      if rest.isEmpty then 3 * c0 + 1 else 3 * lastCluster c0 rest := by
  induction rest generalizing c0 with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨_, c1⟩
    cases rs with
    | nil => simp [mul3Clusters, lastCluster]
    | cons _ _ =>
      have ih' := ih c1
      simp only [mul3Clusters, List.isEmpty_cons] at ih' ⊢
      exact ih'

private theorem lastCluster_pos_mul3_63 (rest : List (Nat × Nat)) (c0 : Nat)
    (hl : 1 ≤ lastCluster c0 rest) :
    1 ≤ lastCluster (3 * c0 + 1) (mul3Clusters rest) := by
  rw [lastCluster_mul3_63]
  split <;> omega

private theorem evalClusters_mul3_63 :
    ∀ (rs : List (Nat × Nat)) (c : Nat) (gs : List Nat),
      ValidGaps rs gs →
      ValidGaps (mul3Clusters rs) gs ∧
      3 * evalClusters c rs gs = evalClusters (3 * c) (mul3Clusters rs) gs
  | [], _, [], _ => ⟨trivial, rfl⟩
  | [], _, _ :: _, hv => by cases hv
  | _ :: _, _, [], hv => by cases hv
  | (gmin, c1) :: rs, c, g :: gs', hv => by
    obtain ⟨hpos, hle, hv_rs⟩ := hv
    obtain ⟨ih_v, ih_eq⟩ := evalClusters_mul3_63 rs c1 gs' hv_rs
    refine ⟨⟨hpos, hle, ih_v⟩, ?_⟩
    simp only [mul3Clusters, evalClusters]
    rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g), ih_eq]

private theorem evalClusters_odd_step_63 (c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat)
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
      obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_63 rs c1 gs' hv_rs
      refine ⟨⟨hg1_pos, hg1_le, h3_v⟩, ?_⟩
      simp only [evalClusters, mul3Clusters]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g1), h3_eq]
      omega

private theorem evalClusters_even_halve_63 (c0 gmin1 c1 : Nat) (rs : List (Nat × Nat))
    (g1 : Nat) (gs' : List Nat) (_hc0_ev : c0 % 2 = 0) (hg1 : 1 ≤ g1) :
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 0 ∧
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) / 2 =
      c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
  have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hq :
      evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') =
        c0 + 2 * (2 ^ (g1 - 1) * evalClusters c1 rs gs') := by
    simp only [evalClusters]
    rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
  rw [hq]
  constructor <;> omega

private theorem evalClusters_odd_of_c0_odd_63 (c0 : Nat) (rest : List (Nat × Nat))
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
        rw [← Nat.pow_succ]; congr 1; omega
      simp only [evalClusters]
      rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
      omega

private theorem isDisjointStrict_of_splitOverlapStrict_none_63 :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat),
      splitOverlapStrict c0 rest = none → isDisjointStrict c0 rest = true
  | [], _, _ => rfl
  | (gmin, c1) :: rs, c0, hsp => by
    dsimp [splitOverlapStrict] at hsp
    split at hsp
    · rename_i hlt
      cases hsub : splitOverlapStrict c1 rs with
      | some _ => rw [hsub] at hsp; cases hsp
      | none =>
        have ih := isDisjointStrict_of_splitOverlapStrict_none_63 rs c1 hsub
        simp [isDisjointStrict, hlt, ih]
    · cases hsp

private theorem evalClusters_merge_head_63 (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
    (gs' : List Nat) (hv : ValidGaps rs gs') (hlast : 1 ≤ lastCluster c1 rs) :
    ∃ gsA, ValidGaps (bumpHeadGap gmin rs) gsA ∧
      sumGaps (gmin :: gs') = sumGaps gsA + (if rs.isEmpty then gmin else 0) ∧
      evalClusters c0 ((gmin, c1) :: rs) (gmin :: gs') =
        evalClusters (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) gsA ∧
      1 ≤ lastCluster (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) := by
  cases rs with
  | nil =>
    cases gs' with
    | nil =>
      have h2g : 1 ≤ 2 ^ gmin := one_le_pow_pos 2 gmin (by decide)
      have hc1 : 1 ≤ c1 := hlast
      have hm1 : 1 ≤ 2 ^ gmin * c1 := Nat.mul_pos h2g hc1
      refine ⟨[], trivial, ?_, ?_, ?_⟩
      · simp [sumGaps]
      · simp [bumpHeadGap, evalClusters]
      · simp only [bumpHeadGap, lastCluster]; omega
    | cons _ _ => cases hv
  | cons p2 rs2 =>
    rcases p2 with ⟨gmin2, c2⟩
    cases gs' with
    | nil => cases hv
    | cons g2 gs2 =>
      obtain ⟨hg2_pos, hg2_le, hv2⟩ := hv
      refine ⟨(gmin + g2) :: gs2, ⟨by omega, by omega, hv2⟩, ?_, ?_, hlast⟩
      · simp only [sumGaps, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [bumpHeadGap, evalClusters, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ gmin) (2 ^ g2) (evalClusters c2 rs2 gs2),
            Nat.mul_add (2 ^ gmin) c1 (2 ^ g2 * evalClusters c2 rs2 gs2),
            ← Nat.add_assoc]

private theorem splitOverlapStrict_sound_63 :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat)
      (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat)),
      splitOverlapStrict c0 rest = some ((cA, rsA, dropA), (cB, rsB)) →
      ValidGaps rest gs →
      1 ≤ lastCluster c0 rest →
      (∃ gsA, ValidGaps rsA gsA ∧ sumGaps gs = sumGaps gsA + dropA ∧
        evalClusters c0 rest gs = evalClusters cA rsA gsA ∧
        1 ≤ lastCluster cA rsA) ∨
      (∃ gsB, ValidGaps rsB gsB ∧ sumGaps gs = sumGaps gsB ∧
        evalClusters c0 rest gs = evalClusters cB rsB gsB ∧
        1 ≤ lastCluster cB rsB)
  | [], _, _, _, _, _, _, _, hsp, _, _ => by cases hsp
  | (gmin, c1) :: rs, c0, [], _, _, _, _, _, _, hv, _ => by cases hv
  | (gmin, c1) :: rs, c0, g :: gs', cA, rsA, dropA, cB, rsB, hsp, hv, hlast => by
    obtain ⟨hg_pos, hg_le, hv'⟩ := hv
    dsimp [splitOverlapStrict] at hsp
    split at hsp
    · cases hsub : splitOverlapStrict c1 rs with
      | none => rw [hsub] at hsp; cases hsp
      | some subPair =>
        rw [hsub] at hsp
        rcases subPair with ⟨⟨c1A, rs1A, drop1A⟩, ⟨c1B, rs1B⟩⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp
        obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hsp
        have hlast1 : 1 ≤ lastCluster c1 rs := hlast
        rcases splitOverlapStrict_sound_63 rs c1 gs' c1A rs1A drop1A c1B rs1B hsub hv' hlast1 with
          ⟨gs1A, hv1A, hgap1A, heq1A, hlast1A⟩ | ⟨gs1B, hv1B, hgap1B, heq1B, hlast1B⟩
        · left
          refine ⟨g :: gs1A, ⟨hg_pos, hg_le, hv1A⟩, ?_, ?_, hlast1A⟩
          · simp only [sumGaps]; omega
          · simp only [evalClusters, heq1A]
        · right
          refine ⟨g :: gs1B, ⟨hg_pos, hg_le, hv1B⟩, ?_, ?_, hlast1B⟩
          · simp only [sumGaps]; rw [hgap1B]
          · simp only [evalClusters, heq1B]
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hsp
      rcases Nat.eq_or_lt_of_le hg_le with h_eq | h_gt
      · left
        rw [← h_eq]
        exact evalClusters_merge_head_63 c0 gmin c1 rs gs' hv' hlast
      · right
        refine ⟨g :: gs', ⟨by omega, by omega, hv'⟩, rfl, rfl, hlast⟩

private theorem adj11Count_zero_63 : adj11Count 0 = 0 := by rw [adj11Count]; simp
private theorem adj11Count_lt_three_63 {n : Nat} (hn : n < 3) : adj11Count n = 0 := by
  rw [adj11Count]; split <;> omega
private theorem adj11Count_step_63 {n : Nat} (hn : 3 ≤ n) :
    adj11Count n = (if n % 4 = 3 then 1 else 0) + adj11Count (n / 2) := by
  rw [adj11Count]; split <;> (try simp only [beq_iff_eq]) <;> omega
private theorem adj101Count_zero_63 : adj101Count 0 = 0 := by rw [adj101Count]; simp
private theorem adj101Count_lt_five_63 {n : Nat} (hn : n < 5) : adj101Count n = 0 := by
  rw [adj101Count]; split <;> omega
private theorem adj101Count_step_63 {n : Nat} (hn : 5 ≤ n) :
    adj101Count n = (if n % 8 = 5 then 1 else 0) + adj101Count (n / 2) := by
  rw [adj101Count]; split <;> (try simp only [beq_iff_eq]) <;> omega
private theorem adj1001Count_zero_63 : adj1001Count 0 = 0 := by rw [adj1001Count]; simp
private theorem adj1001Count_lt_nine_63 {n : Nat} (hn : n < 9) : adj1001Count n = 0 := by
  rw [adj1001Count]; split <;> omega
private theorem adj1001Count_step_63 {n : Nat} (hn : 9 ≤ n) :
    adj1001Count n = (if n % 16 = 9 then 1 else 0) + adj1001Count (n / 2) := by
  rw [adj1001Count]; split <;> (try simp only [beq_iff_eq]) <;> omega

private theorem adj11Count_two_mul_63 (m : Nat) : adj11Count (2 * m) = adj11Count m := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rw [← adj11Fast64_eq_adj11Count, ← adj11Fast64_eq_adj11Count]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide
  · have h3 : 3 ≤ 2 * m := by omega
    have hm4 : (2 * m) % 4 ≠ 3 := by omega
    rw [adj11Count_step_63 h3]
    simp [hm4]

private theorem adj11Count_two_pow_mul_63 (k m : Nat) : adj11Count (2 ^ k * m) = adj11Count m := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, adj11Count_two_mul_63, ih]

private theorem adj101Count_two_mul_63 (m : Nat) : adj101Count (2 * m) = adj101Count m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · rw [← adj101Fast64_eq_adj101Count, ← adj101Fast64_eq_adj101Count]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> decide
  · have h5 : 5 ≤ 2 * m := by omega
    have hm8 : (2 * m) % 8 ≠ 5 := by omega
    rw [adj101Count_step_63 h5]
    simp [hm8]

private theorem adj101Count_two_pow_mul_63 (k m : Nat) : adj101Count (2 ^ k * m) = adj101Count m := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, adj101Count_two_mul_63, ih]

private theorem adj1001Count_two_mul_63 (m : Nat) : adj1001Count (2 * m) = adj1001Count m := by
  rcases Nat.lt_or_ge m 5 with hm | hm
  · rw [← adj1001Fast64_eq_adj1001Count, ← adj1001Fast64_eq_adj1001Count]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  · have h9 : 9 ≤ 2 * m := by omega
    have hm16 : (2 * m) % 16 ≠ 9 := by omega
    rw [adj1001Count_step_63 h9]
    simp [hm16]

private theorem adj1001Count_two_pow_mul_63 (k m : Nat) : adj1001Count (2 ^ k * m) = adj1001Count m := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, adj1001Count_two_mul_63, ih]

private theorem adj11Count_shift_superadd_63 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj11Count c0 + adj11Count m ≤ adj11Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0
    have hz : c0 = 0 := by omega
    subst hz; rw [adj11Count_zero_63, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj11Count_zero_63, Nat.zero_add, Nat.zero_add, adj11Count_two_pow_mul_63]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj11Count_zero_63, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · have hg_eq : g = 1 := by omega
          subst hg_eq; have hc0_eq : c0 = 1 := by omega
          subst hc0_eq
          rw [adj11Count_lt_three_63 (by decide), Nat.zero_add]
          have h3 : 3 ≤ 1 + 2 ^ 2 * m := by omega
          have hhalf : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          rw [adj11Count_step_63 h3, hhalf, adj11Count_two_mul_63]
          omega
        · have hc0_lt_pow : c0 < 2 ^ g := by rw [Nat.pow_succ] at hc0; omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hsum_ge3 : 3 ≤ c0 + 2 ^ (g + 1) * m := by
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            have h1 : 1 ≤ 2 ^ (g + 1) := one_le_pow_pos 2 _ (by decide)
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]; omega
          rw [adj11Count_step_63 hsum_ge3, hhalf_eq]
          rcases Nat.lt_or_ge c0 3 with hc0_lt3 | hc0_ge3
          · rw [adj11Count_lt_three_63 hc0_lt3, Nat.zero_add]; omega
          · have hmod4 : (c0 + 2 ^ (g + 1) * m) % 4 = c0 % 4 := by
              have h4dvd : 4 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 2 + (g - 1) := by omega
                rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 1), rfl⟩
              rcases h4dvd with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
            rw [adj11Count_step_63 hc0_ge3, hmod4]; omega

private theorem adj101Count_shift_superadd_63 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj101Count c0 + adj101Count m ≤ adj101Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0; have hz : c0 = 0 := by omega
    subst hz; rw [adj101Count_zero_63, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj101Count_zero_63, Nat.zero_add, Nat.zero_add, adj101Count_two_pow_mul_63]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj101Count_zero_63, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · have hg_eq : g = 1 := by omega
          subst hg_eq; have hc0_eq : c0 = 1 := by omega
          subst hc0_eq
          rw [adj101Count_lt_five_63 (by decide), Nat.zero_add]
          have h5 : 5 ≤ 1 + 2 ^ 2 * m := by omega
          have hhalf : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          rw [adj101Count_step_63 h5, hhalf, adj101Count_two_mul_63]
          omega
        · have hc0_lt_pow : c0 < 2 ^ g := by rw [Nat.pow_succ] at hc0; omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hpow8 : 8 ≤ 2 ^ (g + 1) := by
            have hsp : g + 1 = 3 + (g - 2) := by omega
            rw [hsp, Nat.pow_add]
            have h1 := one_le_pow_pos 2 (g - 2) (by omega)
            have h23 : 2 ^ 3 = 8 := rfl
            omega
          have hsum_ge5 : 5 ≤ c0 + 2 ^ (g + 1) * m := by
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]; omega
          rw [adj101Count_step_63 hsum_ge5, hhalf_eq]
          rcases Nat.lt_or_ge c0 5 with hc0_lt5 | hc0_ge5
          · rw [adj101Count_lt_five_63 hc0_lt5, Nat.zero_add]; omega
          · have hmod8 : (c0 + 2 ^ (g + 1) * m) % 8 = c0 % 8 := by
              have h8dvd : 8 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 3 + (g - 2) := by omega
                rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 2), rfl⟩
              rcases h8dvd with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
            rw [adj101Count_step_63 hc0_ge5, hmod8]; omega

private theorem adj1001Count_div_two_le_63 (n : Nat) : adj1001Count (n / 2) ≤ adj1001Count n := by
  rcases Nat.lt_or_ge n 9 with hn9 | hn9
  · have hd : n / 2 < 9 := by omega
    rw [adj1001Count_lt_nine_63 hd, adj1001Count_lt_nine_63 hn9]
    exact Nat.le_refl 0
  · rw [adj1001Count_step_63 hn9]; omega

private theorem adj1001Count_shift_superadd_63 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj1001Count c0 + adj1001Count m ≤ adj1001Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0; have hz : c0 = 0 := by omega
    subst hz; rw [adj1001Count_zero_63, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj1001Count_zero_63, Nat.zero_add, Nat.zero_add, adj1001Count_two_pow_mul_63]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj1001Count_zero_63, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 3 with hg3 | hg3
        · have hc0_lt4 : c0 < 4 := by
            cases g with
            | zero => omega
            | succ g' =>
              cases g' with
              | zero => simp at hc0; omega
              | succ g'' =>
                cases g'' with
                | zero => simp at hc0; omega
                | succ _ => omega
          rw [adj1001Count_lt_nine_63 (by omega), Nat.zero_add]
          rcases (show g = 1 ∨ g = 2 by omega) with rfl | rfl
          · have hc0_eq : c0 = 1 := by omega
            subst hc0_eq
            have hle := adj1001Count_div_two_le_63 (1 + 2 ^ 2 * m)
            have h4m : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
            rw [h4m, adj1001Count_two_mul_63] at hle; exact hle
          · rw [show (2 : Nat) + 1 = 3 by rfl]
            have hle1 := adj1001Count_div_two_le_63 (c0 + 2 ^ 3 * m)
            have hle2 := adj1001Count_div_two_le_63 ((c0 + 2 ^ 3 * m) / 2)
            have hdiv4 : ((c0 + 2 ^ 3 * m) / 2) / 2 = 2 * m := by omega
            rw [hdiv4, adj1001Count_two_mul_63] at hle2; omega
        · have hc0_lt_pow : c0 < 2 ^ g := by rw [Nat.pow_succ] at hc0; omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hpow16 : 16 ≤ 2 ^ (g + 1) := by
            have hsp : g + 1 = 4 + (g - 3) := by omega
            rw [hsp, Nat.pow_add]
            have h1 := one_le_pow_pos 2 (g - 3) (by omega)
            have h24 : 2 ^ 4 = 16 := rfl
            omega
          have hsum_ge9 : 9 ≤ c0 + 2 ^ (g + 1) * m := by
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]; omega
          rw [adj1001Count_step_63 hsum_ge9, hhalf_eq]
          rcases Nat.lt_or_ge c0 9 with hc0_lt9 | hc0_ge9
          · rw [adj1001Count_lt_nine_63 hc0_lt9, Nat.zero_add]; omega
          · have hmod16 : (c0 + 2 ^ (g + 1) * m) % 16 = c0 % 16 := by
              have h16dvd : 16 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 4 + (g - 3) := by omega
                rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 3), rfl⟩
              rcases h16dvd with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
            rw [adj1001Count_step_63 hc0_ge9, hmod16]; omega

private theorem strict_disjoint_invariants_63 :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjointStrict c0 rest = true →
      ValidGaps rest gs →
      1 ≤ lastCluster c0 rest →
      popcount (evalClusters c0 rest gs) = sumClusterPop64 c0 rest ∧
      sumCluster101 c0 rest ≤ adj101Count (evalClusters c0 rest gs) ∧
      sumCluster11 c0 rest ≤ adj11Count (evalClusters c0 rest gs) ∧
      sumCluster1001 c0 rest ≤ adj1001Count (evalClusters c0 rest gs) ∧
      2 ^ (sumGaps gs) * lastCluster c0 rest ≤ evalClusters c0 rest gs ∧
      evalClusters c0 rest gs < 2 ^ (sumGaps gs) * (lastCluster c0 rest + 1) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs _ hv _
    cases gs with
    | cons _ _ => cases hv
    | nil =>
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumCluster11, sumCluster1001,
        sumGaps, lastCluster, Nat.pow_zero, Nat.one_mul, popFast64_eq_popcount,
        adj101Fast64_eq_adj101Count, adj11Fast64_eq_adj11Count, adj1001Fast64_eq_adj1001Count]
      exact ⟨trivial, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
  | cons p rs ih =>
    intro c0 gs hdisj hv hlast
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨_, hgmin, hv_rs⟩ := hv
      simp only [isDisjointStrict, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      have h2g : 2 ^ gmin ≤ 2 ^ g := pow_le_pow_63 hgmin
      have hc0_2g : 2 * c0 < 2 ^ g := Nat.lt_of_lt_of_le hdisj.1 h2g
      have hc0_g : c0 < 2 ^ g := by omega
      obtain ⟨ih_pop, ih_101, ih_11, ih_1001, ih_lo, ih_hi⟩ := ih c1 gs' hdisj.2 hv_rs hlast
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumCluster11, sumCluster1001,
        sumGaps, lastCluster]
      have hpop : popcount (c0 + 2 ^ g * evalClusters c1 rs gs') =
          popFast64 c0 + sumClusterPop64 c1 rs := by
        rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_g,
          ih_pop, popFast64_eq_popcount, Nat.add_comm]
      have h101 : adj101Fast64 c0 + sumCluster101 c1 rs ≤
          adj101Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj101Fast64_eq_adj101Count]
        have hs := adj101Count_shift_superadd_63 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have h11 : adj11Fast64 c0 + sumCluster11 c1 rs ≤
          adj11Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj11Fast64_eq_adj11Count]
        have hs := adj11Count_shift_superadd_63 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have h1001 : adj1001Fast64 c0 + sumCluster1001 c1 rs ≤
          adj1001Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj1001Fast64_eq_adj1001Count]
        have hs := adj1001Count_shift_superadd_63 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have hlo : 2 ^ (g + sumGaps gs') * lastCluster c1 rs ≤
          c0 + 2 ^ g * evalClusters c1 rs gs' := by
        rw [Nat.pow_add, Nat.mul_assoc]
        have hm := Nat.mul_le_mul_left (2 ^ g) ih_lo
        omega
      have hhi : c0 + 2 ^ g * evalClusters c1 rs gs' <
          2 ^ (g + sumGaps gs') * (lastCluster c1 rs + 1) := by
        rw [Nat.pow_add, Nat.mul_assoc]
        have hm : 2 ^ g * (evalClusters c1 rs gs' + 1) ≤
            2 ^ g * (2 ^ sumGaps gs' * (lastCluster c1 rs + 1)) :=
          Nat.mul_le_mul_left (2 ^ g) ih_hi
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      exact ⟨hpop, h101, h11, h1001, hlo, hhi⟩

/-- Greedy stripping of consecutive `c0` halvings bounded by `2 ≤ gmin1`. -/
def stripEvenGap : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, remBits, gapLoss, c0, gmin1 => (remBits, gapLoss, c0, gmin1)
  | fuel + 1, remBits, gapLoss, c0, gmin1 =>
      if c0 % 2 == 0 && 2 ≤ gmin1 then
        stripEvenGap fuel (remBits - 1) (gapLoss + 1) (c0 / 2) (gmin1 - 1)
      else (remBits, gapLoss, c0, gmin1)

/-- Reflected Variable-Horizon (`1 ≤ step ≤ 9`) Symbolic `tropicalV3Pot` Drop Automaton. -/
def certifyV3Drop9 :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, step, remBits, gapLoss, rhsLB, c0, rest =>
    match splitOverlapStrict c0 rest with
    | some ((cA, rsA, dropA), (cB, rsB)) =>
      certifyV3Drop9 fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
      certifyV3Drop9 fuel step remBits gapLoss rhsLB cB rsB
    | none =>
      match rest with
      | [] =>
        if 1 ≤ remBits then true
        else if c0 % 2 == 0 then
          if c0 == 0 then false
          else certifyV3Drop9 fuel step 0 gapLoss rhsLB (c0 / 2) []
        else if 1 ≤ step then
          let lhs := 16 * bitLenFast64 c0 + 768 -
            tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0) (adj11Fast64 c0) (adj1001Fast64 c0)
          if lhs < rhsLB + 16 * gapLoss then true
          else if 9 ≤ step then false
          else certifyV3Drop9 fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
        else if 9 ≤ step then false
        else certifyV3Drop9 fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
      | (gmin1, c1) :: rs =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            let st := stripEvenGap 64 remBits gapLoss c0 gmin1
            certifyV3Drop9 fuel step st.1 st.2.1 rhsLB st.2.2.1 ((st.2.2.2, c1) :: rs)
          else
            certifyV3Drop9 fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
            certifyV3Drop9 fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
        else if 1 ≤ step then
          let cLast := lastCluster c0 ((gmin1, c1) :: rs)
          let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
          let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
          let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
          let cur1001 := sumCluster1001 c0 ((gmin1, c1) :: rs)
          let lhs := 16 * bitLenFast64 cLast + 768 -
            tropicalV3BonusFrom curPop cur101 cur11 cur1001
          if lhs < rhsLB + 16 * gapLoss then true
          else if 9 ≤ step then false
          else certifyV3Drop9 fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
            (mul3Clusters ((gmin1, c1) :: rs))
        else if 9 ≤ step then false
        else certifyV3Drop9 fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
          (mul3Clusters ((gmin1, c1) :: rs))

private theorem certifyV3Drop9_unfold
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat)) :
    certifyV3Drop9 (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      match splitOverlapStrict c0 rest with
      | some ((cA', rsA', dropA'), (cB', rsB')) =>
        certifyV3Drop9 fuel step (remBits - dropA') (gapLoss + dropA') rhsLB cA' rsA' &&
        certifyV3Drop9 fuel step remBits gapLoss rhsLB cB' rsB'
      | none =>
        match rest with
        | [] =>
          if 1 ≤ remBits then true
          else if c0 % 2 == 0 then
            if c0 == 0 then false
            else certifyV3Drop9 fuel step 0 gapLoss rhsLB (c0 / 2) []
          else if 1 ≤ step then
            let lhs := 16 * bitLenFast64 c0 + 768 -
              tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0)
                (adj11Fast64 c0) (adj1001Fast64 c0)
            if lhs < rhsLB + 16 * gapLoss then true
            else if 9 ≤ step then false
            else certifyV3Drop9 fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
          else if 9 ≤ step then false
          else certifyV3Drop9 fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
        | (gmin1, c1) :: rs =>
          if c0 % 2 == 0 then
            if 2 ≤ gmin1 then
              let st := stripEvenGap 64 remBits gapLoss c0 gmin1
              certifyV3Drop9 fuel step st.1 st.2.1 rhsLB st.2.2.1 ((st.2.2.2, c1) :: rs)
            else
              certifyV3Drop9 fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
              certifyV3Drop9 fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
          else if 1 ≤ step then
            let cLast := lastCluster c0 ((gmin1, c1) :: rs)
            let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
            let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
            let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
            let cur1001 := sumCluster1001 c0 ((gmin1, c1) :: rs)
            let lhs := 16 * bitLenFast64 cLast + 768 -
              tropicalV3BonusFrom curPop cur101 cur11 cur1001
            if lhs < rhsLB + 16 * gapLoss then true
            else if 9 ≤ step then false
            else certifyV3Drop9 fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs))
          else if 9 ≤ step then false
          else certifyV3Drop9 fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
            (mul3Clusters ((gmin1, c1) :: rs)) := rfl

private theorem lastCluster_cons_eq_63 (c0' c0 c1 : Nat) (rs : List (Nat × Nat))
    (g' g : Nat) :
    lastCluster c0' ((g', c1) :: rs) = lastCluster c0 ((g, c1) :: rs) := by
  cases rs <;> rfl

private theorem stripEvenGap_sound :
    ∀ (fuel remBits gapLoss c0 gmin1 g1 c1 : Nat) (rs : List (Nat × Nat))
      (gs' : List Nat) (initGaps step z0 : Nat),
      1 ≤ evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') →
      ValidGaps ((gmin1, c1) :: rs) (g1 :: gs') →
      remBits ≤ sumGaps (g1 :: gs') →
      sumGaps (g1 :: gs') + gapLoss = initGaps →
      oddPart (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) = iterSyracuse step z0 →
      ∃ g1' : Nat,
        let st := stripEvenGap fuel remBits gapLoss c0 gmin1
        ValidGaps ((st.2.2.2, c1) :: rs) (g1' :: gs') ∧
        st.1 ≤ sumGaps (g1' :: gs') ∧
        sumGaps (g1' :: gs') + st.2.1 = initGaps ∧
        oddPart (evalClusters st.2.2.1 ((st.2.2.2, c1) :: rs) (g1' :: gs')) = iterSyracuse step z0
  | 0, remBits, gapLoss, c0, gmin1, g1, c1, rs, gs', initGaps, step, z0,
      _, hv, hrem, hsum_eq, hoddPart =>
    ⟨g1, hv, hrem, hsum_eq, hoddPart⟩
  | fuel + 1, remBits, gapLoss, c0, gmin1, g1, c1, rs, gs', initGaps, step, z0,
      hm_pos, hv, hrem, hsum_eq, hoddPart => by
    rw [stripEvenGap]
    by_cases hcond : (c0 % 2 == 0 && 2 ≤ gmin1) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨_, hg1_le, hv_rs⟩ := hv
      obtain ⟨hev_tot, hhalf_tot⟩ :=
        evalClusters_even_halve_63 c0 gmin1 c1 rs g1 gs' hcond.1 (by omega)
      have hhalf_def :
          evalClusters (c0 / 2) ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') =
            c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := rfl
      have hhalf_pos : 1 ≤ evalClusters (c0 / 2) ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') := by
        rw [hhalf_def, ← hhalf_tot]; omega
      have hhalf_odd :
          oddPart (evalClusters (c0 / 2) ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs')) =
            iterSyracuse step z0 := by
        rw [hhalf_def, ← hhalf_tot, oddPart_half_of_even_63 _ hm_pos hev_tot]
        exact hoddPart
      have hv_next : ValidGaps ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') :=
        ⟨by omega, by omega, hv_rs⟩
      have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
        simp only [sumGaps] at hrem ⊢; omega
      have hsum_next : sumGaps ((g1 - 1) :: gs') + (gapLoss + 1) = initGaps := by
        simp only [sumGaps] at hsum_eq ⊢; omega
      exact stripEvenGap_sound fuel (remBits - 1) (gapLoss + 1) (c0 / 2) (gmin1 - 1) (g1 - 1) c1
        rs gs' initGaps step z0 hhalf_pos hv_next hrem_next hsum_next hhalf_odd
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨g1, hv, hrem, hsum_eq, hoddPart⟩

theorem certifyV3Drop9_split_eq
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
    (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat))
    (hsp : splitOverlapStrict c0 rest = some ((cA, rsA, dropA), (cB, rsB))) :
    certifyV3Drop9 (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      (certifyV3Drop9 fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
       certifyV3Drop9 fuel step remBits gapLoss rhsLB cB rsB) := by
  rw [certifyV3Drop9_unfold, hsp]

/-- Soundness of `certifyV3Drop9`: every certified tree forces `tropicalV3Pot` to drop strictly
    within `1 ≤ k ≤ 9` Syracuse steps. -/
theorem certifyV3Drop9_sound :
    ∀ (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
      (gs : List Nat) (initGaps z0 : Nat),
      certifyV3Drop9 fuel step remBits gapLoss rhsLB c0 rest = true →
      step ≤ 9 →
      z0 % 2 = 1 →
      ValidGaps rest gs →
      remBits ≤ sumGaps gs →
      sumGaps gs + gapLoss = initGaps →
      1 ≤ lastCluster c0 rest →
      oddPart (evalClusters c0 rest gs) = iterSyracuse step z0 →
      16 * initGaps + rhsLB ≤ tropicalV3Pot z0 →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ 9 ∧
        tropicalV3Pot (iterSyracuse k z0) < tropicalV3Pot z0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hcert; cases hcert
  | succ fuel ih =>
    intro step remBits gapLoss rhsLB c0 rest gs initGaps z0
      hcert hstep9 hz0_odd hv hrem hsum_eq hlast hoddPart hpot_z0
    have hiter_odd : (iterSyracuse step z0) % 2 = 1 := iterSyracuse_odd step z0 hz0_odd
    have hm_pos : 1 ≤ evalClusters c0 rest gs := by
      rcases Nat.eq_zero_or_pos (evalClusters c0 rest gs) with h0 | hpos
      · rw [h0, oddPart_zero_eq_zero_63] at hoddPart
        rw [← hoddPart] at hiter_odd; omega
      · exact hpos
    unfold certifyV3Drop9 at hcert
    cases hsp : splitOverlapStrict c0 rest with
    | some pair =>
      rcases pair with ⟨⟨cA, rsA, dropA⟩, ⟨cB, rsB⟩⟩
      simp only [hsp, Bool.and_eq_true] at hcert
      rcases splitOverlapStrict_sound_63 rest c0 gs cA rsA dropA cB rsB hsp hv hlast with
        ⟨gsA, hvA, hgapA, heqA, hlastA⟩ | ⟨gsB, hvB, hgapB, heqB, hlastB⟩
      · rw [heqA] at hoddPart
        exact ih step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA gsA initGaps z0
          hcert.1 hstep9 hz0_odd hvA (by omega) (by omega) hlastA hoddPart hpot_z0
      · rw [heqB] at hoddPart
        exact ih step remBits gapLoss rhsLB cB rsB gsB initGaps z0
          hcert.2 hstep9 hz0_odd hvB (by omega) (by omega) hlastB hoddPart hpot_z0
    | none =>
      simp only [hsp] at hcert
      have hdisj : isDisjointStrict c0 rest = true :=
        isDisjointStrict_of_splitOverlapStrict_none_63 rest c0 hsp
      cases rest with
      | nil =>
        cases gs with
        | cons _ _ => cases hv
        | nil =>
          dsimp only at hcert
          by_cases hrem1 : 1 ≤ remBits
          · simp only [sumGaps] at hrem; omega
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
                rw [oddPart_half_of_even_63 c0 hm_pos hc0_ev]
                exact hoddPart
              have hdiv_pos : 1 ≤ c0 / 2 := by
                have hm_eq : evalClusters c0 [] [] = c0 := rfl
                rw [hm_eq] at hm_pos; omega
              exact ih step 0 gapLoss rhsLB (c0 / 2) [] [] initGaps z0
                hcert hstep9 hz0_odd trivial (by omega) hsum_eq hdiv_pos hhalf hpot_z0
            · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              have hev_eq : evalClusters c0 [] [] = c0 := rfl
              rw [hev_eq, oddPart_of_odd_63 hc0_odd] at hoddPart
              have hpot_c0 : tropicalV3Pot c0 =
                  16 * bitLenFast64 c0 + 768 -
                    tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0)
                      (adj11Fast64 c0) (adj1001Fast64 c0) := by
                rw [← tropicalV3PotFast64_eq c0]; rfl
              have hsg0 : sumGaps [] = 0 := rfl
              rw [hsg0, Nat.zero_add] at hsum_eq
              by_cases h1s : 1 ≤ step
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases hlt :
                    16 * bitLenFast64 c0 + 768 -
                      tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0)
                        (adj11Fast64 c0) (adj1001Fast64 c0) < rhsLB + 16 * gapLoss
                · refine ⟨step, h1s, hstep9, ?_⟩
                  rw [← hoddPart, hpot_c0]
                  rw [← hsum_eq] at hpot_z0
                  omega
                · simp only [hlt, ↓reduceIte] at hcert
                  by_cases h9 : 9 ≤ step
                  · simp only [h9, ↓reduceIte] at hcert; cases hcert
                  · simp only [h9, ↓reduceIte] at hcert
                    have hnext : oddPart (evalClusters (3 * c0 + 1) [] []) =
                        iterSyracuse (step + 1) z0 := by
                      change oddPart (3 * c0 + 1) = iterSyracuse (step + 1) z0
                      rw [hoddPart, iterSyracuse_add step 1 z0]; rfl
                    exact ih (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) [] [] initGaps z0
                      hcert (by omega) hz0_odd trivial (by omega) (by simpa [hsg0] using hsum_eq)
                      (by simp [lastCluster]) hnext hpot_z0
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases h9 : 9 ≤ step
                · simp only [h9, ↓reduceIte] at hcert; cases hcert
                · simp only [h9, ↓reduceIte] at hcert
                  have hnext : oddPart (evalClusters (3 * c0 + 1) [] []) =
                      iterSyracuse (step + 1) z0 := by
                    change oddPart (3 * c0 + 1) = iterSyracuse (step + 1) z0
                    rw [hoddPart, iterSyracuse_add step 1 z0]; rfl
                  exact ih (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) [] [] initGaps z0
                    hcert (by omega) hz0_odd trivial (by omega) (by simpa [hsg0] using hsum_eq)
                    (by simp [lastCluster]) hnext hpot_z0
      | cons p rs =>
        rcases p with ⟨gmin1, c1⟩
        cases gs with
        | nil => cases hv
        | cons g1 gs' =>
          obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
          rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
          · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
            simp only [hbeq, ↓reduceIte] at hcert
            obtain ⟨hev_tot, hhalf_tot⟩ :=
              evalClusters_even_halve_63 c0 gmin1 c1 rs g1 gs' hc0_ev (by omega)
            have hhalf_odd :
                oddPart (c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs') =
                  iterSyracuse step z0 := by
              rw [← hhalf_tot, oddPart_half_of_even_63 _ hm_pos hev_tot]
              exact hoddPart
            by_cases hg2 : 2 ≤ gmin1
            · simp only [hg2, ↓reduceIte] at hcert
              obtain ⟨g1', hv_st, hrem_st, hsum_st, hodd_st⟩ :=
                stripEvenGap_sound 64 remBits gapLoss c0 gmin1 g1 c1 rs gs' initGaps step z0
                  hm_pos ⟨hg1_pos, hg1_le, hv_rs⟩ hrem hsum_eq hoddPart
              have hlast_st : 1 ≤ lastCluster
                  (stripEvenGap 64 remBits gapLoss c0 gmin1).2.2.1
                  (((stripEvenGap 64 remBits gapLoss c0 gmin1).2.2.2, c1) :: rs) := by
                rw [lastCluster_cons_eq_63 _ c0 c1 rs _ gmin1]
                exact hlast
              exact ih step (stripEvenGap 64 remBits gapLoss c0 gmin1).1
                (stripEvenGap 64 remBits gapLoss c0 gmin1).2.1 rhsLB
                (stripEvenGap 64 remBits gapLoss c0 gmin1).2.2.1
                (((stripEvenGap 64 remBits gapLoss c0 gmin1).2.2.2, c1) :: rs)
                (g1' :: gs') initGaps z0
                hcert hstep9 hz0_odd hv_st hrem_st hsum_st hlast_st hodd_st hpot_z0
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
                  | cons _ _ =>
                    cases gs' with
                    | nil => cases hv_rs
                    | cons _ _ => simp only [evalClusters]; omega
                have hrem_next : remBits - 1 ≤ sumGaps gs' := by
                  simp only [sumGaps, hg1_eq] at hrem; omega
                have hsum_next : sumGaps gs' + (gapLoss + 1) = initGaps := by
                  simp only [sumGaps, hg1_eq] at hsum_eq; omega
                have hlast_next : 1 ≤ lastCluster (c0 / 2 + c1) rs := by
                  cases rs with
                  | nil =>
                    have hc1_pos : 1 ≤ c1 := hlast
                    simp only [lastCluster]; omega
                  | cons _ _ => exact hlast
                rw [← hnext_ev] at hhalf_odd
                exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs gs' initGaps z0
                  hcert.1 hstep9 hz0_odd hv_rs hrem_next hsum_next hlast_next hhalf_odd hpot_z0
              · have hv_next : ValidGaps ((1, c1) :: rs) ((g1 - 1) :: gs') :=
                  ⟨by omega, by omega, hv_rs⟩
                have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
                  simp only [sumGaps] at hrem ⊢; omega
                have hsum_next : sumGaps ((g1 - 1) :: gs') + (gapLoss + 1) = initGaps := by
                  simp only [sumGaps] at hsum_eq ⊢; omega
                exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                  ((1, c1) :: rs) ((g1 - 1) :: gs') initGaps z0
                  hcert.2 hstep9 hz0_odd hv_next hrem_next hsum_next hlast hhalf_odd hpot_z0
          · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
            have hev_odd :
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 1 :=
              evalClusters_odd_of_c0_odd_63 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                ⟨hg1_pos, hg1_le, hv_rs⟩
            have hev_eq :
                evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') = iterSyracuse step z0 := by
              rw [← oddPart_of_odd_63 hev_odd]
              exact hoddPart
            obtain ⟨hpop_eq, h101_le, h11_le, h1001_le, hlo_ev, hhi_ev⟩ :=
              strict_disjoint_invariants_63 ((gmin1, c1) :: rs) c0 (g1 :: gs') hdisj
                ⟨hg1_pos, hg1_le, hv_rs⟩ hlast
            have hbl_eq : bitLen (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
                sumGaps (g1 :: gs') + bitLen (lastCluster c0 ((gmin1, c1) :: rs)) :=
              bitLen_of_gap_bracket_63 (sumGaps (g1 :: gs')) (lastCluster c0 ((gmin1, c1) :: rs))
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) hlast hlo_ev hhi_ev
            have hbonus_mono :
                tropicalV3BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                  (sumCluster101 c0 ((gmin1, c1) :: rs))
                  (sumCluster11 c0 ((gmin1, c1) :: rs))
                  (sumCluster1001 c0 ((gmin1, c1) :: rs)) ≤
                tropicalV3BonusFrom
                  (popcount (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj101Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj11Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj1001Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs'))) := by
              rw [hpop_eq]
              exact tropicalV3BonusFrom_mono (Nat.le_refl _) h101_le h11_le h1001_le
            have hpot_ub :
                tropicalV3Pot (iterSyracuse step z0) ≤
                  16 * sumGaps (g1 :: gs') +
                    (16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 768 -
                      tropicalV3BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                        (sumCluster101 c0 ((gmin1, c1) :: rs))
                        (sumCluster11 c0 ((gmin1, c1) :: rs))
                        (sumCluster1001 c0 ((gmin1, c1) :: rs))) := by
              rw [← hev_eq]
              unfold tropicalV3Pot
              rw [hbl_eq, bitLenFast64_eq_bitLen]
              omega
            have hdist : 16 * initGaps = 16 * sumGaps (g1 :: gs') + 16 * gapLoss := by
              rw [← hsum_eq, Nat.mul_add]
            by_cases h1s : 1 ≤ step
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases hlt :
                  16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 768 -
                    tropicalV3BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                      (sumCluster101 c0 ((gmin1, c1) :: rs))
                      (sumCluster11 c0 ((gmin1, c1) :: rs))
                      (sumCluster1001 c0 ((gmin1, c1) :: rs)) < rhsLB + 16 * gapLoss
              · refine ⟨step, h1s, hstep9, ?_⟩
                omega
              · simp only [hlt, ↓reduceIte] at hcert
                by_cases h9 : 9 ≤ step
                · simp only [h9, ↓reduceIte] at hcert; cases hcert
                · simp only [h9, ↓reduceIte] at hcert
                  obtain ⟨hv_next, hstep_eq⟩ :=
                    evalClusters_odd_step_63 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                      ⟨hg1_pos, hg1_le, hv_rs⟩
                  have hoddPart' :
                      oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                        (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                    rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                    rfl
                  have hlast' := lastCluster_pos_mul3_63 ((gmin1, c1) :: rs) c0 hlast
                  exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                    (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                    hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases h9 : 9 ≤ step
              · simp only [h9, ↓reduceIte] at hcert; cases hcert
              · simp only [h9, ↓reduceIte] at hcert
                obtain ⟨hv_next, hstep_eq⟩ :=
                  evalClusters_odd_step_63 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                    ⟨hg1_pos, hg1_le, hv_rs⟩
                have hoddPart' :
                    oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                      (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                  rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                  rfl
                have hlast' := lastCluster_pos_mul3_63 ((gmin1, c1) :: rs) c0 hlast
                exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                  (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                  hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0

/-- **Hard-Wall Triage (`popcount = 11`, `201,334,303 > 2^27`):**
    `tropicalV3Pot` strictly increases across ALL `1 ≤ k ≤ 8` Syracuse steps
    (`[+14, +4, +18, +34, +4, +6, +2, +6]`) and strictly drops by `-24` at `k = 9`. -/
theorem tropicalV3Pot_fails_k8_on_201334303_and_drops_k9 :
    let n := 201334303
    134217728 < n ∧ n % 2 = 1 ∧ popcount n = 11 ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 8 → tropicalV3Pot n < tropicalV3Pot (iterSyracuse k n)) ∧
    tropicalV3Pot (iterSyracuse 9 n) < tropicalV3Pot n := by
  intro n
  have hpop : popcount n = 11 := by rw [← popFast64_eq_popcount]; decide
  have hs1 : syracuseStep 201334303 = 302001455 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs2 : syracuseStep 302001455 = 453002183 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs3 : syracuseStep 453002183 = 679503275 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs4 : syracuseStep 679503275 = 1019254913 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs5 : syracuseStep 1019254913 = 764441185 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 2) (by decide) (by decide)
  have hs6 : syracuseStep 764441185 = 573330889 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 2) (by decide) (by decide)
  have hs7 : syracuseStep 573330889 = 429998167 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 2) (by decide) (by decide)
  have hs8 : syracuseStep 429998167 = 644997251 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs9 : syracuseStep 644997251 = 967495877 :=
    syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hit1 : iterSyracuse 1 n = 302001455 := hs1
  have hit2 : iterSyracuse 2 n = 453002183 := by change syracuseStep (iterSyracuse 1 n) = _; rw [hit1, hs2]
  have hit3 : iterSyracuse 3 n = 679503275 := by change syracuseStep (iterSyracuse 2 n) = _; rw [hit2, hs3]
  have hit4 : iterSyracuse 4 n = 1019254913 := by change syracuseStep (iterSyracuse 3 n) = _; rw [hit3, hs4]
  have hit5 : iterSyracuse 5 n = 764441185 := by change syracuseStep (iterSyracuse 4 n) = _; rw [hit4, hs5]
  have hit6 : iterSyracuse 6 n = 573330889 := by change syracuseStep (iterSyracuse 5 n) = _; rw [hit5, hs6]
  have hit7 : iterSyracuse 7 n = 429998167 := by change syracuseStep (iterSyracuse 6 n) = _; rw [hit6, hs7]
  have hit8 : iterSyracuse 8 n = 644997251 := by change syracuseStep (iterSyracuse 7 n) = _; rw [hit7, hs8]
  have hit9 : iterSyracuse 9 n = 967495877 := by change syracuseStep (iterSyracuse 8 n) = _; rw [hit8, hs9]
  refine ⟨by decide, by decide, hpop, ?_, ?_⟩
  · intro k hk1 hk8
    rw [← tropicalV3PotFast64_eq n]
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hit1, ← tropicalV3PotFast64_eq]; decide
    · rw [hit2, ← tropicalV3PotFast64_eq]; decide
    · rw [hit3, ← tropicalV3PotFast64_eq]; decide
    · rw [hit4, ← tropicalV3PotFast64_eq]; decide
    · rw [hit5, ← tropicalV3PotFast64_eq]; decide
    · rw [hit6, ← tropicalV3PotFast64_eq]; decide
    · rw [hit7, ← tropicalV3PotFast64_eq]; decide
    · rw [hit8, ← tropicalV3PotFast64_eq]; decide
  · rw [hit9, ← tropicalV3PotFast64_eq 967495877, ← tropicalV3PotFast64_eq n]
    decide

/-- **Hard-Wall Triage (`popcount = 12`, `218,104,767 > 2^27`):**
    `tropicalV3Pot` strictly increases across ALL `1 ≤ k ≤ 11` Syracuse steps before dropping `-54` at `k = 12`. -/
theorem tropicalV3Pot_fails_k11_on_218104767_and_drops_k12 :
    let n := 218104767
    134217728 < n ∧ n % 2 = 1 ∧ popcount n = 12 ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 11 → tropicalV3Pot n < tropicalV3Pot (iterSyracuse k n)) ∧
    tropicalV3Pot (iterSyracuse 12 n) < tropicalV3Pot n := by
  intro n
  have hpop : popcount n = 12 := by rw [← popFast64_eq_popcount]; decide
  have hs1  : syracuseStep 218104767 = 327157151 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs2  : syracuseStep 327157151 = 490735727 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs3  : syracuseStep 490735727 = 736103591 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs4  : syracuseStep 736103591 = 1104155387 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs5  : syracuseStep 1104155387 = 1656233081 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs6  : syracuseStep 1656233081 = 1242174811 := syracuseStep_eq_of_two_pow_mul_63 (v := 2) (by decide) (by decide)
  have hs7  : syracuseStep 1242174811 = 1863262217 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs8  : syracuseStep 1863262217 = 1397446663 := syracuseStep_eq_of_two_pow_mul_63 (v := 2) (by decide) (by decide)
  have hs9  : syracuseStep 1397446663 = 2096169995 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs10 : syracuseStep 2096169995 = 3144254993 := syracuseStep_eq_of_two_pow_mul_63 (v := 1) (by decide) (by decide)
  have hs11 : syracuseStep 3144254993 = 2358191245 := syracuseStep_eq_of_two_pow_mul_63 (v := 2) (by decide) (by decide)
  have hs12 : syracuseStep 2358191245 = 884321717 := syracuseStep_eq_of_two_pow_mul_63 (v := 3) (by decide) (by decide)
  have hit1  : iterSyracuse 1 n = 327157151 := hs1
  have hit2  : iterSyracuse 2 n = 490735727 := by change syracuseStep (iterSyracuse 1 n) = _; rw [hit1, hs2]
  have hit3  : iterSyracuse 3 n = 736103591 := by change syracuseStep (iterSyracuse 2 n) = _; rw [hit2, hs3]
  have hit4  : iterSyracuse 4 n = 1104155387 := by change syracuseStep (iterSyracuse 3 n) = _; rw [hit3, hs4]
  have hit5  : iterSyracuse 5 n = 1656233081 := by change syracuseStep (iterSyracuse 4 n) = _; rw [hit4, hs5]
  have hit6  : iterSyracuse 6 n = 1242174811 := by change syracuseStep (iterSyracuse 5 n) = _; rw [hit5, hs6]
  have hit7  : iterSyracuse 7 n = 1863262217 := by change syracuseStep (iterSyracuse 6 n) = _; rw [hit6, hs7]
  have hit8  : iterSyracuse 8 n = 1397446663 := by change syracuseStep (iterSyracuse 7 n) = _; rw [hit7, hs8]
  have hit9  : iterSyracuse 9 n = 2096169995 := by change syracuseStep (iterSyracuse 8 n) = _; rw [hit8, hs9]
  have hit10 : iterSyracuse 10 n = 3144254993 := by change syracuseStep (iterSyracuse 9 n) = _; rw [hit9, hs10]
  have hit11 : iterSyracuse 11 n = 2358191245 := by change syracuseStep (iterSyracuse 10 n) = _; rw [hit10, hs11]
  have hit12 : iterSyracuse 12 n = 884321717 := by change syracuseStep (iterSyracuse 11 n) = _; rw [hit11, hs12]
  refine ⟨by decide, by decide, hpop, ?_, ?_⟩
  · intro k hk1 hk11
    rw [← tropicalV3PotFast64_eq n]
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hit1, ← tropicalV3PotFast64_eq]; decide
    · rw [hit2, ← tropicalV3PotFast64_eq]; decide
    · rw [hit3, ← tropicalV3PotFast64_eq]; decide
    · rw [hit4, ← tropicalV3PotFast64_eq]; decide
    · rw [hit5, ← tropicalV3PotFast64_eq]; decide
    · rw [hit6, ← tropicalV3PotFast64_eq]; decide
    · rw [hit7, ← tropicalV3PotFast64_eq]; decide
    · rw [hit8, ← tropicalV3PotFast64_eq]; decide
    · rw [hit9, ← tropicalV3PotFast64_eq]; decide
    · rw [hit10, ← tropicalV3PotFast64_eq]; decide
    · rw [hit11, ← tropicalV3PotFast64_eq]; decide
  · rw [hit12, ← tropicalV3PotFast64_eq 884321717, ← tropicalV3PotFast64_eq n]
    decide

end CollatzLean
