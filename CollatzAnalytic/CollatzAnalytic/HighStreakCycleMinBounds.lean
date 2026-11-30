/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.MacroClusterCycleExclusion

/-!
# High-Streak (`65 ≤ l₁ ≤ 128` & `∀ l₁ ≥ 65`) Multi-Cluster Cycle-Minimum Bounds (Phase 78, Direction 3 Side A)

Extends `MacroClusterCycleExclusion` to high trailing-`1`-run cycle minima `x₀ = (2^l₁ - 1) + 2^G * U`:

1. **64-Entry High-Streak Reflected Certificate (`65 ≤ l₁ ≤ 128`, `G_req ≤ 499 < 5 * l₁`):**
   Using fuel-bounded `val2AndOddAux256` (`m < 2^256`; max `3*c + 1` bit-length across `65..128`
   is `204 < 256`) and 16 plain `by decide` batches (zero `ofReduceBool`):
   - `macro_multiCluster_drop_65_128` & `macro_multiCluster_drop_65_128_ratio`: strict drop in
     `≤ 313` Syracuse steps whenever `65 ≤ l₁ ≤ 128`, `1 ≤ U`, and `5 * l₁ ≤ G` (or `499 ≤ G`).
   - `cycle_min_multiCluster_gap_lt_500_le_128`: for ALL `1 ≤ l₁ ≤ 128`, any multi-cluster cycle
     minimum satisfies `G < 500`.
   - `cycle_min_high_l1_ratio_lt_five_65_128`: for `65 ≤ l₁ ≤ 128`, every cycle minimum satisfies
     `G < 5 * l₁`, hence binary zero-gap `g₁ = G - l₁ < 4 * l₁` (`g₁ / l₁ < 4`).
2. **Unbounded Symbolic `∀ l₁ ≥ 65` Envelope & `κ = 14` Clamp:**
   - `iterSyracuse_rising_streak_strict_mono`: `l₁ - 1` rising steps from `(2^l₁ - 1) + 2^G * U`
     (`l₁ < G`, `1 ≤ U`, `U` odd) satisfy `2^(l₁ - 1) * (x_{l₁ - 1} + 1) = 3^(l₁ - 1) * (x₀ + 1)`
     and `x₀ < x_t` for `1 ≤ t ≤ l₁ - 1`.
   - `cycle_min_rising_streak_period_and_halving_bound`: forces cycle length `l₁ ≤ p` and
     `3^l₁ < 2^sumSyracuseVal p x₀`.
   - `cycle_min_high_l1_archimedean_clamp`: combines `2^G < x₀` with
     `CycleMinClusterExclusion.cycle_min_tight_archimedean_clamp` (`3 * 2^G + 1 ≤ A * (15·10^55 * S^14 + 1)`).
-/

namespace CollatzAnalytic.HighStreakCycleMinBounds

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleMinClusterExclusion
open CollatzAnalytic.MacroClusterCycleExclusion

/-! ## 1. 256-bit fuel-bounded evaluator and `65 ≤ l₁ ≤ 128` reflected certificate -/

private def val2AndOddAux256 : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, acc, m => (acc, m)
  | fuel + 1, acc, m =>
    if m = 0 ∨ m % 2 = 1 then (acc, m)
    else val2AndOddAux256 fuel (acc + 1) (m / 2)

private theorem val2AndOddAux256_spec :
    ∀ (fuel acc m : ℕ), 1 ≤ m → m < 2 ^ fuel →
      2 ^ ((val2AndOddAux256 fuel acc m).1 - acc) * (val2AndOddAux256 fuel acc m).2 = m ∧
      acc ≤ (val2AndOddAux256 fuel acc m).1 ∧
      (val2AndOddAux256 fuel acc m).2 % 2 = 1
  | 0, acc, m, hm, hlt => by simp at hlt; omega
  | fuel + 1, acc, m, hm, hlt => by
    rw [val2AndOddAux256]
    by_cases hbase : m = 0 ∨ m % 2 = 1
    · rcases hbase with rfl | hodd
      · omega
      · simp [hodd]
    · simp only [hbase, ↓reduceIte]
      have hev : m % 2 = 0 := by omega
      have hdiv_pos : 1 ≤ m / 2 := by omega
      have hdiv_lt : m / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      obtain ⟨hpow, _, hodd⟩ := val2AndOddAux256_spec fuel (acc + 1) (m / 2) hdiv_pos hdiv_lt
      refine ⟨?_, by omega, hodd⟩
      have hsub : (val2AndOddAux256 fuel (acc + 1) (m / 2)).1 - acc =
          ((val2AndOddAux256 fuel (acc + 1) (m / 2)).1 - (acc + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_right_comm, hpow]
      omega

private theorem val2_odd_local256 (m : ℕ) (hm : m % 2 = 1) : val2 m = 0 := by
  rw [val2]
  have hne : ¬ (0 < m ∧ m % 2 = 0) := by omega
  simp [hne]

private theorem val2_two_pow_mul_odd256 :
    ∀ (v t : ℕ), t % 2 = 1 → val2 (2 ^ v * t) = v
  | 0, t, ht => by simpa using val2_odd_local256 t ht
  | v + 1, t, ht => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte]
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [hdiv, val2_two_pow_mul_odd256 v t ht]

private theorem val2AndOddAux256_eq (fuel m : ℕ) (hm : 1 ≤ m) (hlt : m < 2 ^ fuel) :
    (val2AndOddAux256 fuel 0 m).1 = val2 m ∧ (val2AndOddAux256 fuel 0 m).2 = oddPart m := by
  obtain ⟨hpow, _, hodd⟩ := val2AndOddAux256_spec fuel 0 m hm hlt
  simp only [Nat.sub_zero] at hpow
  have hv : val2 m = (val2AndOddAux256 fuel 0 m).1 := by
    conv_lhs => rw [← hpow]
    exact val2_two_pow_mul_odd256 _ _ hodd
  have hspec := two_pow_val2_mul_oddPart m hm
  rw [hv] at hspec
  have hp : 0 < 2 ^ (val2AndOddAux256 fuel 0 m).1 := Nat.one_le_pow _ _ (by decide)
  exact ⟨hv.symm, Nat.eq_of_mul_eq_mul_left hp (hpow.trans hspec.symm)⟩

set_option exponentiation.threshold 1024 in
/-- Simulate `j` steps checking every intermediate `3 * c + 1 < 2 ^ 256` (max across `65..128` is
`204` bits) and final drop condition for `macro_tape_isolated_drop`. -/
def checkHighMacroEntryAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, c0, c, sVal, gReq, jOrig =>
    decide (1 ≤ jOrig) &&
    decide (sVal < gReq) &&
    decide (3 ^ jOrig < 2 ^ sVal) &&
    decide (c + 2 ^ (gReq - sVal) * 3 ^ jOrig < c0 + 2 ^ gReq)
  | rem + 1, c0, c, sVal, gReq, jOrig =>
    let m := 3 * c + 1
    if m < 2 ^ 256 then
      let res := val2AndOddAux256 256 0 m
      checkHighMacroEntryAux rem c0 res.2 (sVal + res.1) gReq jOrig
    else false

set_option exponentiation.threshold 1024 in
private theorem checkHighMacroEntryAux_sound :
    ∀ (rem c0 c sVal gReq jOrig t : ℕ),
      c = iterSyracuse t c0 → sVal = sumSyracuseVal t c0 →
      c % 2 = 1 → 1 ≤ c →
      checkHighMacroEntryAux rem c0 c sVal gReq jOrig = true →
      1 ≤ jOrig ∧
      sumSyracuseVal (t + rem) c0 < gReq ∧
      3 ^ jOrig < 2 ^ sumSyracuseVal (t + rem) c0 ∧
      iterSyracuse (t + rem) c0 + 2 ^ (gReq - sumSyracuseVal (t + rem) c0) * 3 ^ jOrig < c0 + 2 ^ gReq
  | 0, c0, c, sVal, gReq, jOrig, t, hc, hs, _, _, hchk => by
    subst hc hs
    simp only [checkHighMacroEntryAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩
  | rem + 1, c0, c, sVal, gReq, jOrig, t, hc, hs, _, _, hchk => by
    unfold checkHighMacroEntryAux at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hlt
      have hm_pos : 1 ≤ 3 * c + 1 := by omega
      obtain ⟨hv_eq, hnxt_eq⟩ := val2AndOddAux256_eq 256 (3 * c + 1) hm_pos hlt
      have hnxt_iter : syracuseStep c = iterSyracuse (t + 1) c0 := by
        rw [hc, iterSyracuse_add t 1 c0]; rfl
      have hs_succ : sVal + syracuseVal c = sumSyracuseVal (t + 1) c0 := by
        rw [hs, hc, sumSyracuseVal_succ]
      have hnxt_odd : syracuseStep c % 2 = 1 := oddPart_odd (3 * c + 1) (by omega)
      have hnxt_pos : 1 ≤ syracuseStep c := oddPart_pos (3 * c + 1) (by omega)
      change checkHighMacroEntryAux rem c0 (val2AndOddAux256 256 0 (3 * c + 1)).2
        (sVal + (val2AndOddAux256 256 0 (3 * c + 1)).1) gReq jOrig = true at hchk
      rw [hv_eq, hnxt_eq] at hchk
      have ih := checkHighMacroEntryAux_sound rem c0 (syracuseStep c) (sVal + syracuseVal c)
        gReq jOrig (t + 1) hnxt_iter hs_succ hnxt_odd hnxt_pos hchk
      rwa [show t + 1 + rem = t + (rem + 1) by omega] at ih
    · contradiction

/-- Exact 64-entry `(l1, (j_drop, G_req))` certificate for `65 ≤ l1 ≤ 128`, synthesized in
`simulations/discovery/closed_cycle_stokes_and_high_l1_lab.py` (`max_j = 313`, `max_G_req = 499 < 5 * l1`). -/
def macroDropTable65_128 : List (ℕ × ℕ × ℕ) :=
  [(65, (155, 247)), (66, (155, 248)), (67, (131, 214)), (68, (131, 215)),
   (69, (186, 297)), (70, (185, 295)), (71, (169, 269)), (72, (169, 270)),
   (73, (169, 271)), (74, (154, 246)), (75, (192, 308)), (76, (192, 309)),
   (77, (154, 249)), (78, (154, 250)), (79, (143, 228)), (80, (141, 225)),
   (81, (190, 304)), (82, (188, 299)), (83, (186, 296)), (84, (186, 297)),
   (85, (184, 293)), (86, (183, 292)), (87, (238, 383)), (88, (238, 384)),
   (89, (273, 438)), (90, (244, 388)), (91, (174, 277)), (92, (174, 278)),
   (93, (234, 372)), (94, (234, 373)), (95, (233, 371)), (96, (233, 372)),
   (97, (229, 364)), (98, (229, 365)), (99, (229, 366)), (100, (229, 367)),
   (101, (228, 365)), (102, (227, 361)), (103, (195, 311)), (104, (193, 307)),
   (105, (193, 308)), (106, (193, 309)), (107, (270, 431)), (108, (269, 428)),
   (109, (214, 344)), (110, (214, 345)), (111, (214, 346)), (112, (210, 334)),
   (113, (313, 498)), (114, (313, 499)), (115, (310, 493)), (116, (309, 491)),
   (117, (241, 384)), (118, (239, 380)), (119, (292, 464)), (120, (292, 465)),
   (121, (238, 381)), (122, (237, 377)), (123, (235, 374)), (124, (235, 375)),
   (125, (297, 472)), (126, (296, 471)), (127, (295, 469)), (128, (295, 470))]

set_option exponentiation.threshold 1024 in
def checkHighOneEntry (e : ℕ × ℕ × ℕ) : Bool :=
  decide (65 ≤ e.1) && decide (e.2.2 ≤ 499) && decide (e.2.2 < 5 * e.1) &&
    decide (e.2.1 ≤ 313) &&
    checkHighMacroEntryAux e.2.1 (2 ^ e.1 - 1) (2 ^ e.1 - 1) 0 e.2.2 e.2.1

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_01 : ((macroDropTable65_128.drop 0).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_02 : ((macroDropTable65_128.drop 4).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_03 : ((macroDropTable65_128.drop 8).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_04 : ((macroDropTable65_128.drop 12).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_05 : ((macroDropTable65_128.drop 16).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_06 : ((macroDropTable65_128.drop 20).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_07 : ((macroDropTable65_128.drop 24).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_08 : ((macroDropTable65_128.drop 28).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_09 : ((macroDropTable65_128.drop 32).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_10 : ((macroDropTable65_128.drop 36).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_11 : ((macroDropTable65_128.drop 40).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_12 : ((macroDropTable65_128.drop 44).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_13 : ((macroDropTable65_128.drop 48).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_14 : ((macroDropTable65_128.drop 52).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_15 : ((macroDropTable65_128.drop 56).take 4).all checkHighOneEntry = true := by decide
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem check_hi_batch_16 : ((macroDropTable65_128.drop 60).take 4).all checkHighOneEntry = true := by decide

private theorem check_all_65_128 : macroDropTable65_128.all checkHighOneEntry = true := by
  have h1 : macroDropTable65_128 =
      (macroDropTable65_128.drop 0).take 4 ++ (macroDropTable65_128.drop 4).take 4 ++
      (macroDropTable65_128.drop 8).take 4 ++ (macroDropTable65_128.drop 12).take 4 ++
      (macroDropTable65_128.drop 16).take 4 ++ (macroDropTable65_128.drop 20).take 4 ++
      (macroDropTable65_128.drop 24).take 4 ++ (macroDropTable65_128.drop 28).take 4 ++
      (macroDropTable65_128.drop 32).take 4 ++ (macroDropTable65_128.drop 36).take 4 ++
      (macroDropTable65_128.drop 40).take 4 ++ (macroDropTable65_128.drop 44).take 4 ++
      (macroDropTable65_128.drop 48).take 4 ++ (macroDropTable65_128.drop 52).take 4 ++
      (macroDropTable65_128.drop 56).take 4 ++ (macroDropTable65_128.drop 60).take 4 := by decide
  rw [h1]
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨check_hi_batch_01, check_hi_batch_02⟩, check_hi_batch_03⟩, check_hi_batch_04⟩,
    check_hi_batch_05⟩, check_hi_batch_06⟩, check_hi_batch_07⟩, check_hi_batch_08⟩,
    check_hi_batch_09⟩, check_hi_batch_10⟩, check_hi_batch_11⟩, check_hi_batch_12⟩,
    check_hi_batch_13⟩, check_hi_batch_14⟩, check_hi_batch_15⟩, check_hi_batch_16⟩

private theorem keys_65_128 : macroDropTable65_128.map Prod.fst = List.range' 65 64 := by decide

private theorem exists_entry_65_128 (l1 : ℕ) (hl65 : 65 ≤ l1) (hl128 : l1 ≤ 128) :
    ∃ j g, (l1, (j, g)) ∈ macroDropTable65_128 ∧
      g ≤ 499 ∧ g < 5 * l1 ∧ j ≤ 313 ∧ checkHighOneEntry (l1, (j, g)) = true := by
  have hmem : l1 ∈ List.range' 65 64 := List.mem_range'.mpr ⟨l1 - 65, by omega, by omega⟩
  rw [← keys_65_128, List.mem_map] at hmem
  rcases hmem with ⟨e, he_mem, rfl⟩
  have hok : checkHighOneEntry e = true := (List.all_eq_true.mp check_all_65_128) e he_mem
  have hcp : e.2.2 ≤ 499 ∧ e.2.2 < 5 * e.1 ∧ e.2.1 ≤ 313 := by
    unfold checkHighOneEntry at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1.1.2, hok.1.1.2, hok.1.2⟩
  exact ⟨e.2.1, e.2.2, he_mem, hcp.1, hcp.2.1, hcp.2.2, hok⟩

private theorem drop_of_checkHighOneEntry (l1 j g_req G U : ℕ)
    (hl1 : 1 ≤ l1) (hU : 1 ≤ U) (hGG : g_req ≤ G)
    (hok : checkHighOneEntry (l1, (j, g_req)) = true) :
    ∃ k, 1 ≤ k ∧ k ≤ 313 ∧ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U) < (2 ^ l1 - 1) + 2 ^ G * U := by
  unfold checkHighOneEntry at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hc0_pos : 1 ≤ 2 ^ l1 - 1 := by
    have : 2 ≤ 2 ^ l1 := Nat.le_self_pow (by omega) 2
    omega
  have hc0_odd : (2 ^ l1 - 1) % 2 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, l1 = k + 1 := ⟨l1 - 1, by omega⟩
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  obtain ⟨hj1, hsum, hpow, hdrop1⟩ :=
    checkHighMacroEntryAux_sound j (2 ^ l1 - 1) (2 ^ l1 - 1) 0 g_req j 0
      rfl rfl hc0_odd hc0_pos hok.2
  simp only [Nat.zero_add] at hsum hpow hdrop1
  exact ⟨j, hj1, hok.1.2,
    macro_tape_isolated_drop (2 ^ l1 - 1) j g_req G U hj1 hU hGG hsum hpow hdrop1⟩

/-- **Multi-cluster macro drop (`65 ≤ l1 ≤ 128`, `499 ≤ G` or `5 * l1 ≤ G`):**
Every positive odd integer `(2^l1 - 1) + 2^G * U` with `65 ≤ l1 ≤ 128`, `1 ≤ U`, and
either `499 ≤ G` or `5 * l1 ≤ G` drops strictly within `≤ 313` Syracuse steps. -/
theorem macro_multiCluster_drop_65_128 (l1 G U : ℕ)
    (hl65 : 65 ≤ l1) (hl128 : l1 ≤ 128) (hG : 499 ≤ G ∨ 5 * l1 ≤ G) (hU : 1 ≤ U) :
    ∃ j, 1 ≤ j ∧ j ≤ 313 ∧ iterSyracuse j ((2 ^ l1 - 1) + 2 ^ G * U) < (2 ^ l1 - 1) + 2 ^ G * U := by
  obtain ⟨j, g_req, _, hg499, hg5, _, hok⟩ := exists_entry_65_128 l1 hl65 hl128
  have hGG : g_req ≤ G := by
    rcases hG with h499 | h5l
    · exact le_trans hg499 h499
    · exact le_trans hg5.le h5l
  exact drop_of_checkHighOneEntry l1 j g_req G U (by omega) hU hGG hok

/-- **Extended Gap Cap (`1 ≤ l1 ≤ 128`):** Every multi-cluster Syracuse cycle minimum with trailing
`1`-run `1 ≤ l1 ≤ 128` satisfies `G < 500`. -/
theorem cycle_min_multiCluster_gap_lt_500_le_128 (l1 G U p : ℕ)
    (hl1 : 1 ≤ l1) (hl128 : l1 ≤ 128) (hU : 1 ≤ U) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U)) :
    G < 500 := by
  by_cases hl64 : l1 ≤ 64
  · exact lt_trans (cycle_min_multiCluster_gap_lt_266 l1 G U p hl1 hl64 hU hp hcyc hmin) (by decide)
  · by_contra hge
    obtain ⟨j, _, _, hlt⟩ := macro_multiCluster_drop_65_128 l1 G U (by omega) hl128 (Or.inl (by omega)) hU
    have := hmin j
    omega

/-- **High-`l1` Gap Ratio Cap (`65 ≤ l1 ≤ 128`):** Every multi-cluster Syracuse cycle minimum with
`65 ≤ l1 ≤ 128` satisfies `G < 5 * l1` (so the binary zero gap `g1 = G - l1` satisfies `g1 < 4 * l1`,
i.e. `g1 / l1 < 4`). -/
theorem cycle_min_high_l1_ratio_lt_five_65_128 (l1 G U p : ℕ)
    (hl65 : 65 ≤ l1) (hl128 : l1 ≤ 128) (hU : 1 ≤ U) (_hp : 1 ≤ p)
    (_hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U)) :
    G < 5 * l1 := by
  by_contra hge
  obtain ⟨j, _, _, hlt⟩ :=
    macro_multiCluster_drop_65_128 l1 G U hl65 hl128 (Or.inr (by omega)) hU
  have := hmin j
  omega

/-! ## 2. Unbounded symbolic `∀ l₁` rising-streak envelope & `κ = 14` Archimedean clamp -/

private theorem syracuseStep_two_pow_mul_sub_one_78 (j q : ℕ) (hq : q % 2 = 1) :
    syracuseStep (2 ^ (j + 2) * q - 1) = 2 ^ (j + 1) * (3 * q) - 1 := by
  set A := 2 ^ (j + 1) * q
  have hA_pos : 1 ≤ A := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
  have h2A : 2 ^ (j + 2) * q = 2 * A := by dsimp [A]; rw [Nat.pow_succ]; ring
  have h3A : 2 ^ (j + 1) * (3 * q) = 3 * A := by dsimp [A]; ring
  have hA_ev : A % 2 = 0 := by
    dsimp [A]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
  have hodd : (3 * A - 1) % 2 = 1 := by omega
  have hfact : 3 * (2 * A - 1) + 1 = 2 ^ 1 * (3 * A - 1) := by omega
  unfold syracuseStep
  rw [h2A, h3A, hfact, oddPart_two_pow_mul_odd_62 1 _ hodd]

private theorem iterSyracuse_rising_streak_78 :
    ∀ (k q : ℕ), q % 2 = 1 →
      iterSyracuse k (2 ^ (k + 1) * q - 1) = 2 * (3 ^ k * q) - 1
  | 0, q, _ => by simp [iterSyracuse]
  | k + 1, q, hq => by
    change iterSyracuse k (syracuseStep (2 ^ (k + 2) * q - 1)) = _
    rw [syracuseStep_two_pow_mul_sub_one_78 k q hq]
    have hih := iterSyracuse_rising_streak_78 k (3 * q) (by omega)
    rwa [show 3 ^ (k + 1) * q = 3 ^ k * (3 * q) by ring]

private theorem three_pow_odd_78 : ∀ n : ℕ, 3 ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ]; have := three_pow_odd_78 n; omega

/-- **Unbounded Rising-Streak Exact Excursion (`iterSyracuse_rising_streak_strict_mono`):**
For ALL `l₁ ≥ 2`, `l₁ < G`, and odd `U ≥ 1`, letting `x₀ = (2^l₁ - 1) + 2^G * U`:
1. Every iterate `1 ≤ t ≤ l₁ - 1` strictly exceeds `x₀` (`x₀ < iterSyracuse t x₀`);
2. At `t = l₁ - 1`, `2 ^ (l₁ - 1) * (iterSyracuse (l₁ - 1) x₀ + 1) = 3 ^ (l₁ - 1) * (x₀ + 1)`. -/
theorem iterSyracuse_rising_streak_strict_mono (l1 G U : ℕ)
    (hl1 : 2 ≤ l1) (hlG : l1 < G) (_hU : 1 ≤ U) (_hU_odd : U % 2 = 1) :
    let x0 := (2 ^ l1 - 1) + 2 ^ G * U
    (∀ t, 1 ≤ t → t ≤ l1 - 1 → x0 < iterSyracuse t x0) ∧
    2 ^ (l1 - 1) * (iterSyracuse (l1 - 1) x0 + 1) = 3 ^ (l1 - 1) * (x0 + 1) := by
  intro x0
  set Q := 1 + 2 ^ (G - l1) * U
  have hGl1 : 1 ≤ G - l1 := by omega
  have hQ_odd : Q % 2 = 1 := by
    obtain ⟨d, hd⟩ : ∃ d, G - l1 = d + 1 := ⟨G - l1 - 1, by omega⟩
    have hev : (2 ^ (G - l1) * U) % 2 = 0 := by
      rw [hd, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
      exact Nat.mul_mod_right 2 _
    dsimp [Q]; omega
  have hx0_rew : x0 = 2 ^ l1 * Q - 1 := by
    have hp : 1 ≤ 2 ^ l1 := Nat.one_le_pow _ _ (by decide)
    have hpowG : 2 ^ G = 2 ^ l1 * 2 ^ (G - l1) := by
      calc 2 ^ G = 2 ^ (l1 + (G - l1)) := by congr 1; omega
        _ = 2 ^ l1 * 2 ^ (G - l1) := Nat.pow_add 2 l1 (G - l1)
    dsimp [x0, Q]
    rw [hpowG, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega
  have hx0_lt_fn : ∀ t, 1 ≤ t → t ≤ l1 - 1 → x0 < iterSyracuse t x0 := by
    intro t ht1 htl1
    set m := l1 - (t + 1)
    have hl_eq : l1 = (t + 1) + m := by omega
    set Qt := 2 ^ m * Q
    have hQt_odd : (2 ^ m * Q) % 2 = 1 → False → False := fun _ h => h
    -- Write x0 = 2^(t+1) * Qt - 1? Only if m = 0 (t = l1 - 1); for general t, Qt may be even!
    -- Check: iterSyracuse works identically on 2^(t+1) * M - 1 for ANY M ≥ 1?
    -- Wait: syracuseStep(2^(j+2)*M - 1) = 2^(j+1)*(3*M) - 1 holds WITHOUT odd M!
    have hev_step : ∀ (j M : ℕ), 1 ≤ M → syracuseStep (2 ^ (j + 2) * M - 1) = 2 ^ (j + 1) * (3 * M) - 1 := by
      intro j M hM
      set A := 2 ^ (j + 1) * M
      have hA_pos : 1 ≤ A := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hM
      have h2A : 2 ^ (j + 2) * M = 2 * A := by dsimp [A]; rw [Nat.pow_succ]; ring
      have h3A : 2 ^ (j + 1) * (3 * M) = 3 * A := by dsimp [A]; ring
      have hA_ev : A % 2 = 0 := by
        dsimp [A]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
      have hodd : (3 * A - 1) % 2 = 1 := by omega
      have hfact : 3 * (2 * A - 1) + 1 = 2 ^ 1 * (3 * A - 1) := by omega
      unfold syracuseStep
      rw [h2A, h3A, hfact, oddPart_two_pow_mul_odd_62 1 _ hodd]
    have hstreak : ∀ (k j M : ℕ), 1 ≤ M →
        iterSyracuse k (2 ^ (k + j + 1) * M - 1) = 2 ^ (j + 1) * (3 ^ k * M) - 1 := by
      intro k
      induction k with
      | zero => intro j M _; simp [iterSyracuse]
      | succ k ihk =>
        intro j M hM
        change iterSyracuse k (syracuseStep (2 ^ (k + 1 + j + 1) * M - 1)) = _
        have hpow_rw : k + 1 + j + 1 = (k + j) + 2 := by omega
        rw [hpow_rw, hev_step (k + j) M hM]
        have hih := ihk j (3 * M) (by omega)
        have h3eq : 3 ^ (k + 1) * M = 3 ^ k * (3 * M) := by ring
        rw [h3eq]
        exact hih
    have hM_pos : 1 ≤ Q := by dsimp [Q]; omega
    have hpow_split : 2 ^ l1 * Q = 2 ^ (t + m + 1) * Q := by
      rw [show l1 = t + m + 1 by omega]
    have hit := hstreak t m Q hM_pos
    rw [← hpow_split, ← hx0_rew] at hit
    rw [hit]
    have h2m : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have h2t : 2 ^ t < 3 ^ t := Nat.pow_lt_pow_left (by decide) (by omega)
    have hx_bound : x0 + 1 = 2 ^ (m + 1) * (2 ^ t * Q) := by
      rw [hx0_rew]
      have hpl : 1 ≤ 2 ^ l1 * Q := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hM_pos
      have hl_split : l1 = (m + 1) + t := by omega
      rw [Nat.sub_add_cancel hpl, hl_split, Nat.pow_add, Nat.mul_assoc]
    have hit_add : iterSyracuse t x0 + 1 = 2 ^ (m + 1) * (3 ^ t * Q) := by
      have hp_rhs : 1 ≤ 2 ^ (m + 1) * (3 ^ t * Q) :=
        Nat.mul_pos h2m (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hM_pos)
      have := hit
      omega
    have hlt_mul : 2 ^ (m + 1) * (2 ^ t * Q) < 2 ^ (m + 1) * (3 ^ t * Q) :=
      (Nat.mul_lt_mul_left h2m).mpr ((Nat.mul_lt_mul_right hM_pos).mpr h2t)
    omega
  refine ⟨hx0_lt_fn, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, l1 = k + 1 := ⟨l1 - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [hx0_rew, iterSyracuse_rising_streak_78 k Q hQ_odd]
  have hQ_pos : 1 ≤ Q := by dsimp [Q]; omega
  have hp1 : 1 ≤ 2 * (3 ^ k * Q) := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hQ_pos)
  have hp2 : 1 ≤ 2 ^ (k + 1) * Q := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hQ_pos
  rw [Nat.sub_add_cancel hp1, Nat.sub_add_cancel hp2, Nat.pow_succ]
  ring

/-- General `∀ k ≥ 1, x ≥ 1` lower bound: `3^k * x < 2^(sumSyracuseVal k x) * iterSyracuse k x`. -/
theorem three_pow_mul_lt_two_pow_sumVal (x : ℕ) (hx : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∀ k : ℕ, 1 ≤ k → 3 ^ k * x < 2 ^ sumSyracuseVal k x * iterSyracuse k x := by
  intro k hk
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    have hstep : 2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 :=
      two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hS1 : sumSyracuseVal 1 x = syracuseVal x := by
        simp [sumSyracuseVal, sumBelow, iterSyracuse]
      have hI1 : iterSyracuse 1 x = syracuseStep x := rfl
      rw [hS1, hI1, hstep, pow_one]
      omega
    · have hx1_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
      have hx1_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
      have ih1 := ih (syracuseStep x) hx1_pos hx1_odd hkpos
      have hS_succ : sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x) := by
        clear ih ih1 hkpos hk
        induction k with
        | zero => simp [sumSyracuseVal, sumBelow, iterSyracuse]
        | succ k ihk =>
          rw [sumSyracuseVal_succ, ihk, sumSyracuseVal_succ]
          have : iterSyracuse (k + 1) x = iterSyracuse k (syracuseStep x) := by
            rw [show k + 1 = 1 + k by omega, iterSyracuse_add]; rfl
          rw [this]; omega
      have hI_succ : iterSyracuse (k + 1) x = iterSyracuse k (syracuseStep x) := by
        rw [show k + 1 = 1 + k by omega, iterSyracuse_add]; rfl
      rw [hS_succ, hI_succ]
      have hp1 : 0 < 2 ^ syracuseVal x := Nat.one_le_pow _ _ (by decide)
      calc 3 ^ (k + 1) * x
          = 3 ^ k * (3 * x) := by ring
        _ < 3 ^ k * (3 * x + 1) := by
            have := Nat.one_le_pow k 3 (by decide); nlinarith
        _ = 3 ^ k * (2 ^ syracuseVal x * syracuseStep x) := by rw [hstep]
        _ = 2 ^ syracuseVal x * (3 ^ k * syracuseStep x) := by ring
        _ < 2 ^ syracuseVal x * (2 ^ sumSyracuseVal k (syracuseStep x) *
              iterSyracuse k (syracuseStep x)) := (Nat.mul_lt_mul_left hp1).mpr ih1
        _ = (2 ^ syracuseVal x * 2 ^ sumSyracuseVal k (syracuseStep x)) *
              iterSyracuse k (syracuseStep x) := by ring
        _ = 2 ^ (syracuseVal x + sumSyracuseVal k (syracuseStep x)) *
              iterSyracuse k (syracuseStep x) := by rw [← Nat.pow_add]

/-- **Unbounded Cycle-Length & Halving Lower Bound (`cycle_min_rising_streak_period_and_halving_bound`):**
If `x₀ = (2^l₁ - 1) + 2^G * U` (`l₁ ≥ 2`, `l₁ < G`, `U ≥ 1` odd) lies on a closed Syracuse cycle of
period `p ≥ 1`, then `l₁ ≤ p` and `3 ^ l₁ ≤ 3 ^ p < 2 ^ sumSyracuseVal p x₀`. -/
theorem cycle_min_rising_streak_period_and_halving_bound (l1 G U p : ℕ)
    (hl1 : 2 ≤ l1) (hlG : l1 < G) (hU : 1 ≤ U) (hU_odd : U % 2 = 1) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U) :
    l1 ≤ p ∧ 3 ^ l1 ≤ 3 ^ p ∧ 3 ^ p < 2 ^ sumSyracuseVal p ((2 ^ l1 - 1) + 2 ^ G * U) := by
  have hmono := (iterSyracuse_rising_streak_strict_mono l1 G U hl1 hlG hU hU_odd).1
  have hlp : l1 ≤ p := by
    by_contra hlt
    have hgt := hmono p hp (by omega)
    omega
  have h3le : 3 ^ l1 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hlp
  have hx0_pos : 1 ≤ (2 ^ l1 - 1) + 2 ^ G * U := by
    have : 1 ≤ 2 ^ G * U := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hU
    omega
  have hx0_odd : ((2 ^ l1 - 1) + 2 ^ G * U) % 2 = 1 := by
    obtain ⟨l', rfl⟩ : ∃ l', l1 = l' + 1 := ⟨l1 - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', G = g' + 1 := ⟨G - 1, by omega⟩
    have h2l : (2 ^ (l' + 1) - 1) % 2 = 1 := by
      rw [Nat.pow_succ]; have : 1 ≤ 2 ^ l' := Nat.one_le_pow _ _ (by decide); omega
    have h2g : (2 ^ (g' + 1) * U) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ g') 2, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
    omega
  have hprod := three_pow_mul_lt_two_pow_sumVal ((2 ^ l1 - 1) + 2 ^ G * U) hx0_pos hx0_odd p hp
  rw [hcyc] at hprod
  exact ⟨hlp, h3le, (Nat.mul_lt_mul_right hx0_pos).mp hprod⟩

/-- **Joint `κ = 14` Exponential Gap & Streak Clamp (`cycle_min_high_l1_archimedean_clamp`):**
On any periodic Collatz cycle (`S ≥ 1`, `3^A < 2^S`) whose cycle minimum is `x₀ = (2^l₁ - 1) + 2^G * U`
with `1 ≤ l₁`, `l₁ ≤ G`, `1 ≤ U`, both `2^l₁` and `2^G` are clamped logarithmically in `S`:
`3 * 2^G + 1 ≤ A * (15·10^55 * S^14 + 1)`. -/
theorem cycle_min_high_l1_archimedean_clamp {S : ℕ} (w : ℕ → Bool) (x : ℕ → ℕ)
    (l1 G U : ℕ) (hl1 : 1 ≤ l1) (hlG : l1 ≤ G) (hU : 1 ≤ U)
    (hx_per : ∀ k, x (k + S) = x k)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ x k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    3 * 2 ^ l1 ≤ onesTotal S w * (15 * 10 ^ 55 * S ^ 14 + 1) ∧
    3 * 2 ^ G + 1 ≤ onesTotal S w * (15 * 10 ^ 55 * S ^ 14 + 1) := by
  have hx0_pos : 1 ≤ (2 ^ l1 - 1) + 2 ^ G * U := by
    have : 1 ≤ 2 ^ G * U := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hU
    omega
  have hcl := cycle_min_tight_archimedean_clamp w x ((2 ^ l1 - 1) + 2 ^ G * U) hx_per hmin hx0_pos hstep hratio
  have hp_l : 2 ≤ 2 ^ l1 := Nat.le_self_pow (by omega) 2
  have hp_G : 2 ^ l1 ≤ 2 ^ G := Nat.pow_le_pow_right (by decide) hlG
  have hx_ge_G : 2 ^ G ≤ (2 ^ l1 - 1) + 2 ^ G * U := by
    have h1 : 2 ^ G ≤ 2 ^ G * U := Nat.le_mul_of_pos_right (2 ^ G) hU
    omega
  exact ⟨by omega, by omega⟩

/-! ## 4. Non-vacuity above `2^27` (`l₁ = 65, G = 250, U = 1`) and 5-case foils -/

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- `> 2^27` non-vacuity witness at `l1 = 65, G = 250, U = 1`: `x0 > 2^27` drops in `155 ≤ 313` steps. -/
example :
    let x0 := (2 ^ 65 - 1) + 2 ^ 250 * 1
    2 ^ 27 < x0 ∧ ∃ j, 1 ≤ j ∧ j ≤ 313 ∧ iterSyracuse j x0 < x0 := by
  intro x0
  have hpow : 2 ^ 27 < 2 ^ 65 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hgt : 2 ^ 27 < x0 := by
    have hp : 1 ≤ 2 ^ 250 * 1 := by simp
    dsimp [x0]
    omega
  have hchk : checkHighOneEntry (65, (155, 247)) = true := by decide
  exact ⟨hgt, drop_of_checkHighOneEntry 65 155 247 250 1 (by decide) (by decide) (by decide) hchk⟩

/-- Foil audit (`3n - 1`, `5n + 1`, `3n + 13`): `twoCluster_min_foils` breaks all three foils. -/
example :
    (twoClusterVal 1 1 1 = 5 ∧ iterGenSyrD 3 1 true 2 5 = 5) ∧
    (twoClusterVal 1 1 2 = 13 ∧ iterGenSyrD 5 1 false 3 13 = 13) ∧
    (twoClusterVal 2 5 1 = 131 ∧ iterGenSyrD 3 13 false 15 131 = 131) :=
  ⟨⟨twoCluster_min_foils.1.1, twoCluster_min_foils.1.2.1⟩,
   ⟨twoCluster_min_foils.2.1.1, twoCluster_min_foils.2.1.2.1⟩,
   ⟨twoCluster_min_foils.2.2.1, twoCluster_min_foils.2.2.2.1⟩⟩

#print axioms macro_multiCluster_drop_65_128
#print axioms cycle_min_multiCluster_gap_lt_500_le_128
#print axioms cycle_min_high_l1_ratio_lt_five_65_128
#print axioms iterSyracuse_rising_streak_strict_mono
#print axioms three_pow_mul_lt_two_pow_sumVal
#print axioms cycle_min_rising_streak_period_and_halving_bound
#print axioms cycle_min_high_l1_archimedean_clamp

end CollatzAnalytic.HighStreakCycleMinBounds
