import CollatzLean.ClusterCollisionCalculus
import CollatzLean.GenAffineStepOddD
import CollatzAnalytic.CycleMinClusterExclusion

/-!
# Macro-Step Bit-Cluster Automata & Multi-Cluster Drop Exclusion (Phase 76, Track 2 Side A)

Formalizes multi-cluster (`K ≥ 2`, arbitrary upper registers `U ≥ 1`) low-core cycle-minimum
exclusion for ALL trailing `1`-run lengths `1 ≤ l1 ≤ 64` whenever the first zero gap exceeds
`G_req(l1) ≤ 266`:

1. **Multi-Cluster Shielding & Descent (`macro_tape_isolated_drop`):**
   If `sumSyracuseVal j c0 < G_req` and the `U = 1` boundary drop holds
   (`iterSyracuse j c0 + 2 ^ (G_req - sumSyracuseVal j c0) * 3 ^ j < c0 + 2 ^ G_req` with
   `3 ^ j < 2 ^ sumSyracuseVal j c0`), then for **all** gaps `G ≥ G_req` and **all** upper
   cluster configurations `U ≥ 1`, `iterSyracuse j (c0 + 2 ^ G * U) < c0 + 2 ^ G * U`.
2. **64-Entry Reflected Macro-Drop Certificate (`1 ≤ l1 ≤ 64`):**
   Plain `by decide` verification across all `64` `(l1, j_drop, G_req)` entries (`max_j = 133`,
   `max_G_req = 266`), proving `no_syracuse_cycle_min_multiCluster_le_64` and
   `cycle_min_multiCluster_gap_lt_266` for every cycle minimum with `1 ≤ l1 ≤ 64`.
3. **Collision-Bonus Halving Law (`g1 = e1`):**
   `macro_cluster_collision_bonus_halving` proves that if `g1 = e1 = v₂(3^l1 - 1)`,
   a single collision step after `l1 - 1` rising steps halves by at least `e1 + 2` bits
   (where `2 ^ e1 ≤ 4 * l1`).
4. **Foils (`3n - 1`, `5n + 1`, `3n + 13`) and `> 2^27` non-vacuity (`l1 = 3, G = 18, U = 2^15 - 1`).**
-/

namespace CollatzAnalytic.MacroClusterCycleExclusion

open CollatzLean
open CollatzAnalytic.SengeStrausPopcountThree

/-! ## 1. Universal multi-cluster descent from `U = 1` certificate -/

theorem macro_tape_isolated_drop (c0 j G_req G U : ℕ)
    (_hj : 1 ≤ j) (hU : 1 ≤ U) (hGG : G_req ≤ G)
    (hsum : sumSyracuseVal j c0 < G_req)
    (hpow : 3 ^ j < 2 ^ sumSyracuseVal j c0)
    (hdrop1 : iterSyracuse j c0 + 2 ^ (G_req - sumSyracuseVal j c0) * 3 ^ j < c0 + 2 ^ G_req) :
    iterSyracuse j (c0 + 2 ^ G * U) < c0 + 2 ^ G * U := by
  set S := sumSyracuseVal j c0
  have hsumG : S < G := lt_of_lt_of_le hsum hGG
  have hev := iterSyracuse_two_pow_add_of_sumVal_lt j G U c0 hsumG
  rw [Nat.add_comm c0 _, hev]
  have hS_split : G_req = (G_req - S) + S := by omega
  have h2pow_eq : 2 ^ G_req = 2 ^ (G_req - S) * 2 ^ S := by
    conv_lhs => rw [hS_split, Nat.pow_add]
  have hstep_base_lt : 2 ^ (G_req - S) * 3 ^ j < 2 ^ G_req := by
    rw [h2pow_eq]
    exact (Nat.mul_lt_mul_left (Nat.one_le_pow _ _ (by decide))).mpr hpow
  set d := G - G_req
  have hG_split : G = d + G_req := by omega
  have hGS_split : G - S = d + (G_req - S) := by omega
  have hpowG : 2 ^ G = 2 ^ d * 2 ^ G_req := by rw [hG_split, Nat.pow_add]
  have hpowGS : 2 ^ (G - S) = 2 ^ d * 2 ^ (G_req - S) := by rw [hGS_split, Nat.pow_add]
  set Δ := 2 ^ G_req - 2 ^ (G_req - S) * 3 ^ j
  have hΔ_pos : 1 ≤ Δ := by omega
  have hmul_eq : (2 ^ d * U) * 2 ^ (G_req - S) * 3 ^ j + (2 ^ d * U) * Δ =
      (2 ^ d * U) * 2 ^ G_req := by
    rw [Nat.mul_assoc (2 ^ d * U) (2 ^ (G_req - S)) (3 ^ j), ← Nat.mul_add]
    congr 1
    dsimp [Δ]; omega
  have hleft_eq : 2 ^ (G - S) * (3 ^ j * U) = (2 ^ d * U) * 2 ^ (G_req - S) * 3 ^ j := by
    rw [hpowGS]; ring
  have hright_eq : 2 ^ G * U = (2 ^ d * U) * 2 ^ G_req := by
    rw [hpowG]; ring
  have hdU : 1 ≤ 2 ^ d * U := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hU
  have hΔ_le : Δ ≤ (2 ^ d * U) * Δ := Nat.le_mul_of_pos_left Δ hdU
  rw [hleft_eq, hright_eq]
  omega

/-! ## 2. Total fuel-bounded Syracuse evaluator & 64-entry reflected certificate -/

/-- Tail-recursive fuel-bounded `(val2, oddPart)` accumulator for rapid `by decide` reflection. -/
def val2AndOddAux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, acc, m => (acc, m)
  | fuel + 1, acc, m =>
    if m = 0 ∨ m % 2 = 1 then (acc, m)
    else val2AndOddAux fuel (acc + 1) (m / 2)

private theorem val2AndOddAux_spec :
    ∀ (fuel acc m : ℕ), 1 ≤ m → m < 2 ^ fuel →
      2 ^ ((val2AndOddAux fuel acc m).1 - acc) * (val2AndOddAux fuel acc m).2 = m ∧
      acc ≤ (val2AndOddAux fuel acc m).1 ∧
      (val2AndOddAux fuel acc m).2 % 2 = 1 := by
  intro fuel
  induction fuel with
  | zero => intro acc m hm hlt; simp at hlt; omega
  | succ fuel ih =>
    intro acc m hm hlt
    rw [val2AndOddAux]
    by_cases hbase : m = 0 ∨ m % 2 = 1
    · rcases hbase with rfl | hodd
      · omega
      · simp [hodd]
    · simp only [hbase, ↓reduceIte]
      have hev : m % 2 = 0 := by omega
      have hdiv_pos : 1 ≤ m / 2 := by omega
      have hdiv_lt : m / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      obtain ⟨hpow, hle, hodd⟩ := ih (acc + 1) (m / 2) hdiv_pos hdiv_lt
      refine ⟨?_, by omega, hodd⟩
      have hsub : (val2AndOddAux fuel (acc + 1) (m / 2)).1 - acc =
          ((val2AndOddAux fuel (acc + 1) (m / 2)).1 - (acc + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_right_comm, hpow]
      omega

private theorem val2_two_pow_mul_odd :
    ∀ (v t : ℕ), t % 2 = 1 → val2 (2 ^ v * t) = v
  | 0, t, ht => by
    rw [Nat.pow_zero, Nat.one_mul, val2]
    split <;> omega
  | v + 1, t, ht => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte]
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [hdiv, val2_two_pow_mul_odd v t ht]

private theorem val2AndOddAux_eq (fuel m : ℕ) (hm : 1 ≤ m) (hlt : m < 2 ^ fuel) :
    (val2AndOddAux fuel 0 m).1 = val2 m ∧ (val2AndOddAux fuel 0 m).2 = oddPart m := by
  obtain ⟨hpow, _, hodd⟩ := val2AndOddAux_spec fuel 0 m hm hlt
  simp only [Nat.sub_zero] at hpow
  have hv : val2 m = (val2AndOddAux fuel 0 m).1 := by
    conv_lhs => rw [← hpow]
    exact val2_two_pow_mul_odd _ _ hodd
  have hspec := two_pow_val2_mul_oddPart m hm
  rw [hv] at hspec
  have hp : 0 < 2 ^ (val2AndOddAux fuel 0 m).1 := Nat.one_le_pow _ _ (by decide)
  exact ⟨hv.symm, Nat.eq_of_mul_eq_mul_left hp (hpow.trans hspec.symm)⟩

set_option exponentiation.threshold 512 in
/-- Simulate `j` steps checking every intermediate `3 * c + 1 < 2 ^ 120` (observed max `< 2^103`)
and final drop condition (`sumSyracuseVal < gReq`, `3^j < 2^sumSyracuseVal`, `c + 2^(gReq - s)*3^j < c0 + 2^gReq`). -/
def checkMacroEntryAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, c0, c, sVal, gReq, jOrig =>
    decide (1 ≤ jOrig) &&
    decide (sVal < gReq) &&
    decide (3 ^ jOrig < 2 ^ sVal) &&
    decide (c + 2 ^ (gReq - sVal) * 3 ^ jOrig < c0 + 2 ^ gReq)
  | rem + 1, c0, c, sVal, gReq, jOrig =>
    let m := 3 * c + 1
    if m < 2 ^ 120 then
      let res := val2AndOddAux 120 0 m
      checkMacroEntryAux rem c0 res.2 (sVal + res.1) gReq jOrig
    else false

set_option exponentiation.threshold 512 in
private theorem checkMacroEntryAux_sound :
    ∀ (rem c0 c sVal gReq jOrig t : ℕ),
      c = iterSyracuse t c0 → sVal = sumSyracuseVal t c0 →
      c % 2 = 1 → 1 ≤ c →
      checkMacroEntryAux rem c0 c sVal gReq jOrig = true →
      1 ≤ jOrig ∧
      sumSyracuseVal (t + rem) c0 < gReq ∧
      3 ^ jOrig < 2 ^ sumSyracuseVal (t + rem) c0 ∧
      iterSyracuse (t + rem) c0 + 2 ^ (gReq - sumSyracuseVal (t + rem) c0) * 3 ^ jOrig < c0 + 2 ^ gReq
  | 0, c0, c, sVal, gReq, jOrig, t, hc, hs, _, _, hchk => by
    subst hc hs
    simp only [checkMacroEntryAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩
  | rem + 1, c0, c, sVal, gReq, jOrig, t, hc, hs, _, _, hchk => by
    unfold checkMacroEntryAux at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hlt
      have hm_pos : 1 ≤ 3 * c + 1 := by omega
      obtain ⟨hv_eq, hnxt_eq⟩ := val2AndOddAux_eq 120 (3 * c + 1) hm_pos hlt
      have hnxt_iter : syracuseStep c = iterSyracuse (t + 1) c0 := by
        rw [hc, iterSyracuse_add t 1 c0]; rfl
      have hs_succ : sVal + syracuseVal c = sumSyracuseVal (t + 1) c0 := by
        rw [hs, hc, sumSyracuseVal_succ]
      have hnxt_odd : syracuseStep c % 2 = 1 := oddPart_odd (3 * c + 1) (by omega)
      have hnxt_pos : 1 ≤ syracuseStep c := oddPart_pos (3 * c + 1) (by omega)
      change checkMacroEntryAux rem c0 (val2AndOddAux 120 0 (3 * c + 1)).2
        (sVal + (val2AndOddAux 120 0 (3 * c + 1)).1) gReq jOrig = true at hchk
      rw [hv_eq, hnxt_eq] at hchk
      have ih := checkMacroEntryAux_sound rem c0 (syracuseStep c) (sVal + syracuseVal c)
        gReq jOrig (t + 1) hnxt_iter hs_succ hnxt_odd hnxt_pos hchk
      rwa [show t + 1 + rem = t + (rem + 1) by omega] at ih
    · contradiction

/-- Exact 64-entry `(l1, (j_drop, G_req))` certificate synthesized in `macro_cluster_register_lab.py`. -/
def macroDropTable64 : List (ℕ × ℕ × ℕ) :=
  [(1, (1, 3)), (2, (2, 6)), (3, (4, 10)), (4, (4, 11)), (5, (35, 61)), (6, (34, 60)),
   (7, (9, 22)), (8, (8, 21)), (9, (11, 27)), (10, (11, 28)), (11, (36, 69)), (12, (32, 63)),
   (13, (27, 56)), (14, (27, 57)), (15, (32, 66)), (16, (30, 64)), (17, (63, 117)), (18, (56, 107)),
   (19, (35, 75)), (20, (34, 74)), (21, (40, 85)), (22, (34, 76)), (23, (86, 160)), (24, (71, 137)),
   (25, (92, 171)), (26, (90, 169)), (27, (46, 100)), (28, (46, 101)), (29, (76, 150)), (30, (76, 151)),
   (31, (72, 146)), (32, (69, 142)), (33, (77, 156)), (34, (77, 157)), (35, (87, 173)), (36, (87, 174)),
   (37, (82, 167)), (38, (81, 167)), (39, (77, 162)), (40, (75, 159)), (41, (75, 160)), (42, (75, 161)),
   (43, (128, 246)), (44, (128, 247)), (45, (128, 248)), (46, (104, 211)), (47, (90, 190)), (48, (90, 191)),
   (49, (90, 192)), (50, (90, 193)), (51, (87, 189)), (52, (87, 190)), (53, (133, 264)), (54, (133, 265)),
   (55, (85, 190)), (56, (83, 188)), (57, (130, 264)), (58, (129, 263)), (59, (129, 264)), (60, (129, 265)),
   (61, (128, 264)), (62, (127, 264)), (63, (127, 265)), (64, (127, 266))]

set_option exponentiation.threshold 512 in
def checkOneEntry (e : ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ e.1) && decide (e.2.2 ≤ 266) &&
    checkMacroEntryAux e.2.1 (2 ^ e.1 - 1) (2 ^ e.1 - 1) 0 e.2.2 e.2.1

set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_1 : (macroDropTable64.take 8).all checkOneEntry = true := by decide
set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_2 : ((macroDropTable64.drop 8).take 8).all checkOneEntry = true := by decide
set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_3 : ((macroDropTable64.drop 16).take 8).all checkOneEntry = true := by decide
set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_4 : ((macroDropTable64.drop 24).take 8).all checkOneEntry = true := by decide
set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_5 : ((macroDropTable64.drop 32).take 8).all checkOneEntry = true := by decide
set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_6 : ((macroDropTable64.drop 40).take 8).all checkOneEntry = true := by decide
set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_7 : ((macroDropTable64.drop 48).take 8).all checkOneEntry = true := by decide
set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
private theorem check_batch_8 : ((macroDropTable64.drop 56).take 8).all checkOneEntry = true := by decide

private theorem check_all_64 : macroDropTable64.all checkOneEntry = true := by
  have h1 : macroDropTable64 =
      macroDropTable64.take 8 ++
      (macroDropTable64.drop 8).take 8 ++
      (macroDropTable64.drop 16).take 8 ++
      (macroDropTable64.drop 24).take 8 ++
      (macroDropTable64.drop 32).take 8 ++
      (macroDropTable64.drop 40).take 8 ++
      (macroDropTable64.drop 48).take 8 ++
      (macroDropTable64.drop 56).take 8 := by decide
  rw [h1]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨check_batch_1, check_batch_2⟩, check_batch_3⟩, check_batch_4⟩,
    check_batch_5⟩, check_batch_6⟩, check_batch_7⟩, check_batch_8⟩

private theorem keys_1_64 : macroDropTable64.map Prod.fst = List.range' 1 64 := by decide

private theorem exists_entry_of_range (l1 : ℕ) (hl1 : 1 ≤ l1) (hl64 : l1 ≤ 64) :
    ∃ j g, (l1, (j, g)) ∈ macroDropTable64 ∧ g ≤ 266 ∧ checkOneEntry (l1, (j, g)) = true := by
  have hmem : l1 ∈ List.range' 1 64 := List.mem_range'.mpr ⟨l1 - 1, by omega, by omega⟩
  rw [← keys_1_64, List.mem_map] at hmem
  rcases hmem with ⟨e, he_mem, rfl⟩
  have hok : checkOneEntry e = true := (List.all_eq_true.mp check_all_64) e he_mem
  have hg266 : e.2.2 ≤ 266 := by
    unfold checkOneEntry at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.2
  exact ⟨e.2.1, e.2.2, he_mem, hg266, hok⟩

/-- **Multi-cluster macro drop (`1 ≤ l1 ≤ 64`, `266 ≤ G`, `1 ≤ U`):**
Every positive odd integer `x0 = (2 ^ l1 - 1) + 2 ^ G * U` with `1 ≤ l1 ≤ 64`, `266 ≤ G`,
and arbitrary upper cluster `U ≥ 1` strictly drops in finitely many (`≤ 133`) Syracuse steps. -/
theorem macro_multiCluster_drop_le_64 (l1 G U : ℕ)
    (hl1 : 1 ≤ l1) (hl64 : l1 ≤ 64) (hG : 266 ≤ G) (hU : 1 ≤ U) :
    ∃ j, 1 ≤ j ∧ j ≤ 133 ∧ iterSyracuse j ((2 ^ l1 - 1) + 2 ^ G * U) < (2 ^ l1 - 1) + 2 ^ G * U := by
  obtain ⟨j, g_req, he_mem, _, hok⟩ := exists_entry_of_range l1 hl1 hl64
  have hj133 : j ≤ 133 := by
    have hall_j : macroDropTable64.all (fun e => decide (e.2.1 ≤ 133)) = true := by decide
    have := List.all_eq_true.mp hall_j (l1, (j, g_req)) he_mem
    simpa using this
  unfold checkOneEntry at hok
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
    checkMacroEntryAux_sound j (2 ^ l1 - 1) (2 ^ l1 - 1) 0 g_req j 0
      rfl rfl hc0_odd hc0_pos hok.2
  simp only [Nat.zero_add] at hsum hpow hdrop1
  exact ⟨j, hj1, hj133, macro_tape_isolated_drop (2 ^ l1 - 1) j g_req G U hj1 hU (by omega)
    hsum hpow hdrop1⟩

/-- **Multi-cluster cycle-minimum exclusion (`1 ≤ l1 ≤ 64`):**
No cycle minimum `x0 = (2 ^ l1 - 1) + 2 ^ G * U` (`1 ≤ l1 ≤ 64`, `1 ≤ U`) can have gap `266 ≤ G`. -/
theorem no_syracuse_cycle_min_multiCluster_le_64 (l1 G U p : ℕ)
    (hl1 : 1 ≤ l1) (hl64 : l1 ≤ 64) (hG : 266 ≤ G) (hU : 1 ≤ U) (_hp : 1 ≤ p)
    (_hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U)) :
    False := by
  obtain ⟨j, _, _, hlt⟩ := macro_multiCluster_drop_le_64 l1 G U hl1 hl64 hG hU
  have := hmin j
  omega

/-- Contrapositive gap cap: every multi-cluster Syracuse cycle minimum with trailing `1`-run
`1 ≤ l1 ≤ 64` has first zero gap strictly below `266`. -/
theorem cycle_min_multiCluster_gap_lt_266 (l1 G U p : ℕ)
    (hl1 : 1 ≤ l1) (hl64 : l1 ≤ 64) (hU : 1 ≤ U) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p ((2 ^ l1 - 1) + 2 ^ G * U) = (2 ^ l1 - 1) + 2 ^ G * U)
    (hmin : ∀ k, (2 ^ l1 - 1) + 2 ^ G * U ≤ iterSyracuse k ((2 ^ l1 - 1) + 2 ^ G * U)) :
    G < 266 := by
  by_contra hge
  exact no_syracuse_cycle_min_multiCluster_le_64 l1 G U p hl1 hl64 (by omega) hU hp hcyc hmin

/-! ## 3. Exact `g1 = e1` collision-bonus halving law -/

private theorem syracuseStep_two_pow_mul_sub_one_local (j q : ℕ) (hq : q % 2 = 1) :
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

private theorem iterSyracuse_rising_streak :
    ∀ (k q : ℕ), q % 2 = 1 →
      iterSyracuse k (2 ^ (k + 1) * q - 1) = 2 * (3 ^ k * q) - 1
  | 0, q, _ => by simp [iterSyracuse]
  | k + 1, q, hq => by
    change iterSyracuse k (syracuseStep (2 ^ (k + 2) * q - 1)) = _
    rw [syracuseStep_two_pow_mul_sub_one_local k q hq]
    have hih := iterSyracuse_rising_streak k (3 * q) (by omega)
    rwa [show 3 ^ (k + 1) * q = 3 ^ k * (3 * q) by ring]

private theorem three_pow_odd : ∀ n : ℕ, 3 ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ]; have := three_pow_odd n; omega

/-- **Collision-bonus halving law (`g1 = e1`):**
Writing `3 ^ l1 - 1 = 2 ^ e1 * q_odd` (`q_odd` odd, `1 ≤ e1`), on ANY multi-cluster number
`x0 = (2 ^ l1 - 1) + 2 ^ (l1 + e1) * U` with `U` odd (`1 ≤ l1`), after `l1 - 1` rising steps the
head collision at gap `e1` earns at least one extra halving (`e1 + 2 ≤ syracuseVal (iterSyracuse (l1 - 1) x0)`),
while `2 ^ e1 ≤ 4 * l1` (`two_pow_dvd_three_pow_sub_one_le`). -/
theorem macro_cluster_collision_bonus_halving (l1 e1 q_odd U : ℕ)
    (hl1 : 1 ≤ l1) (he1 : 1 ≤ e1) (hq : q_odd % 2 = 1) (hU : U % 2 = 1)
    (hlte : 3 ^ l1 - 1 = 2 ^ e1 * q_odd) :
    2 ^ e1 ≤ 4 * l1 ∧
    e1 + 2 ≤ syracuseVal (iterSyracuse (l1 - 1) ((2 ^ l1 - 1) + 2 ^ (l1 + e1) * U)) := by
  have hdvd_le := two_pow_dvd_three_pow_sub_one_le l1 e1 (by omega) (by rw [hlte]; exact ⟨q_odd, rfl⟩)
  refine ⟨hdvd_le, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, l1 = k + 1 := ⟨l1 - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set Q := 1 + 2 ^ e1 * U
  have hQ_odd : Q % 2 = 1 := by
    obtain ⟨e', rfl⟩ : ∃ e', e1 = e' + 1 := ⟨e1 - 1, by omega⟩
    have hev : (2 ^ (e' + 1) * U) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e') 2, Nat.mul_assoc]
      exact Nat.mul_mod_right 2 _
    dsimp [Q]; omega
  have hx0_rew : (2 ^ (k + 1) - 1) + 2 ^ (k + 1 + e1) * U = 2 ^ (k + 1) * Q - 1 := by
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    dsimp [Q]
    rw [Nat.pow_add 2 (k + 1) e1, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    omega
  rw [hx0_rew, iterSyracuse_rising_streak k Q hQ_odd]
  have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
  have h3_pos : 1 ≤ 3 ^ k * Q := Nat.mul_pos h3k_pos (by omega)
  have h3_pow : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hsum_even : (q_odd + 3 ^ (k + 1) * U) % 2 = 0 := by
    have h3m := three_pow_odd (k + 1)
    rw [Nat.add_mod, Nat.mul_mod, hq, h3m, hU]
  have hnum : 3 * (2 * (3 ^ k * Q) - 1) + 1 = 2 ^ (e1 + 2) * ((q_odd + 3 ^ (k + 1) * U) / 2) := by
    have h31 : 3 ^ (k + 1) * Q = 3 * (3 ^ k * Q) := by rw [Nat.pow_succ]; ring
    have h1 : 3 * (2 * (3 ^ k * Q) - 1) + 1 = 2 * (3 ^ (k + 1) * Q - 1) := by
      have hPQ : 1 ≤ 3 ^ (k + 1) * Q := Nat.mul_pos h3_pow (by omega)
      rw [h31]
      omega
    have h2 : 3 ^ (k + 1) * Q - 1 = 2 ^ e1 * (q_odd + 3 ^ (k + 1) * U) := by
      have hadd : 3 ^ (k + 1) * Q = 3 ^ (k + 1) + 2 ^ e1 * (3 ^ (k + 1) * U) := by
        dsimp [Q]; ring
      have hlin : 3 ^ (k + 1) + 2 ^ e1 * (3 ^ (k + 1) * U) - 1 =
          (3 ^ (k + 1) - 1) + 2 ^ e1 * (3 ^ (k + 1) * U) := by omega
      rw [hadd, hlin, hlte, ← Nat.mul_add]
    have hq_div : q_odd + 3 ^ (k + 1) * U = 2 * ((q_odd + 3 ^ (k + 1) * U) / 2) := by omega
    rw [h1, h2]
    conv_lhs => rw [hq_div]
    rw [show e1 + 2 = e1 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    ring
  unfold syracuseVal
  rw [hnum]
  set M := (q_odd + 3 ^ (k + 1) * U) / 2
  have hM_pos : 1 ≤ M := by
    have h3u : 1 ≤ 3 ^ (k + 1) * U := Nat.mul_pos h3_pow (by omega)
    omega
  have hdiv2 : ∀ a b, 1 ≤ b → a ≤ val2 (2 ^ a * b) := by
    intro a
    induction a with
    | zero => intro b _; exact Nat.zero_le _
    | succ a iha =>
      intro b hb
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      have hp0 : 0 < 2 * (2 ^ a * b) :=
        Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hb)
      have hev : (2 * (2 ^ a * b)) % 2 = 0 := by omega
      rw [val2]
      simp only [hp0, hev, and_self, ↓reduceDIte]
      have hdiv : (2 * (2 ^ a * b)) / 2 = 2 ^ a * b := by omega
      rw [hdiv]
      exact Nat.succ_le_succ (iha b hb)
  exact hdiv2 (e1 + 2) M hM_pos

/-! ## 4. Non-vacuity (`> 2^27`) and Formal Foils (`3n - 1`, `5n + 1`, `3n + 13`) -/

/-- Non-vacuity witness above `2^27`: `l1 = 3`, `G = 18 ≥ G_req(3) = 10` with dense `U = 2^15 - 1`,
`x0 = 8589672455 > 2^27`, drops in `4` Syracuse steps (`5435652101 < x0`). -/
example :
    2 ^ 27 < (2 ^ 3 - 1) + 2 ^ 18 * (2 ^ 15 - 1) ∧
    iterSyracuse 4 ((2 ^ 3 - 1) + 2 ^ 18 * (2 ^ 15 - 1)) < (2 ^ 3 - 1) + 2 ^ 18 * (2 ^ 15 - 1) := by
  have hchk : checkMacroEntryAux 4 (2 ^ 3 - 1) (2 ^ 3 - 1) 0 10 4 = true := by decide
  obtain ⟨hj1, hsum, hpow, hdrop1⟩ :=
    checkMacroEntryAux_sound 4 (2 ^ 3 - 1) (2 ^ 3 - 1) 0 10 4 0
      rfl rfl (by decide) (by decide) hchk
  simp only [Nat.zero_add] at hsum hpow hdrop1
  exact ⟨by decide,
    macro_tape_isolated_drop (2 ^ 3 - 1) 4 10 18 (2 ^ 15 - 1) hj1 (by decide) (by decide)
      hsum hpow hdrop1⟩

set_option exponentiation.threshold 512 in
/-- Above-sieve witness at full universal threshold `G = 266`, `l1 = 3`, `U = 1`. -/
example :
    let x0 := (2 ^ 3 - 1) + 2 ^ 266 * 1
    2 ^ 27 < x0 ∧ ∃ j, 1 ≤ j ∧ j ≤ 133 ∧ iterSyracuse j x0 < x0 := by
  refine ⟨?_, macro_multiCluster_drop_le_64 3 266 1 (by decide) (by decide) (by decide) (by decide)⟩
  have hpow : 2 ^ 27 < 2 ^ 266 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

/-- Foil 1 (`3n - 1` carry foil): `5` is a `3n - 1` cycle minimum. -/
example : CollatzLean.genSyrStepD 3 1 true 5 = 7 ∧ CollatzLean.genSyrStepD 3 1 true 7 = 5 := by
  refine ⟨?_, ?_⟩ <;> unfold CollatzLean.genSyrStepD
  · change CollatzLean.oddPart (3 * 5 - 1) = 7
    rw [show 3 * 5 - 1 = 2 ^ 1 * 7 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 1 7 (by decide)]
  · change CollatzLean.oddPart (3 * 7 - 1) = 5
    rw [show 3 * 7 - 1 = 2 ^ 2 * 5 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 2 5 (by decide)]

/-- Foil 2 (`5n + 1` slope foil): `13` cycles under `5n + 1` in `3` Syracuse steps. -/
example : CollatzLean.iterGenSyrD 5 1 false 3 13 = 13 := by
  have h1 : CollatzLean.genSyrStepD 5 1 false 13 = 33 := by
    unfold CollatzLean.genSyrStepD; change CollatzLean.oddPart (5 * 13 + 1) = 33
    rw [show 5 * 13 + 1 = 2 ^ 1 * 33 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 1 33 (by decide)]
  have h2 : CollatzLean.genSyrStepD 5 1 false 33 = 83 := by
    unfold CollatzLean.genSyrStepD; change CollatzLean.oddPart (5 * 33 + 1) = 83
    rw [show 5 * 33 + 1 = 2 ^ 1 * 83 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 1 83 (by decide)]
  have h3 : CollatzLean.genSyrStepD 5 1 false 83 = 13 := by
    unfold CollatzLean.genSyrStepD; change CollatzLean.oddPart (5 * 83 + 1) = 13
    rw [show 5 * 83 + 1 = 2 ^ 5 * 13 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 5 13 (by decide)]
  change CollatzLean.genSyrStepD 5 1 false
    (CollatzLean.genSyrStepD 5 1 false (CollatzLean.genSyrStepD 5 1 false 13)) = 13
  rw [h1, h2, h3]

/-- Foil 3 (`3n + 13` `d > 1` foil): `131 = (2^2 - 1) + 2^7 * 1` (`l1 = 2`) returns under `3n + 13`. -/
example : CollatzLean.genSyrStepD 3 13 false 131 = 203 := by
  unfold CollatzLean.genSyrStepD
  change CollatzLean.oddPart (3 * 131 + 13) = 203
  rw [show 3 * 131 + 13 = 2 ^ 1 * 203 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 1 203 (by decide)]

/-! ## 5. Axiom audit -/

#print axioms macro_tape_isolated_drop
#print axioms macro_multiCluster_drop_le_64
#print axioms no_syracuse_cycle_min_multiCluster_le_64
#print axioms cycle_min_multiCluster_gap_lt_266
#print axioms macro_cluster_collision_bonus_halving

end CollatzAnalytic.MacroClusterCycleExclusion
