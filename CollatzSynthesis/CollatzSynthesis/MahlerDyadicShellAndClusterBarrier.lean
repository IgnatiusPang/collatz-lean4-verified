/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.MahlerTwoAdicItinerary

/-!
# Track B & Barrier `B-70`: Mahler `3/2` Dyadic Shell Exit, `0`-Centered Clusters, `[1, 4096)` Exclusion, & Shift-Pigeonhole Barrier

Follows the FFT + `L¹` discrepancy discoveries in `mahler_dyadic_shell_cluster_lab.py`:

1. **Side A1 — Dyadic Shell Two-Step Exit (`mahler_dyadic_shell_exit_two_steps`):**
   For EVERY `W ≥ 1` and EVERY integer `g` in the dyadic shell `[2^(W-1), 2^W)`,
   `2^W ≤ mahlerIter 2 g`, proving that at most two steps `{g, mahlerStep g}` of any `ZHorizon`
   orbit can occupy any dyadic shell `[2^(W-1), 2^W)`.
2. **Side A2 — Mod-8 Pruning (`zHorizon_four_mod_eight_mem`):**
   `ZHorizon 4 ξ → ⌊ξ⌋ % 8 ∈ ({0, 1, 4, 5, 6} : Finset ℤ)`, eliminating `2, 3, 7 (mod 8)` and
   explaining the permanent non-decaying `|F(P/8)| / |S| ≈ 0.407` Fourier spike.
3. **Side A3 — `64×` Extended Bounded-Range Exclusion (`no_zHorizon_30_of_one_le_of_lt_4096`):**
   No `ξ : ℚ` with `1 ≤ ξ < 4096` satisfies `ZHorizon 30 ξ` (pure-kernel `O(30)` dynamic
   interval pruning in `4` batches of `1024` via `by decide`), sharp at `g = 149` where
   `ξ = 430035 / 2879 ∈ [149, 150)` satisfies `ZHorizon 29 ξ` (`mahler_149_survives_29`).
4. **Side B1 — Wrap-Around `0`-Centered Geometric Cluster (`mahler_negative_power_of_two_cluster`):**
   For every `m ≥ 1` and `j ≤ m`, `mahlerIter j (-(2^m : ℤ)) = -((3^j : ℤ) * 2^(m - j))`
   packs `m + 1` consecutive steps inside `[-(3^m : ℤ), -1]`, explaining why `0`-centered
   length-`2^W` windows pack `Ω(W)`-length orbits (`max_M` clusters) while dyadic shells cap
   residence at `2`.
5. **Side B2 — Barrier `B-70` (`fixed_lookahead_mahler_shift_pigeonhole_barrier`):**
   For ANY fixed additive lookahead `L`, partitioning `[0, 2^(W + L))` into `2^L` shifts of
   length `2^W` forces `∃ m < 2^L` carrying at least `|S| / 2^L` survivors — proving no fixed
   additive lookahead `N = W + 1 + L` can lower the worst-case length-`2^W` interval survivor
   growth exponent below the global `[0, 2^M)` survivor growth exponent (with `5/2` slope foil
   and `> 2^27` non-vacuity).

Lab: `simulations/discovery/mahler_dyadic_shell_cluster_lab.py`.
-/

namespace CollatzSynthesis.MahlerDyadicShellAndClusterBarrier

open scoped BigOperators
open CollatzSynthesis

/-! ## 1. Side A1: Dyadic shell two-step exit -/

private theorem two_mul_mahlerStep_ge (g : ℤ) : 3 * g ≤ 2 * mahlerStep g := by
  have h := two_mul_mahlerStep g
  have hm : 0 ≤ g % 2 := Int.emod_nonneg g (by decide)
  omega

/-- **Dyadic Shell Two-Step Exit:** for every `W ≥ 1` and every `g ∈ [2^(W-1), 2^W)`,
two iterates of `mahlerStep` strictly exit `[2^(W-1), 2^W)` (`2^W ≤ mahlerIter 2 g`). -/
theorem mahler_dyadic_shell_exit_two_steps (W : ℕ) (hW : 1 ≤ W) (g : ℤ)
    (hlo : (2 : ℤ) ^ (W - 1) ≤ g) (_hhi : g < (2 : ℤ) ^ W) :
    (2 : ℤ) ^ W ≤ mahlerIter 2 g := by
  have h1 : 3 * g ≤ 2 * mahlerStep g := two_mul_mahlerStep_ge g
  have h2 : 3 * mahlerStep g ≤ 2 * mahlerIter 2 g := by
    rw [show mahlerIter 2 g = mahlerStep (mahlerStep g) by rfl]
    exact two_mul_mahlerStep_ge (mahlerStep g)
  have h4 : 9 * g ≤ 4 * mahlerIter 2 g := by omega
  have hpow : (2 : ℤ) ^ W = 2 * (2 : ℤ) ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
  have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ (W - 1) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (W - 1))
  omega

/-! ## 2. Side A2: Horizon-4 mod-8 pruning (`{0, 1, 4, 5, 6}`) -/

private theorem zHorizon_succ {N : ℕ} {ξ : ℚ} (h : ZHorizon (N + 1) ξ) :
    ZHorizon N (3 / 2 * ξ) := by
  intro k hk
  have hk1 := h (k + 1) (by omega)
  rwa [show (3 / 2 : ℚ) ^ (k + 1) * ξ = (3 / 2 : ℚ) ^ k * (3 / 2 * ξ) by ring] at hk1

/-- **Mod-8 Pruning at Horizon 4:** every survivor of `ZHorizon 4 ξ` obeys
`⌊ξ⌋ % 8 ∈ {0, 1, 4, 5, 6}` (eliminating `2, 3, 7 mod 8`). -/
theorem zHorizon_four_mod_eight_mem (ξ : ℚ) (h : ZHorizon 4 ξ) :
    ⌊ξ⌋ % 8 ∈ ({0, 1, 4, 5, 6} : Finset ℤ) := by
  have h3 : ZHorizon 3 ξ := h.mono (by omega)
  have hne3 : ⌊ξ⌋ % 4 ≠ 3 := zHorizon_floor_mod_four_ne_three ξ h3
  have hsuc : ZHorizon 3 (3 / 2 * ξ) := zHorizon_succ h
  have hsuc_ne3 : ⌊3 / 2 * ξ⌋ % 4 ≠ 3 := zHorizon_floor_mod_four_ne_three _ hsuc
  have hfl : ⌊3 / 2 * ξ⌋ = mahlerStep ⌊ξ⌋ := by
    simpa using zHorizon_floor_succ 0 ξ (h.mono (by omega))
  have hstep : 2 * mahlerStep ⌊ξ⌋ = 3 * ⌊ξ⌋ + ⌊ξ⌋ % 2 := two_mul_mahlerStep ⌊ξ⌋
  rw [hfl] at hsuc_ne3
  have hmod8_range : 0 ≤ ⌊ξ⌋ % 8 ∧ ⌊ξ⌋ % 8 < 8 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hne2 : ⌊ξ⌋ % 8 ≠ 2 := by
    intro h2
    obtain ⟨q, hq⟩ : ∃ q : ℤ, ⌊ξ⌋ = 8 * q + 2 := ⟨⌊ξ⌋ / 8, by omega⟩
    have hstepq : 2 * mahlerStep ⌊ξ⌋ = 3 * (8 * q + 2) + (8 * q + 2) % 2 := by
      rw [← hq]; exact hstep
    have hmod2 : (8 * q + 2) % 2 = 0 := by omega
    rw [hmod2, add_zero] at hstepq
    omega
  have hne3' : ⌊ξ⌋ % 8 ≠ 3 := by omega
  have hne7 : ⌊ξ⌋ % 8 ≠ 7 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ## 3. Side A3: `[1, 4096)` sharp exclusion at horizon `30` (`g = 149` witness) -/

private def killSearchLoop (g : ℤ) : ℕ → ℕ → ℤ → ℕ → ℤ → ℕ → ℤ → Bool
  | 0, _, _, _, _, _, _ => false
  | rem + 1, m, gk, bk, bgk, bj, bgj =>
    let gk1 := mahlerStep gk
    let updK := gk1 * 2 ^ m * 3 ^ bk > bgk * 2 ^ bk * 3 ^ m
    let nk := if updK then m else bk
    let ngk := if updK then gk1 else bgk
    let updJ := (2 * gk1 + 1) * 2 ^ m * 3 ^ bj < (2 * bgj + 1) * 2 ^ bj * 3 ^ m
    let nj := if updJ then m else bj
    let ngj := if updJ then gk1 else bgj
    if (2 * ngj + 1) * 2 ^ nj * 3 ^ nk ≤ 2 * ngk * 2 ^ nk * 3 ^ nj then true
    else killSearchLoop g rem (m + 1) gk1 nk ngk nj ngj

/-- `O(H)` dynamic pair-compatibility search within horizon `H`. -/
def mahlerKilledWithin (H : ℕ) (g : ℤ) : Bool :=
  match H with
  | 0 => false
  | H' + 1 => killSearchLoop g H' 1 g 0 g 0 g

private theorem killSearchLoop_sound (g : ℤ) (rem m : ℕ) (gk : ℤ) (bk : ℕ) (bgk : ℤ)
    (bj : ℕ) (bgj : ℤ)
    (hgk : gk = mahlerIter (m - 1) g) (hm1 : 1 ≤ m)
    (hbk : bk < m ∧ bgk = mahlerIter bk g)
    (hbj : bj < m ∧ bgj = mahlerIter bj g)
    (hk : killSearchLoop g rem m gk bk bgk bj bgj = true) :
    ∃ k < m + rem, ∃ j < m + rem,
      (2 * mahlerIter j g + 1) * 2 ^ j * 3 ^ k ≤ 2 * mahlerIter k g * 2 ^ k * 3 ^ j := by
  induction rem generalizing m gk bk bgk bj bgj with
  | zero => simp [killSearchLoop] at hk
  | succ rem ih =>
    dsimp only [killSearchLoop] at hk
    have hgk1 : mahlerStep gk = mahlerIter m g := by
      rw [hgk, ← mahlerIter_succ, show (m - 1) + 1 = m by omega]
    set gk1 := mahlerStep gk
    set updK := gk1 * 2 ^ m * 3 ^ bk > bgk * 2 ^ bk * 3 ^ m
    set nk := if updK then m else bk
    set ngk := if updK then gk1 else bgk
    set updJ := (2 * gk1 + 1) * 2 ^ m * 3 ^ bj < (2 * bgj + 1) * 2 ^ bj * 3 ^ m
    set nj := if updJ then m else bj
    set ngj := if updJ then gk1 else bgj
    have hnk_spec : nk < m + 1 ∧ ngk = mahlerIter nk g := by
      by_cases hu : updK
      · simp only [nk, ngk, hu, ↓reduceIte]
        exact ⟨Nat.lt_succ_self m, hgk1⟩
      · simp only [nk, ngk, hu, ↓reduceIte]
        exact ⟨Nat.lt_succ_of_lt hbk.1, hbk.2⟩
    have hnj_spec : nj < m + 1 ∧ ngj = mahlerIter nj g := by
      by_cases hu : updJ
      · simp only [nj, ngj, hu, ↓reduceIte]
        exact ⟨Nat.lt_succ_self m, hgk1⟩
      · simp only [nj, ngj, hu, ↓reduceIte]
        exact ⟨Nat.lt_succ_of_lt hbj.1, hbj.2⟩
    change (if (2 * ngj + 1) * 2 ^ nj * 3 ^ nk ≤ 2 * ngk * 2 ^ nk * 3 ^ nj then true
      else killSearchLoop g rem (m + 1) gk1 nk ngk nj ngj) = true at hk
    by_cases hkill : ((2 * ngj + 1) * 2 ^ nj * 3 ^ nk ≤ 2 * ngk * 2 ^ nk * 3 ^ nj)
    · refine ⟨nk, by omega, nj, by omega, ?_⟩
      rw [← hnk_spec.2, ← hnj_spec.2]
      exact hkill
    · simp only [hkill, ↓reduceIte] at hk
      have ih_res := ih (m + 1) gk1 nk ngk nj ngj (by simpa using hgk1) (by omega)
        hnk_spec hnj_spec hk
      simpa [show m + 1 + rem = m + (rem + 1) by omega] using ih_res

theorem mahlerKilledWithin_sound (H : ℕ) (g : ℤ) (hk : mahlerKilledWithin H g = true) :
    ∃ k < H, ∃ j < H,
      (2 * mahlerIter j g + 1) * 2 ^ j * 3 ^ k ≤ 2 * mahlerIter k g * 2 ^ k * 3 ^ j := by
  cases H with
  | zero => simp [mahlerKilledWithin] at hk
  | succ H' =>
    have hres := killSearchLoop_sound g H' 1 g 0 g 0 g (by simp) (by omega)
      ⟨by omega, by simp⟩ ⟨by omega, by simp⟩ hk
    simpa [Nat.add_comm 1 H'] using hres

def checkRangeKilled (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun off => mahlerKilledWithin 30 ((lo + off : ℕ) : ℤ))

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem checkKilled_0_ok : checkRangeKilled 1 1025 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem checkKilled_1_ok : checkRangeKilled 1025 2049 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem checkKilled_2_ok : checkRangeKilled 2049 3073 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
theorem checkKilled_3_ok : checkRangeKilled 3073 4096 = true := by decide

/-- **Extended Bounded Range `[1, 4096)` (`64×` larger than `[1, 64)`):**
NO `ξ : ℚ` with `1 ≤ ξ < 4096` satisfies `ZHorizon 30 ξ`. -/
theorem no_zHorizon_30_of_one_le_of_lt_4096 (ξ : ℚ) (h1 : 1 ≤ ξ) (h4096 : ξ < 4096) :
    ¬ ZHorizon 30 ξ := by
  intro hZ
  have hg1 : (1 : ℤ) ≤ ⌊ξ⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have hg2 : ⌊ξ⌋ < 4096 := Int.floor_lt.mpr (by exact_mod_cast h4096)
  set gN : ℕ := ⌊ξ⌋.toNat
  have hgN_eq : (gN : ℤ) = ⌊ξ⌋ := Int.toNat_of_nonneg (by omega)
  have h1g : 1 ≤ gN := by omega
  have hg4096 : gN < 4096 := by omega
  have hkill : mahlerKilledWithin 30 ⌊ξ⌋ = true := by
    rw [← hgN_eq]
    rcases (by omega : gN < 1025 ∨ (1025 ≤ gN ∧ gN < 2049) ∨ (2049 ≤ gN ∧ gN < 3073) ∨
        (3073 ≤ gN ∧ gN < 4096)) with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
    · have hc := List.all_eq_true.mp checkKilled_0_ok (gN - 1) (List.mem_range.mpr (by omega))
      simpa [show 1 + (gN - 1) = gN by omega] using hc
    · have hc := List.all_eq_true.mp checkKilled_1_ok (gN - 1025) (List.mem_range.mpr (by omega))
      simpa [show 1025 + (gN - 1025) = gN by omega] using hc
    · have hc := List.all_eq_true.mp checkKilled_2_ok (gN - 2049) (List.mem_range.mpr (by omega))
      simpa [show 2049 + (gN - 2049) = gN by omega] using hc
    · have hc := List.all_eq_true.mp checkKilled_3_ok (gN - 3073) (List.mem_range.mpr (by omega))
      simpa [show 3073 + (gN - 3073) = gN by omega] using hc
  obtain ⟨k, hk, j, hj, hle⟩ := mahlerKilledWithin_sound 30 ⌊ξ⌋ hkill
  exact absurd (zHorizon_pair_compat 30 ξ hZ k j hk hj) (not_lt.mpr hle)

def checkWitness149 : Bool :=
  (List.range 29).all fun k =>
    let gk := mahlerIter k 149
    decide (2 * gk * 2 ^ k * 2879 ≤ 2 * 3 ^ k * 430035) &&
    decide (2 * 3 ^ k * 430035 < (2 * gk + 1) * 2 ^ k * 2879)

set_option maxRecDepth 200000 in
theorem checkWitness149_ok : checkWitness149 = true := by decide

/-- **Sharpness Witness at `g = 149`:** `ξ = 430035 / 2879 ∈ [149, 150)` satisfies `ZHorizon 29 ξ`,
so horizon `30` is exact sharp on `[1, 4096)`. -/
theorem mahler_149_survives_29 :
    ∃ ξ : ℚ, 149 ≤ ξ ∧ ξ < 150 ∧ ZHorizon 29 ξ := by
  refine ⟨430035 / 2879, by norm_num, by norm_num, fun k hk => ?_⟩
  have hchk := List.all_eq_true.mp checkWitness149_ok k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hloZ, hhiZ⟩
  set gk := mahlerIter k 149
  have hloQ : (gk : ℚ) ≤ (3 / 2 : ℚ) ^ k * (430035 / 2879) := by
    have hloR : (2 * gk * 2 ^ k * 2879 : ℚ) ≤ 2 * 3 ^ k * 430035 := by exact_mod_cast hloZ
    rw [div_pow]
    have hpow : (0 : ℚ) < (2 : ℚ) ^ k * 2879 := by positivity
    rw [← sub_nonneg]
    calc (3 : ℚ) ^ k / (2 : ℚ) ^ k * (430035 / 2879) - (gk : ℚ)
        = (2 * (3 : ℚ) ^ k * 430035 - 2 * (gk : ℚ) * (2 : ℚ) ^ k * 2879) /
            (2 * (2 : ℚ) ^ k * 2879) := by field_simp
      _ ≥ 0 := div_nonneg (by linarith) (by positivity)
  have hhiQ : (3 / 2 : ℚ) ^ k * (430035 / 2879) < (gk : ℚ) + 1 / 2 := by
    have hhiR : (2 * 3 ^ k * 430035 : ℚ) < (2 * gk + 1) * 2 ^ k * 2879 := by exact_mod_cast hhiZ
    rw [div_pow, ← sub_pos]
    calc ((gk : ℚ) + 1 / 2) - (3 : ℚ) ^ k / (2 : ℚ) ^ k * (430035 / 2879)
        = ((2 * (gk : ℚ) + 1) * (2 : ℚ) ^ k * 2879 - 2 * (3 : ℚ) ^ k * 430035) /
            (2 * (2 : ℚ) ^ k * 2879) := by field_simp
      _ > 0 := div_pos (by linarith) (by positivity)
  have hfl : ⌊(3 / 2 : ℚ) ^ k * (430035 / 2879)⌋ = gk := by
    rw [Int.floor_eq_iff]
    exact ⟨hloQ, by linarith⟩
  unfold Int.fract
  rw [hfl]
  linarith

/-! ## 4. Side B1: Wrap-around `0`-centered negative `2^m` clusters -/

/-- **Wrap-Around `0`-Centered Cluster (`-(2^m)`):**
for every `m` and every `j ≤ m`, `mahlerIter j (-(2^m : ℤ)) = -((3^j : ℤ) * 2^(m - j))`,
staying negative inside `[-(3^m : ℤ), -1]` for `m + 1` consecutive steps. -/
theorem mahler_negative_power_of_two_cluster (m j : ℕ) (hj : j ≤ m) :
    mahlerIter j (-(2 ^ m : ℤ)) = -((3 ^ j : ℤ) * 2 ^ (m - j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ m := by omega
    rw [mahlerIter_succ, ih hj_le]
    have hstep : 2 * mahlerStep (-((3 ^ j : ℤ) * 2 ^ (m - j))) =
        3 * (-((3 ^ j : ℤ) * 2 ^ (m - j))) + (-((3 ^ j : ℤ) * 2 ^ (m - j))) % 2 :=
      two_mul_mahlerStep _
    have hsplit : (2 : ℤ) ^ (m - j) = 2 * (2 : ℤ) ^ (m - (j + 1)) := by
      conv_lhs => rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ']
    have heven : (-((3 ^ j : ℤ) * 2 ^ (m - j))) % 2 = 0 := by
      rw [hsplit, show -((3 ^ j : ℤ) * (2 * (2 : ℤ) ^ (m - (j + 1)))) =
          2 * (-((3 ^ j : ℤ) * (2 : ℤ) ^ (m - (j + 1)))) by ring, Int.mul_emod_right]
    rw [heven, add_zero] at hstep
    conv_rhs at hstep => rw [hsplit]
    have h3 : (3 : ℤ) ^ (j + 1) = 3 * (3 : ℤ) ^ j := by rw [pow_succ']
    rw [h3]
    linarith

/-! ## 5. Side B2 (`B-70`): Fixed-lookahead shift-pigeonhole barrier + `5/2` foil + `> 2^27` non-vacuity -/

/-- **Barrier `B-70` (`fixed_lookahead_mahler_shift_pigeonhole_barrier`):**
for ANY horizon `W L : ℕ` and ANY finite set `S ⊆ [0, 2^(W + L))` of integer floors,
some shifted length-`2^W` interval `[m * 2^W, (m + 1) * 2^W)` (`m < 2^L`) contains at least
`S.card / 2^L` elements (`S.card ≤ 2^L * count(m)`). Thus NO fixed additive lookahead
`N = W + 1 + L` can force all length-`2^W` shifts below `|S_{W+L}| / 2^L`. -/
theorem fixed_lookahead_mahler_shift_pigeonhole_barrier (W L : ℕ) (S : Finset ℤ)
    (hsub : ∀ g ∈ S, 0 ≤ g ∧ g < (2 : ℤ) ^ (W + L)) :
    ∃ (m : ℕ), m < 2 ^ L ∧
      S.card ≤ 2 ^ L *
        (S.filter (fun g => (m : ℤ) * 2 ^ W ≤ g ∧ g < ((m + 1 : ℕ) : ℤ) * 2 ^ W)).card := by
  let bin : ℕ → Finset ℤ := fun m =>
    S.filter (fun g => (m : ℤ) * 2 ^ W ≤ g ∧ g < ((m + 1 : ℕ) : ℤ) * 2 ^ W)
  have hdisj : (Finset.range (2 ^ L) : Set ℕ).PairwiseDisjoint bin := by
    intro m₁ _ m₂ _ hne
    unfold Function.onFun
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [bin, Finset.mem_filter] at hg1 hg2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : ((m₁ + 1 : ℕ) : ℤ) ≤ (m₂ : ℤ) := by exact_mod_cast hlt
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ W := by positivity
      have : ((m₁ + 1 : ℕ) : ℤ) * 2 ^ W ≤ (m₂ : ℤ) * 2 ^ W :=
        mul_le_mul_of_nonneg_right hle hpos
      omega
    · have hle : ((m₂ + 1 : ℕ) : ℤ) ≤ (m₁ : ℤ) := by exact_mod_cast hlt
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ W := by positivity
      have : ((m₂ + 1 : ℕ) : ℤ) * 2 ^ W ≤ (m₁ : ℤ) * 2 ^ W :=
        mul_le_mul_of_nonneg_right hle hpos
      omega
  have hunion : (Finset.range (2 ^ L)).biUnion bin = S := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_range, bin, Finset.mem_filter]
    constructor
    · rintro ⟨m, _, hg, _⟩; exact hg
    · intro hg
      obtain ⟨hg0, hg_lt⟩ := hsub g hg
      have h2W_pos : (0 : ℤ) < 2 ^ W := by positivity
      set mZ : ℤ := g / 2 ^ W
      have hm_nn : 0 ≤ mZ := Int.ediv_nonneg hg0 h2W_pos.le
      have hm_lt : mZ < (2 : ℤ) ^ L := by
        have hmul : (2 : ℤ) ^ (W + L) = (2 : ℤ) ^ L * 2 ^ W := by rw [pow_add, mul_comm]
        rw [hmul] at hg_lt
        exact Int.ediv_lt_of_lt_mul h2W_pos hg_lt
      have hm_eq : ((mZ.toNat : ℕ) : ℤ) = mZ := Int.toNat_of_nonneg hm_nn
      have hm_nat_lt : mZ.toNat < 2 ^ L := by
        exact_mod_cast (by omega : ((mZ.toNat : ℕ) : ℤ) < (2 : ℤ) ^ L)
      refine ⟨mZ.toNat, hm_nat_lt, hg, ?_⟩
      have hm_div := Int.emod_add_mul_ediv g ((2 : ℤ) ^ W)
      have hm_mod_nn : 0 ≤ g % 2 ^ W := Int.emod_nonneg g h2W_pos.ne'
      have hm_mod_lt : g % 2 ^ W < 2 ^ W := Int.emod_lt_of_pos g h2W_pos
      have hm_succ : ((mZ.toNat + 1 : ℕ) : ℤ) * 2 ^ W = (2 : ℤ) ^ W * mZ + 2 ^ W := by
        rw [Nat.cast_add, Nat.cast_one, hm_eq]; ring
      rw [hm_eq, mul_comm mZ (2 ^ W), hm_succ]
      dsimp only [mZ] at hm_div ⊢
      omega
  have hsum : S.card = ∑ m ∈ Finset.range (2 ^ L), (bin m).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  by_contra hnone
  push Not at hnone
  have hlt_sum : ∑ m ∈ Finset.range (2 ^ L), (2 ^ L * (bin m).card) <
      ∑ _m ∈ Finset.range (2 ^ L), S.card :=
    Finset.sum_lt_sum (fun m hm => le_of_lt (hnone m (Finset.mem_range.mp hm)))
      ⟨0, Finset.mem_range.mpr (Nat.pow_pos (by decide : 0 < 2)),
        hnone 0 (Nat.pow_pos (by decide : 0 < 2))⟩
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
  exact Nat.lt_irrefl _ hlt_sum

/-- **Foil (`5/2` slope) & Non-Vacuity (`> 2^27`):**
1. For `5/2`, every shifted window at horizon `W + 1 + L` achieves exact maximum `2^W`
   (by `fiveHalves_classes_card`).
2. For `3/2`, `ZHorizon 30 (2^30)` (`2^30 > 2^27`) and `mahler_negative_power_of_two_cluster 30`
   (`-(2^30)`) inhabit Side A and Side B above `2^27`. -/
example :
    (∀ W L : ℕ, ∃ S : Finset ℤ, (∀ g ∈ S, 0 ≤ g ∧ g < (2 : ℤ) ^ (W + L)) ∧
      (∀ g ∈ S, ∃ ξ : ℚ, SlopeHorizon (5 / 2) (W + 1 + L) ξ ∧ ⌊ξ⌋ = g) ∧
      S.card = 2 ^ (W + L)) ∧
    ((2 : ℚ) ^ 27 < (2 : ℚ) ^ 30 ∧ ZHorizon 30 ((2 : ℚ) ^ 30) ∧
      mahlerIter 10 (-(2 ^ 30 : ℤ)) = -((3 ^ 10 : ℤ) * 2 ^ 20)) := by
  refine ⟨fun W L => ?_, by norm_num, (two_pow_horizon_exact 30).1.mono (by norm_num),
    mahler_negative_power_of_two_cluster 30 10 (by decide)⟩
  refine ⟨Finset.Ico 0 ((2 : ℤ) ^ (W + L)), fun g hg => ?_, fun g _ => ?_, ?_⟩
  · simpa using Finset.mem_Ico.mp hg
  · obtain ⟨ξ, hfl, _, hH⟩ := fiveHalves_every_floor_survives (W + 1 + L) g
    exact ⟨ξ, hH, hfl⟩
  · rw [Int.card_Ico, sub_zero, show (2 : ℤ) ^ (W + L) = ((2 ^ (W + L) : ℕ) : ℤ) by norm_cast,
      Int.toNat_natCast]

end CollatzSynthesis.MahlerDyadicShellAndClusterBarrier

#print axioms CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.mahler_dyadic_shell_exit_two_steps
#print axioms CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.zHorizon_four_mod_eight_mem
#print axioms CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.mahlerKilledWithin_sound
#print axioms CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.no_zHorizon_30_of_one_le_of_lt_4096
#print axioms CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.mahler_149_survives_29
#print axioms CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.mahler_negative_power_of_two_cluster
#print axioms CollatzSynthesis.MahlerDyadicShellAndClusterBarrier.fixed_lookahead_mahler_shift_pigeonhole_barrier
