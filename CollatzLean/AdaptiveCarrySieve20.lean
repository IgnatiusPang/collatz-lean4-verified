import CollatzLean.WindowShieldedSieve16
import CollatzLean.AdaptiveCarrySieve20Cert

namespace CollatzLean

/-!
# Phase 64 Milestone 1: Adaptive 2-stage (16 + 4 = 20) carry-transfer sieve

Stage 1 (`WindowShieldedSieve16`) shields `29,864` of the `32,768` odd residues modulo `2^16`;
each of them lifts to `16` odd residues modulo `2^20` (`adaptive_sieve20_base_lift`).
Stage 2 re-examines only the `2,904 * 16 = 46,464` children of the unshielded parents at window
`W = 20` and shields `14,733` of them (`adaptive_sieve20_child_sound`), each verified by a
pure-kernel `rfl` shard check (zero `Lean.ofReduceBool`) fed into
`lsb_window_valuation_shielded_drop` at `W = 20`.

Total (`adaptive_sieve20_density`): `16 * 29,864 + 14,733 = 492,557 / 524,288` (about `93.95%`)
of the odd residues modulo `2^20` contract pointwise for every upper part `u ≥ 1`.

Certificate entries are `e = 32 * r + k` (`r = e / 32` the odd residue, `k = e % 32` the step
count), strictly increasing in `r` (`adaptive_sieve20_children_sorted`).
-/

private theorem val2_two_pow_mul_odd_w20 (v t : Nat) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    rw [ih]

private theorem stripTwosFuel_spec_w20 (fuel acc m : Nat) (hm : 1 ≤ m) :
    2 ^ (stripTwosFuel fuel acc m).1 * (stripTwosFuel fuel acc m).2 = 2 ^ acc * m ∧
    1 ≤ (stripTwosFuel fuel acc m).2 := by
  induction fuel generalizing acc m with
  | zero => exact ⟨rfl, hm⟩
  | succ fuel ih =>
    rw [stripTwosFuel]
    have hne : m ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hm2 : 1 ≤ m / 2 := by omega
      have ih' := ih (acc + 1) (m / 2) hm2
      rw [Nat.pow_succ, Nat.mul_assoc (2 ^ acc) 2 (m / 2)] at ih'
      have hdm : 2 * (m / 2) = m := by omega
      rw [hdm] at ih'
      exact ih'
    · simp only [hev, ↓reduceIte]
      exact ⟨trivial, hm⟩

/-- One Syracuse step with its `2`-adic valuation, stripping at most `24 ≥ 20` factors of two. -/
def syracuseStepCheck20 (x : Nat) : Option (Nat × Nat) :=
  let pr := stripTwosFuel 24 0 (3 * x + 1)
  if pr.2 % 2 = 1 then some (pr.2, pr.1) else none

private theorem syracuseStepCheck20_sound {x nx v : Nat}
    (hs : syracuseStepCheck20 x = some (nx, v)) :
    nx = syracuseStep x ∧ v = syracuseVal x := by
  unfold syracuseStepCheck20 at hs
  dsimp at hs
  have hsp := (stripTwosFuel_spec_w20 24 0 (3 * x + 1) (by omega)).1
  rw [Nat.pow_zero, Nat.one_mul] at hsp
  generalize stripTwosFuel 24 0 (3 * x + 1) = pr at hs hsp
  by_cases hodd : pr.2 % 2 = 1
  · simp only [hodd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have heq : 3 * x + 1 = 2 ^ pr.1 * pr.2 := hsp.symm
    refine ⟨?_, ?_⟩
    · unfold syracuseStep
      rw [heq, oddPart_two_pow_mul_odd_62 _ _ hodd]
    · unfold syracuseVal
      rw [heq, val2_two_pow_mul_odd_w20 _ _ hodd]
  · simp [hodd] at hs

/-- `k` checked Syracuse steps, tracking the valuation sum (kept `< 20`) and `3 ^ k`. -/
def iterSyracuseCheck20 : Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, x, S, p3 => some (x, S, p3)
  | k + 1, x, S, p3 =>
      match syracuseStepCheck20 x with
      | none => none
      | some (nx, v) =>
          if S + v < 20 then iterSyracuseCheck20 k nx (S + v) (3 * p3) else none

private theorem sumSyracuseVal_succ_step_w20 (k x : Nat) :
    sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x) := by
  unfold sumSyracuseVal
  rw [Nat.add_comm k 1, sumBelow_add]
  have h1 : sumBelow (fun i => syracuseVal (iterSyracuse i x)) 1 = syracuseVal x := by
    rw [sumBelow, sumBelow]; simp [iterSyracuse]
  rw [h1]
  congr 1
  have hcon : ∀ i, i < k →
      syracuseVal (iterSyracuse (1 + i) x) = syracuseVal (iterSyracuse i (syracuseStep x)) := by
    intro i _
    rw [iterSyracuse_add 1 i x]; rfl
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumBelow, sumBelow, ih (fun i hi => hcon i (by omega)), hcon m (by omega)]

private theorem iterSyracuseCheck20_sound :
    ∀ (k x S p3 xf Sf p3f : Nat),
      S < 20 →
      iterSyracuseCheck20 k x S p3 = some (xf, Sf, p3f) →
      xf = iterSyracuse k x ∧ Sf = S + sumSyracuseVal k x ∧ Sf < 20 ∧ p3f = p3 * 3 ^ k
  | 0, x, S, p3, xf, Sf, p3f, hS, h => by
    simp only [iterSyracuseCheck20, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, by simp [sumSyracuseVal, sumBelow], hS, by simp⟩
  | k + 1, x, S, p3, xf, Sf, p3f, _hS, h => by
    unfold iterSyracuseCheck20 at h
    cases hst : syracuseStepCheck20 x with
    | none => simp [hst] at h
    | some pr =>
      rcases pr with ⟨nx, v⟩
      simp only [hst] at h
      by_cases hlt : S + v < 20
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨hnx, hv⟩ := syracuseStepCheck20_sound hst
        obtain ⟨ih_x, ih_S, ih_lt, ih_p3⟩ :=
          iterSyracuseCheck20_sound k nx (S + v) (3 * p3) xf Sf p3f hlt h
        refine ⟨?_, ?_, ih_lt, ?_⟩
        · rw [ih_x, hnx, Nat.add_comm k 1, iterSyracuse_add 1 k x]; rfl
        · rw [ih_S, hnx, hv, sumSyracuseVal_succ_step_w20, Nat.add_assoc]
        · rw [ih_p3, Nat.pow_succ]
          calc (3 * p3) * 3 ^ k = p3 * 3 * 3 ^ k := by rw [Nat.mul_comm 3 p3]
            _ = p3 * (3 * 3 ^ k) := Nat.mul_assoc _ _ _
            _ = p3 * (3 ^ k * 3) := by rw [Nat.mul_comm 3 (3 ^ k)]
      · simp [hlt] at h

/-- Checks one certificate entry `e = 32 * r + k` against the running lower bound `lo`:
`lo < r`, `r` odd, `r < 2^20`, `1 ≤ k`, the `mod 2^16` parent is unshielded, and the three
valuation-shield conditions hold at `W = 20`. -/
def verifyW20Entry (lo e : Nat) : Bool :=
  match iterSyracuseCheck20 (e % 32) (e / 32) 0 1 with
  | none => false
  | some (xf, Sf, p3f) =>
      decide (lo < e / 32) && decide (e / 32 % 2 = 1) && decide (e / 32 < 2 ^ 20) &&
      decide (1 ≤ e % 32) && decide (w16Witness ((e / 32 % 65536) / 2) = 0) &&
      decide (p3f < 2 ^ Sf) && decide (xf < e / 32 + (2 ^ 20 - 2 ^ (20 - Sf) * p3f))

/-- The per-entry conclusion: a genuinely new (parent-unshielded) odd residue modulo `2^20`
contracting after `e % 32` Syracuse steps for every upper part `u ≥ 1`. -/
private def W20EntryGood (e : Nat) : Prop :=
  (e / 32) % 2 = 1 ∧ e / 32 < 2 ^ 20 ∧ w16Witness ((e / 32 % 65536) / 2) = 0 ∧ 1 ≤ e % 32 ∧
  ∀ u : Nat, 1 ≤ u →
    iterSyracuse (e % 32) (2 ^ 20 * u + e / 32) < 2 ^ 20 * u + e / 32

private theorem verifyW20Entry_sound {lo e : Nat} (h : verifyW20Entry lo e = true) :
    lo < e / 32 ∧ W20EntryGood e := by
  unfold verifyW20Entry at h
  cases hit : iterSyracuseCheck20 (e % 32) (e / 32) 0 1 with
  | none => simp [hit] at h
  | some tri =>
    rcases tri with ⟨xf, Sf, p3f⟩
    simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hlo, hodd⟩, hlt⟩, hk⟩, hw⟩, hratio⟩, hrem⟩ := h
    obtain ⟨hxf, hSf, hSf20, hp3f⟩ :=
      iterSyracuseCheck20_sound (e % 32) (e / 32) 0 1 xf Sf p3f (by decide) hit
    rw [Nat.zero_add] at hSf
    rw [Nat.one_mul] at hp3f
    subst hxf hSf hp3f
    exact ⟨hlo, hodd, hlt, hw, hk, fun u hu =>
      lsb_window_valuation_shielded_drop (e / 32) 20 (e % 32) u hu hodd hk hSf20 hratio hrem⟩

/-- Checks a shard with running strict lower bound `lo`; returns the last residue seen. -/
def verifyW20List : Nat → List Nat → Option Nat
  | lo, [] => some lo
  | lo, e :: es => if verifyW20Entry lo e = true then verifyW20List (e / 32) es else none

private def W20Good (lo hi : Nat) (es : List Nat) : Prop :=
  lo ≤ hi ∧ (∀ e ∈ es, lo < e / 32 ∧ e / 32 ≤ hi ∧ W20EntryGood e) ∧
  es.Pairwise (fun a b => a / 32 < b / 32)

private theorem verifyW20List_sound :
    ∀ (es : List Nat) (lo hi : Nat), verifyW20List lo es = some hi → W20Good lo hi es
  | [], lo, hi, h => by
    simp only [verifyW20List, Option.some.injEq] at h
    subst h
    exact ⟨Nat.le_refl _, fun e he => (by cases he), List.Pairwise.nil⟩
  | e :: es, lo, hi, h => by
    unfold verifyW20List at h
    by_cases hc : verifyW20Entry lo e = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨hlo, hgood⟩ := verifyW20Entry_sound hc
      obtain ⟨hle, hall, hpw⟩ := verifyW20List_sound es (e / 32) hi h
      refine ⟨by omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hxe | hx
        · subst hxe
          exact ⟨hlo, hle, hgood⟩
        · obtain ⟨h1, h2, h3⟩ := hall x hx
          exact ⟨by omega, h2, h3⟩
      · exact List.pairwise_cons.mpr ⟨fun x hx => (hall x hx).1, hpw⟩
    · simp [hc] at h

private theorem W20Good_append {lo mid hi : Nat} {a b : List Nat}
    (ha : W20Good lo mid a) (hb : W20Good mid hi b) : W20Good lo hi (a ++ b) := by
  obtain ⟨h1, ha2, ha3⟩ := ha
  obtain ⟨h2, hb2, hb3⟩ := hb
  refine ⟨by omega, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨x, y, z⟩ := ha2 e he
      exact ⟨x, by omega, z⟩
    · obtain ⟨x, y, z⟩ := hb2 e he
      exact ⟨by omega, y, z⟩
  · refine List.pairwise_append.mpr ⟨ha3, hb3, fun x hx y hy => ?_⟩
    have hx' := (ha2 x hx).2.1
    have hy' := (hb2 y hy).1
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard0_ok :
    verifyW20List 0 w20Shard0 = some 35599 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard0_length : w20Shard0.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard1_ok :
    verifyW20List 35599 w20Shard1 = some 71359 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard1_length : w20Shard1.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard2_ok :
    verifyW20List 71359 w20Shard2 = some 108007 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard2_length : w20Shard2.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard3_ok :
    verifyW20List 108007 w20Shard3 = some 146343 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard3_length : w20Shard3.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard4_ok :
    verifyW20List 146343 w20Shard4 = some 182479 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard4_length : w20Shard4.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard5_ok :
    verifyW20List 182479 w20Shard5 = some 218727 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard5_length : w20Shard5.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard6_ok :
    verifyW20List 218727 w20Shard6 = some 254811 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard6_length : w20Shard6.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard7_ok :
    verifyW20List 254811 w20Shard7 = some 291023 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard7_length : w20Shard7.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard8_ok :
    verifyW20List 291023 w20Shard8 = some 328095 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard8_length : w20Shard8.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard9_ok :
    verifyW20List 328095 w20Shard9 = some 364591 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard9_length : w20Shard9.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard10_ok :
    verifyW20List 364591 w20Shard10 = some 400447 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard10_length : w20Shard10.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard11_ok :
    verifyW20List 400447 w20Shard11 = some 436687 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard11_length : w20Shard11.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard12_ok :
    verifyW20List 436687 w20Shard12 = some 473767 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard12_length : w20Shard12.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard13_ok :
    verifyW20List 473767 w20Shard13 = some 510079 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard13_length : w20Shard13.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard14_ok :
    verifyW20List 510079 w20Shard14 = some 546971 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard14_length : w20Shard14.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard15_ok :
    verifyW20List 546971 w20Shard15 = some 583551 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard15_length : w20Shard15.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard16_ok :
    verifyW20List 583551 w20Shard16 = some 619487 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard16_length : w20Shard16.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard17_ok :
    verifyW20List 619487 w20Shard17 = some 655079 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard17_length : w20Shard17.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard18_ok :
    verifyW20List 655079 w20Shard18 = some 691519 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard18_length : w20Shard18.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard19_ok :
    verifyW20List 691519 w20Shard19 = some 729023 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard19_length : w20Shard19.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard20_ok :
    verifyW20List 729023 w20Shard20 = some 765855 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard20_length : w20Shard20.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard21_ok :
    verifyW20List 765855 w20Shard21 = some 802887 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard21_length : w20Shard21.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard22_ok :
    verifyW20List 802887 w20Shard22 = some 839271 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard22_length : w20Shard22.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard23_ok :
    verifyW20List 839271 w20Shard23 = some 873983 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard23_length : w20Shard23.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard24_ok :
    verifyW20List 873983 w20Shard24 = some 909295 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard24_length : w20Shard24.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard25_ok :
    verifyW20List 909295 w20Shard25 = some 946011 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard25_length : w20Shard25.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard26_ok :
    verifyW20List 946011 w20Shard26 = some 984219 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard26_length : w20Shard26.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard27_ok :
    verifyW20List 984219 w20Shard27 = some 1019343 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard27_length : w20Shard27.length = 512 := by
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem w20Shard28_ok :
    verifyW20List 1019343 w20Shard28 = some 1048511 := by
  rfl

set_option maxRecDepth 65536 in
private theorem w20Shard28_length : w20Shard28.length = 397 := by
  rfl

/-- All `14,733` stage-2 certificate entries, in increasing residue order. -/
def w20Children : List Nat :=
  w20Shard0 ++ w20Shard1 ++ w20Shard2 ++ w20Shard3 ++ w20Shard4 ++ w20Shard5 ++ w20Shard6 ++
  w20Shard7 ++ w20Shard8 ++ w20Shard9 ++ w20Shard10 ++ w20Shard11 ++ w20Shard12 ++ w20Shard13 ++
  w20Shard14 ++ w20Shard15 ++ w20Shard16 ++ w20Shard17 ++ w20Shard18 ++ w20Shard19 ++ w20Shard20 ++
  w20Shard21 ++ w20Shard22 ++ w20Shard23 ++ w20Shard24 ++ w20Shard25 ++ w20Shard26 ++ w20Shard27 ++
  w20Shard28

private theorem w20Children_good : W20Good 0 1048511 w20Children := by
  have h0 := verifyW20List_sound _ _ _ w20Shard0_ok
  have h1 := W20Good_append h0 (verifyW20List_sound _ _ _ w20Shard1_ok)
  have h2 := W20Good_append h1 (verifyW20List_sound _ _ _ w20Shard2_ok)
  have h3 := W20Good_append h2 (verifyW20List_sound _ _ _ w20Shard3_ok)
  have h4 := W20Good_append h3 (verifyW20List_sound _ _ _ w20Shard4_ok)
  have h5 := W20Good_append h4 (verifyW20List_sound _ _ _ w20Shard5_ok)
  have h6 := W20Good_append h5 (verifyW20List_sound _ _ _ w20Shard6_ok)
  have h7 := W20Good_append h6 (verifyW20List_sound _ _ _ w20Shard7_ok)
  have h8 := W20Good_append h7 (verifyW20List_sound _ _ _ w20Shard8_ok)
  have h9 := W20Good_append h8 (verifyW20List_sound _ _ _ w20Shard9_ok)
  have h10 := W20Good_append h9 (verifyW20List_sound _ _ _ w20Shard10_ok)
  have h11 := W20Good_append h10 (verifyW20List_sound _ _ _ w20Shard11_ok)
  have h12 := W20Good_append h11 (verifyW20List_sound _ _ _ w20Shard12_ok)
  have h13 := W20Good_append h12 (verifyW20List_sound _ _ _ w20Shard13_ok)
  have h14 := W20Good_append h13 (verifyW20List_sound _ _ _ w20Shard14_ok)
  have h15 := W20Good_append h14 (verifyW20List_sound _ _ _ w20Shard15_ok)
  have h16 := W20Good_append h15 (verifyW20List_sound _ _ _ w20Shard16_ok)
  have h17 := W20Good_append h16 (verifyW20List_sound _ _ _ w20Shard17_ok)
  have h18 := W20Good_append h17 (verifyW20List_sound _ _ _ w20Shard18_ok)
  have h19 := W20Good_append h18 (verifyW20List_sound _ _ _ w20Shard19_ok)
  have h20 := W20Good_append h19 (verifyW20List_sound _ _ _ w20Shard20_ok)
  have h21 := W20Good_append h20 (verifyW20List_sound _ _ _ w20Shard21_ok)
  have h22 := W20Good_append h21 (verifyW20List_sound _ _ _ w20Shard22_ok)
  have h23 := W20Good_append h22 (verifyW20List_sound _ _ _ w20Shard23_ok)
  have h24 := W20Good_append h23 (verifyW20List_sound _ _ _ w20Shard24_ok)
  have h25 := W20Good_append h24 (verifyW20List_sound _ _ _ w20Shard25_ok)
  have h26 := W20Good_append h25 (verifyW20List_sound _ _ _ w20Shard26_ok)
  have h27 := W20Good_append h26 (verifyW20List_sound _ _ _ w20Shard27_ok)
  have h28 := W20Good_append h27 (verifyW20List_sound _ _ _ w20Shard28_ok)
  exact h28

/-- Every stage-2 entry `e = 32 * r + k` names an odd residue `r < 2^20` whose `mod 2^16` parent
is unshielded at `W = 16`, and which contracts after `k ≥ 1` Syracuse steps for all `u ≥ 1`. -/
theorem adaptive_sieve20_child_sound :
    ∀ e ∈ w20Children,
      (e / 32) % 2 = 1 ∧ e / 32 < 2 ^ 20 ∧ w16Witness ((e / 32 % 65536) / 2) = 0 ∧
      1 ≤ e % 32 ∧
      ∀ u : Nat, 1 ≤ u →
        iterSyracuse (e % 32) (2 ^ 20 * u + e / 32) < 2 ^ 20 * u + e / 32 :=
  fun e he => (w20Children_good.2.1 e he).2.2

theorem adaptive_sieve20_children_length : w20Children.length = 14733 := by
  simp only [w20Children, List.length_append,
    w20Shard0_length, w20Shard1_length, w20Shard2_length, w20Shard3_length, w20Shard4_length,
    w20Shard5_length, w20Shard6_length, w20Shard7_length, w20Shard8_length, w20Shard9_length,
    w20Shard10_length, w20Shard11_length, w20Shard12_length, w20Shard13_length, w20Shard14_length,
    w20Shard15_length, w20Shard16_length, w20Shard17_length, w20Shard18_length, w20Shard19_length,
    w20Shard20_length, w20Shard21_length, w20Shard22_length, w20Shard23_length, w20Shard24_length,
    w20Shard25_length, w20Shard26_length, w20Shard27_length, w20Shard28_length]

/-- The stage-2 residues are strictly increasing, hence pairwise distinct. -/
theorem adaptive_sieve20_children_sorted :
    w20Children.Pairwise (fun a b => a / 32 < b / 32) :=
  w20Children_good.2.2

/-- Stage-1 lift: a residue shielded at `W = 16` stays shielded on all `16` of its lifts
modulo `2^20` (the extra `4` bits `a` are absorbed into the upper part). -/
theorem adaptive_sieve20_base_lift (j : Nat) (hj : j < 32768) (hk : 0 < w16Witness j)
    (a u : Nat) (hau : 1 ≤ 16 * u + a) :
    iterSyracuse (w16Witness j) (2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1))) <
      2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1)) := by
  have h := window_shielded_sieve16_universal_sound j hj hk (16 * u + a) hau
  have he : 2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1)) = 2 ^ 16 * (16 * u + a) + (2 * j + 1) := by
    omega
  rw [he]
  exact h

/-- Adaptive density: `16 * 29,864 + 14,733 = 492,557` of the `524,288` odd residues modulo
`2^20` (about `93.95%`) are shielded. The two families are disjoint because every stage-2
residue has an unshielded parent (`adaptive_sieve20_child_sound`). -/
theorem adaptive_sieve20_density :
    16 * sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 32768 + w20Children.length =
      492557 := by
  rw [window_shielded_sieve16_density, adaptive_sieve20_children_length]

private theorem w20Shard0_subset {e : Nat} (he : e ∈ w20Shard0) : e ∈ w20Children := by
  simp only [w20Children, List.mem_append, he, true_or]

/-- Non-vacuity witness: the first stage-2 child `r = 359` (`k = 10`) at
`n = 2^20 * 129 + 359 = 135,266,663 > 2^27`. -/
example : 134217728 < 2 ^ 20 * 129 + 359 ∧
    iterSyracuse 10 (2 ^ 20 * 129 + 359) < 2 ^ 20 * 129 + 359 :=
  ⟨by decide,
    (adaptive_sieve20_child_sound 11498
      (w20Shard0_subset (by rw [w20Shard0]; exact List.mem_cons_self))).2.2.2.2 129 (by decide)⟩

end CollatzLean
