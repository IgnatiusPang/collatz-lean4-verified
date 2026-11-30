/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.CylinderPauliRLTLift
import CollatzSynthesis.CylinderLasserre2Cert

/-!
# Barrier `B-69`: Full Lasserre Level-2 Sum-of-Squares SDP Cylinder Barrier

Upgrades `B-63` (`CylinderPauliRLTLift.lean`, Level-2 Sherali–Adams LP) to the **full Lasserre
Level-2 Sum-of-Squares SDP relaxation** (`CausalCylinderLevel2SA S B A M ∧ IsLasserreLevel2PSD S B M`),
requiring the entire `(1 + 3·S·B) × (1 + 3·S·B)` augmented moment matrix `augMoment M` to be
positive semidefinite (`∀ v, 0 ≤ vᵀ M_aug v`):

1. **Strict Separation Above `B-63` (`certSA2_28_17_4_not_lasserre_psd`):**
   Explicit `6`-point integer witness on `(none, x_{0,0}, x_{0,2}, x_{0,3}, c_{0,3}, z_{0,1})` with
   weights `(-5, 3, 3, 3, -2, 1)` proves `B-63`'s pseudodistribution `M_sa` violates
   `IsLasserreLevel2PSD 28 4` (`vᵀ M_sa v = -2462627304 / 30310156800 < 0`; verified in `< 0.2s`
   alongside the full `337`-entry witness `b63NegVec` in `CylinderLasserre2Cert`).
2. **Side A (`causal_cylinder_fixed_word_lasserre2_refutes_ghostWord28`):**
   When `w` is fixed, Lasserre-2 refutes `ghostWord28` (`D = 2^28 - 9 > 2^27, wordC = 5`) at
   every bit width `B ≥ 1`.
3. **Side B — Barrier `B-69` (`free_word_lasserre_level2_sdp_cylinder_barrier_7_3_4` &
   `free_word_lasserre_level2_sdp_cylinder_barrier_28_3_16`):**
   - On `(S = 7, B = 3, A = 4)` (`2^7 - 3^4 = 47 > 0`, zero `{0, 1}` integer cycles), the
     LLL-reduced exact rational Gram + symmetric diagonal-dominance certificate (`CylinderLasserre2Cert`)
     realizes a **strictly PSD** Level-2 Lasserre moment matrix `M₇` via pure-kernel `by decide`.
   - `4`-fold periodic lifting (`t ↦ t % 7`) lifts `M₇` to `(S = 28, B = 3, A = 16)`
     (`D = 2^28 - 3^16 = 225,388,735 > 2^27`, zero `{0, 1}` integer solutions), proving
     `∃ M₂₈, CausalCylinderLevel2SA 28 3 16 M₂₈ ∧ IsLasserreLevel2PSD 28 3 M₂₈`.

Lab: `simulations/discovery/cylinder_lasserre2_sdp_lab.py`.
-/

namespace CollatzSynthesis.CylinderLasserre2SDPBarrier

open scoped BigOperators
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.HigherOrderHornerSyzygyBarrier
open CollatzSynthesis.CausalConeLPBarrier
open CollatzSynthesis.PauliBooleanCarryBarrier
open CollatzSynthesis.PauliRLTIntegrality
open CollatzSynthesis.CylinderSA2Cert
open CollatzSynthesis.CylinderPauliRLTLift
open CollatzSynthesis.CylinderLasserre2Cert

/-! ## 1. Augmented moment matrix and `IsLasserreLevel2PSD` -/

/-- Index into the `(1 + 3·S·B) × (1 + 3·S·B)` Lasserre Level-2 augmented moment matrix:
`none` represents the constant monomial `1`, and `some p` represents variable `p : CylVar S B`. -/
abbrev AugCylVar (S B : ℕ) := Option (CylVar S B)

/-- Augmented moment matrix `M_aug` built from pairwise moment matrix `M : CylVar S B → CylVar S B → ℝ`. -/
def augMoment {S B : ℕ} (M : CylVar S B → CylVar S B → ℝ) :
    AugCylVar S B → AugCylVar S B → ℝ
  | none, none => 1
  | none, some p => M p p
  | some p, none => M p p
  | some p, some q => M p q

/-- **Full Lasserre Level-2 SDP condition:** the augmented moment matrix is positive semidefinite
(`∀ v, 0 ≤ ∑ i, ∑ j, v i * augMoment M i j * v j`). -/
def IsLasserreLevel2PSD (S B : ℕ) (M : CylVar S B → CylVar S B → ℝ) : Prop :=
  ∀ v : AugCylVar S B → ℝ,
    0 ≤ ∑ i : AugCylVar S B, ∑ j : AugCylVar S B, v i * augMoment M i j * v j

/-! ## 2. Strict separation above `B-63` (`certSA2_28_17_4` fails PSD) -/

/-- Exact rational lookup for the `337 × 337` augmented matrix of `B-63` (`S=28, B=4`). -/
def mSALookup (i j : ℕ) : Int :=
  if i = 0 ∧ j = 0 then denSA2
  else if i = 0 then
    let a := (j - 1) % 12
    sa2Lookup 0 a a
  else if j = 0 then
    let a := (i - 1) % 12
    sa2Lookup 0 a a
  else
    let t1 := (i - 1) / 12
    let a := (i - 1) % 12
    let t2 := (j - 1) / 12
    let b := (j - 1) % 12
    sa2Lookup ((t2 + 28 - t1) % 28) a b

def negMinorIdx6 : List (ℕ × Int) :=
  [(0, -5), (1, 3), (3, 3), (4, 3), (8, -2), (10, 1)]

def checkSA2NegMinor : Int :=
  (negMinorIdx6.map fun (i, vi) =>
    vi * ((negMinorIdx6.map fun (j, vj) => mSALookup i j * vj).foldl (· + ·) 0)).foldl (· + ·) 0

set_option maxRecDepth 8192 in
theorem checkSA2NegMinor_lt : checkSA2NegMinor < 0 := by decide

private def pts6 : Fin 6 → AugCylVar 28 4
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨2, _⟩ => some (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨3, _⟩ => some (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩)
  | ⟨4, _⟩ => some (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩)
  | ⟨5, _⟩ => some (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)

private def idx6 : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 10

private def wts6 : Fin 6 → Int
  | ⟨0, _⟩ => -5
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => -2
  | ⟨5, _⟩ => 1

private lemma pts6_inj : Function.Injective pts6 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pts6]

private lemma augMoment_pts6_eq (a b : Fin 6) :
    augMoment sa2Moment (pts6 a) (pts6 b) = (mSALookup (idx6 a) (idx6 b) : ℝ) / (denSA2 : ℝ) := by
  have hden0 : (denSA2 : ℝ) ≠ 0 := by
    have : 0 < denSA2 := by decide
    exact_mod_cast this.ne'
  fin_cases a <;> fin_cases b <;>
    simp [pts6, idx6, augMoment, sa2Moment, mSALookup, locIdx, div_self hden0]

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Int) (z : Int) :
    (l.map f).foldl (· + ·) z = z + (l.map f).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [ih (z + f a)]
    ring

private lemma list_map_range_sum_eq (n : ℕ) (f : ℕ → Int) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma checkSA2NegMinor_eq :
    checkSA2NegMinor =
      ∑ a : Fin 6, (wts6 a) * (∑ b : Fin 6, mSALookup (idx6 a) (idx6 b) * wts6 b) := by
  dsimp only [checkSA2NegMinor, negMinorIdx6, List.map, List.foldl]
  simp only [Fin.sum_univ_six, wts6, idx6]
  ring

/-- **Strict Separation (`certSA2_28_17_4_not_lasserre_psd`):**
the explicit rational Level-2 SA matrix `sa2Moment` from `B-63` satisfies `CausalCylinderLevel2SA 28 4 17`
yet is NOT positive semidefinite (and thus fails `IsLasserreLevel2PSD 28 4`). -/
theorem certSA2_28_17_4_not_lasserre_psd :
    let M_sa : CylVar 28 4 → CylVar 28 4 → ℝ := fun p q =>
      (sa2Lookup ((q.1.1 + 28 - p.1.1) % 28) (locIdx p.2) (locIdx q.2) : ℝ) / (denSA2 : ℝ)
    CausalCylinderLevel2SA 28 4 17 M_sa ∧ ¬ IsLasserreLevel2PSD 28 4 M_sa := by
  intro M_sa
  change CausalCylinderLevel2SA 28 4 17 sa2Moment ∧ ¬ IsLasserreLevel2PSD 28 4 sa2Moment
  refine ⟨checkCylinderSA2Cert_witness_sound checkCylinderSA2Cert_valid, ?_⟩
  intro hpsd
  set v : AugCylVar 28 4 → ℝ := fun p => ∑ a : Fin 6, if p = pts6 a then (wts6 a : ℝ) else 0
  have hv_pts : ∀ a : Fin 6, v (pts6 a) = (wts6 a : ℝ) := by
    intro a
    dsimp [v]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [pts6_inj.ne hb.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hv_zero : ∀ p : AugCylVar 28 4, p ∉ Finset.image pts6 Finset.univ → v p = 0 := by
    intro p hp
    dsimp [v]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : p ≠ pts6 a := by
      intro heq; apply hp; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq.symm⟩
    simp [hne]
  have hnn := hpsd v
  have hS_sub : (Finset.image pts6 Finset.univ : Finset (AugCylVar 28 4)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum_eq :
      (∑ p : AugCylVar 28 4, ∑ q : AugCylVar 28 4, v p * augMoment sa2Moment p q * v q) =
        (checkSA2NegMinor : ℝ) / (denSA2 : ℝ) := by
    have houter : (∑ p : AugCylVar 28 4, ∑ q : AugCylVar 28 4, v p * augMoment sa2Moment p q * v q) =
        ∑ p ∈ Finset.image pts6 Finset.univ,
          ∑ q ∈ Finset.image pts6 Finset.univ, v p * augMoment sa2Moment p q * v q := by
      rw [← Finset.sum_subset hS_sub (fun p _ hp => by
        have hv0 := hv_zero p hp; simp [hv0])]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_subset hS_sub (fun q _ hq => by
        have hv0 := hv_zero q hq; simp [hv0])]
    rw [houter, Finset.sum_image (fun a _ b _ h => pts6_inj h)]
    have hinner : ∀ a : Fin 6,
        (∑ q ∈ Finset.image pts6 Finset.univ, v (pts6 a) * augMoment sa2Moment (pts6 a) q * v q) =
          ((wts6 a : ℝ) * ∑ b : Fin 6, (mSALookup (idx6 a) (idx6 b) : ℝ) * (wts6 b : ℝ)) /
            (denSA2 : ℝ) := by
      intro a
      rw [Finset.sum_image (fun c _ d _ h => pts6_inj h), Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hv_pts a, hv_pts b, augMoment_pts6_eq a b]
      ring
    rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.sum_div]
    have hcm : (∑ a : Fin 6, (wts6 a : ℝ) * ∑ b : Fin 6, (mSALookup (idx6 a) (idx6 b) : ℝ) * (wts6 b : ℝ)) =
        (checkSA2NegMinor : ℝ) := by
      have hc := congrArg (Int.cast : Int → ℝ) checkSA2NegMinor_eq.symm
      push_cast at hc
      exact hc
    rw [hcm]
  have hden_pos : (0 : ℝ) < (denSA2 : ℝ) := by
    have : 0 < denSA2 := by decide
    exact_mod_cast this
  have hlt0 : (checkSA2NegMinor : ℝ) / (denSA2 : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast checkSA2NegMinor_lt) hden_pos
  linarith

/-! ## 3. Side A: Fixed-`w` Lasserre-2 refutes `ghostWord28` at every `B ≥ 1` -/

/-- **Side A (`causal_cylinder_fixed_word_lasserre2_refutes_ghostWord28`):**
When the odd-parity column is fixed to `ghostWord28` (`D = 2^28 - 9 > 2^27`, `wordC = 5`),
NO bit width `B ≥ 1` admits a `CausalCylinderLevel2SA 28 B 2` (and hence no Lasserre-2 SDP)
solution (`False`). -/
theorem causal_cylinder_fixed_word_lasserre2_refutes_ghostWord28
    (B : ℕ) (hB : 1 ≤ B) (M : CylVar 28 B → CylVar 28 B → ℝ)
    (hSA : CausalCylinderLevel2SA 28 B 2 M) (_hPSD : IsLasserreLevel2PSD 28 B M)
    (hw : ∀ (t : Fin 28) (hB0 : 0 < B),
      M (t, 0, ⟨0, hB0⟩) (t, 0, ⟨0, hB0⟩) = if ghostWord28 t.1 then 1 else 0) :
    False := by
  have hlp := hSA.2.2.2.2.1
  have hones : onesTotal 28 ghostWord28 = 2 := by decide
  have hc := causal_cylinder_fixed_word_cycle_eq (by decide : 1 ≤ 28) hB hlp ghostWord28 hones hw
  have hwordC : wordC 28 ghostWord28 = 5 := by decide
  have hx0 : M (⟨0, by decide⟩, 0, ⟨0, hB⟩) (⟨0, by decide⟩, 0, ⟨0, hB⟩) = 1 := by
    simpa [ghostWord28] using hw ⟨0, by decide⟩ hB
  have hge1 : 1 ≤ pauliLinVal B (fun i => M (⟨0, by decide⟩, 0, i) (⟨0, by decide⟩, 0, i)) := by
    unfold pauliLinVal
    have hnonneg : ∀ i : Fin B,
        0 ≤ (2 : ℝ) ^ i.1 * M (⟨0, by decide⟩, 0, i) (⟨0, by decide⟩, 0, i) := fun i =>
      mul_nonneg (by positivity) (hlp.1 ⟨0, by decide⟩ i).1
    have hsingle := Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ (⟨0, hB⟩ : Fin B))
    rw [show (⟨0, hB⟩ : Fin B).1 = 0 from rfl, pow_zero, one_mul, hx0] at hsingle
    exact hsingle
  rw [hwordC] at hc
  norm_num at hc
  change (268435447 : ℝ) * pauliLinVal B (fun i => M (⟨0, by decide⟩, 0, i) (⟨0, by decide⟩, 0, i)) = 5 at hc
  linarith

/-! ## 4. Side B (Base `S = 7, B = 3, A = 4`): Strictly PSD Level-2 Lasserre Moment Matrix -/

def b7Get (d a b : ℕ) : Int :=
  let t := B7[d]!
  let r := t[a]!
  r[b]!

def matGet (M : Array (Array Int)) (a b : ℕ) : Int :=
  let r := M[a]!
  r[b]!

def locIdx7 (k b : Fin 3) : ℕ := k.1 * 3 + b.1

def sa7Lookup (d a b : ℕ) : Int :=
  if d ≤ 3 then b7Get d a b else b7Get (7 - d) b a

noncomputable def m7Moment : CylVar 7 3 → CylVar 7 3 → ℝ := fun p q =>
  (sa7Lookup ((q.1.1 + 7 - p.1.1) % 7) (locIdx7 p.2.1 p.2.2) (locIdx7 q.2.1 q.2.2) : ℝ) /
    (denM7 : ℝ)

def m7Lookup (i j : ℕ) : Int :=
  if i = 0 ∧ j = 0 then denM7
  else if i = 0 then u7[(j - 1) % 9]!
  else if j = 0 then u7[(i - 1) % 9]!
  else
    let t1 := (i - 1) / 9
    let a := (i - 1) % 9
    let t2 := (j - 1) / 9
    let b := (j - 1) % 9
    sa7Lookup ((t2 + 7 - t1) % 7) a b

def checkCert7Shapes : Bool :=
  (denM7 == 294000000) && (denG7 == 1176000000) && (kQ7 == 1000000) &&
  (u7.size == 9) && (B7.size == 4) &&
  ((List.range 4).all fun d => (B7[d]!).size == 9 && ((List.range 9).all fun a => ((B7[d]!)[a]!).size == 9)) &&
  (bLLL7.size == 64) && ((List.range 64).all fun i => (bLLL7[i]!).size == 28) &&
  (gInt7.size == 28) && ((List.range 28).all fun i => (gInt7[i]!).size == 28) &&
  (qInt7.size == 28) && ((List.range 28).all fun i => (qInt7[i]!).size == 28) &&
  ((List.range 9).all fun a => u7[a]! == b7Get 0 a a) &&
  ((List.range 9).all fun a => (List.range 9).all fun b => b7Get 0 a b == b7Get 0 b a)

def checkCert7SA : Bool :=
  ((List.range 4).all fun d =>
    (List.range 9).all fun a =>
      (List.range 9).all fun b =>
        let m := b7Get d a b
        let ua := b7Get 0 a a
        let ub := b7Get 0 b b
        decide (0 ≤ m) && decide (m ≤ ua) && decide (m ≤ ub) && decide (ua + ub - denM7 ≤ m)) &&
  ((List.range 3).all fun i => decide (b7Get 0 (6 + i) (6 + i) == b7Get 0 0 i)) &&
  decide (b7Get 0 6 6 == b7Get 0 0 0) &&
  decide (b7Get 0 3 3 == b7Get 0 0 0) &&
  ([1, 2].all fun i =>
    decide (b7Get 0 i i + b7Get 0 (6 + i - 1) (6 + i - 1) + b7Get 0 (3 + i - 1) (3 + i - 1) ==
      b7Get 0 (i - 1) (i - 1) + 2 * b7Get 0 (3 + i) (3 + i))) &&
  decide (b7Get 0 8 8 + b7Get 0 5 5 == b7Get 0 2 2) &&
  decide (7 * b7Get 0 0 0 == 4 * denM7) &&
  ((List.range 7).all fun d0 =>
    let d1 := (d0 + 6) % 7
    (List.range 9).all fun r =>
      decide (sa7Lookup d0 6 r == sa7Lookup d0 0 r) &&
      decide (sa7Lookup d0 3 r == sa7Lookup d0 0 r) &&
      ([1, 2].all fun i =>
        decide (sa7Lookup d0 i r + sa7Lookup d0 (6 + i - 1) r + sa7Lookup d0 (3 + i - 1) r ==
          sa7Lookup d1 (i - 1) r + 2 * sa7Lookup d0 (3 + i) r)) &&
      decide (sa7Lookup d0 8 r + sa7Lookup d0 5 r == sa7Lookup d1 2 r)) &&
  ((List.range 9).all fun r =>
    let sumRow := ((List.range 7).map fun d => sa7Lookup d 0 r).foldl (· + ·) 0
    decide (sumRow == 4 * sa7Lookup 0 r r))

def bgList7 (i : ℕ) : List Int :=
  (List.range 28).map fun b =>
    ((List.range 28).map fun a => matGet bLLL7 i a * matGet gInt7 a b).foldl (· + ·) 0

def dotCol7 (bg : List Int) (j : ℕ) : Int :=
  ((bg.zip ((List.range 28).map fun b => matGet bLLL7 j b)).map fun p => p.1 * p.2).foldl (· + ·) 0

def checkGramChunk7 (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun off =>
    let i := lo + off
    let bg := bgList7 i
    (List.range 64).all fun j =>
      (4 : Int) * m7Lookup i j == dotCol7 bg j

def eEntry7 (i j : ℕ) : Int :=
  (kQ7 * kQ7) * matGet gInt7 i j -
    denG7 * (((List.range 28).map fun k => matGet qInt7 i k * matGet qInt7 j k).foldl (· + ·) 0)

def checkEDiagDom7 : Bool :=
  ((List.range 28).all fun i =>
    (List.range 28).all fun j => decide (eEntry7 i j = eEntry7 j i)) &&
  ((List.range 28).all fun i =>
    let offSum := ((List.range 28).map fun j =>
      if j == i then (0 : Int) else Int.ofNat (Int.natAbs (eEntry7 i j))).foldl (· + ·) 0
    decide (offSum ≤ eEntry7 i i))

set_option maxRecDepth 16384 in
private theorem checkCert7Shapes_valid : checkCert7Shapes = true := by decide
set_option maxRecDepth 16384 in
private theorem checkCert7SA_valid : checkCert7SA = true := by decide
set_option maxRecDepth 32768 in
private theorem checkGramChunk7_0_valid : checkGramChunk7 0 16 = true := by decide
set_option maxRecDepth 32768 in
private theorem checkGramChunk7_1_valid : checkGramChunk7 16 32 = true := by decide
set_option maxRecDepth 32768 in
private theorem checkGramChunk7_2_valid : checkGramChunk7 32 48 = true := by decide
set_option maxRecDepth 32768 in
private theorem checkGramChunk7_3_valid : checkGramChunk7 48 64 = true := by decide
set_option maxRecDepth 16384 in
private theorem checkEDiagDom7_valid : checkEDiagDom7 = true := by decide

private theorem u7_eq_b7 : ((List.range 9).all fun a => u7[a]! == b7Get 0 a a) = true := by decide
private theorem b7_0_symm :
    ((List.range 9).all fun a => (List.range 9).all fun b => b7Get 0 a b == b7Get 0 b a) = true := by decide

private lemma sa7Lookup_symm {d a b : ℕ} (hd : d < 7) (ha : a < 9) (hb : b < 9) :
    sa7Lookup d a b = sa7Lookup ((7 - d) % 7) b a := by
  have h0sym : b7Get 0 a b = b7Get 0 b a := by
    have h1 := b7_0_symm
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h1
    exact h1 a ha b hb
  unfold sa7Lookup
  by_cases hd0 : d = 0
  · subst hd0; simp [h0sym]
  · by_cases hd3 : d ≤ 3
    · have hmod : (7 - d) % 7 = 7 - d := Nat.mod_eq_of_lt (by omega)
      have hgt : ¬ 7 - d ≤ 3 := by omega
      have h77 : 7 - (7 - d) = d := by omega
      simp only [hd3, ↓reduceIte, hmod, hgt, h77]
    · have hmod : (7 - d) % 7 = 7 - d := Nat.mod_eq_of_lt (by omega)
      have hle : 7 - d ≤ 3 := by omega
      simp only [hd3, ↓reduceIte, hmod, hle]

theorem m7Moment_level2_sa : CausalCylinderLevel2SA 7 3 4 m7Moment := by
  have hsa := checkCert7SA_valid
  simp only [checkCert7SA, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_assoc] at hsa
  rcases hsa with
    ⟨hmc_check, hz_diag, hz0_m, hc0_m, hmid_m1, hmid_m2, htop_m, hsum_m,
     hrlt_check, hodd_check⟩
  have hden0 : 0 < denM7 := by decide
  have hdenR : (0 : ℝ) < (denM7 : ℝ) := by exact_mod_cast hden0
  have hdiag : ∀ (p : CylVar 7 3),
      m7Moment p p = (b7Get 0 (locIdx7 p.2.1 p.2.2) (locIdx7 p.2.1 p.2.2) : ℝ) / (denM7 : ℝ) := by
    intro p
    have h0 : (p.1.1 + 7 - p.1.1) % 7 = 0 := by omega
    simp [m7Moment, sa7Lookup]
  have hm_norm : ∀ (d a b : ℕ), d < 7 → a < 9 → b < 9 →
      0 ≤ sa7Lookup d a b ∧ sa7Lookup d a b ≤ b7Get 0 a a ∧
        sa7Lookup d a b ≤ b7Get 0 b b ∧
        b7Get 0 a a + b7Get 0 b b - denM7 ≤ sa7Lookup d a b := by
    intro d a b hd ha hb
    by_cases hd3 : d ≤ 3
    · have hc := hmc_check d (by omega) a ha b hb
      simpa [sa7Lookup, hd3] using hc
    · have hc := hmc_check (7 - d) (by omega) b hb a ha
      have h7d : ¬ d ≤ 3 := hd3
      simp only [sa7Lookup, h7d, ↓reduceIte]
      omega
  have hle_nat : ∀ x < 9, b7Get 0 x x ≤ denM7 := by
    have hdec : ((List.range 9).all fun x => decide (b7Get 0 x x ≤ denM7)) = true := by decide
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hdec
    exact hdec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    have ha : locIdx7 p.2.1 p.2.2 < 9 := by simp [locIdx7]; omega
    have hb : locIdx7 q.2.1 q.2.2 < 9 := by simp [locIdx7]; omega
    have hsym : sa7Lookup ((q.1.1 + 7 - p.1.1) % 7) (locIdx7 p.2.1 p.2.2) (locIdx7 q.2.1 q.2.2) =
        sa7Lookup ((p.1.1 + 7 - q.1.1) % 7) (locIdx7 q.2.1 q.2.2) (locIdx7 p.2.1 p.2.2) := by
      have hm := sa7Lookup_symm (d := (q.1.1 + 7 - p.1.1) % 7) (Nat.mod_lt _ (by decide)) ha hb
      have hmod : (7 - (q.1.1 + 7 - p.1.1) % 7) % 7 = (p.1.1 + 7 - q.1.1) % 7 := by omega
      rwa [hmod] at hm
    simp [m7Moment, hsym]
  · intro p
    have ha : locIdx7 p.2.1 p.2.2 < 9 := by simp [locIdx7]; omega
    have h0 := hmc_check 0 (by decide) (locIdx7 p.2.1 p.2.2) ha (locIdx7 p.2.1 p.2.2) ha
    have hz : (0 : ℝ) ≤ (b7Get 0 (locIdx7 p.2.1 p.2.2) (locIdx7 p.2.1 p.2.2) : ℝ) := by exact_mod_cast h0.1
    have hle1 : (b7Get 0 (locIdx7 p.2.1 p.2.2) (locIdx7 p.2.1 p.2.2) : ℝ) ≤ (denM7 : ℝ) := by
      exact_mod_cast hle_nat _ ha
    rw [hdiag p]
    exact ⟨div_nonneg hz hdenR.le, (div_le_one hdenR).mpr hle1⟩
  · intro p q
    have ha : locIdx7 p.2.1 p.2.2 < 9 := by simp [locIdx7]; omega
    have hb : locIdx7 q.2.1 q.2.2 < 9 := by simp [locIdx7]; omega
    set d0 := (q.1.1 + 7 - p.1.1) % 7
    set a0 := locIdx7 p.2.1 p.2.2
    set b0 := locIdx7 q.2.1 q.2.2
    have hn := hm_norm d0 a0 b0 (Nat.mod_lt _ (by decide)) ha hb
    rw [hdiag p, hdiag q]
    dsimp only [m7Moment]
    have h1 : (0 : ℝ) ≤ (sa7Lookup d0 a0 b0 : ℝ) := by exact_mod_cast hn.1
    have h2 : (sa7Lookup d0 a0 b0 : ℝ) ≤ (b7Get 0 a0 a0 : ℝ) := by exact_mod_cast hn.2.1
    have h3 : (sa7Lookup d0 a0 b0 : ℝ) ≤ (b7Get 0 b0 b0 : ℝ) := by exact_mod_cast hn.2.2.1
    have h4 : (b7Get 0 a0 a0 : ℝ) + (b7Get 0 b0 b0 : ℝ) - (denM7 : ℝ) ≤
        (sa7Lookup d0 a0 b0 : ℝ) := by
      have h4' : b7Get 0 a0 a0 + b7Get 0 b0 b0 - denM7 ≤ sa7Lookup d0 a0 b0 := hn.2.2.2
      exact_mod_cast h4'
    refine ⟨div_nonneg h1 hdenR.le, div_le_div_of_nonneg_right h2 hdenR.le,
      div_le_div_of_nonneg_right h3 hdenR.le, ?_⟩
    have hsubR : (b7Get 0 a0 a0 : ℝ) / (denM7 : ℝ) +
        (b7Get 0 b0 b0 : ℝ) / (denM7 : ℝ) - 1 =
        ((b7Get 0 a0 a0 : ℝ) + (b7Get 0 b0 b0 : ℝ) - (denM7 : ℝ)) / (denM7 : ℝ) := by
      field_simp [hdenR.ne']
    rw [hsubR]
    exact div_le_div_of_nonneg_right h4 hdenR.le
  · intro t i hB
    have hi : i.1 < 3 := i.isLt
    have heq := hz_diag i.1 hi
    have h0 : (t.1 + 7 - t.1) % 7 = 0 := by omega
    have hlz : locIdx7 2 i = 6 + i.1 := by simp [locIdx7]
    have hl0 : locIdx7 0 ⟨0, hB⟩ = 0 := by simp [locIdx7]
    have hli : locIdx7 0 i = i.1 := by simp [locIdx7]
    simp only [m7Moment, h0, hlz, hl0, hli, sa7Lookup, show (0 : ℕ) ≤ 3 by decide, ↓reduceIte]
    rw [heq]
  · -- CausalCylinderFreeLP 7 3 4
    have hm_bnds : ∀ k : Fin 3, ∀ (t : Fin 7) (i : Fin 3),
        0 ≤ m7Moment (t, k, i) (t, k, i) ∧ m7Moment (t, k, i) (t, k, i) ≤ 1 := by
      intro k t i
      have ha : locIdx7 k i < 9 := by simp [locIdx7]; omega
      have h0 := hmc_check 0 (by decide) (locIdx7 k i) ha (locIdx7 k i) ha
      rw [hdiag (t, k, i)]
      exact ⟨div_nonneg (by exact_mod_cast h0.1) hdenR.le,
        (div_le_one hdenR).mpr (by exact_mod_cast hle_nat _ ha)⟩
    refine ⟨hm_bnds 0, hm_bnds 1, hm_bnds 2, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]
        have hi_eq : i = ⟨0, by decide⟩ := Fin.ext hi0
        rw [hi_eq, hdiag (t, 2, ⟨0, by decide⟩), hdiag (t, 0, ⟨0, by decide⟩)]
        simp [locIdx7, hz0_m]
      · simp only [hi0, ↓reduceIte]
        have hi : i.1 < 3 := i.isLt
        have hm := hmc_check 0 (by decide) 0 (by decide) i.1 (by omega)
        have h00 : m7Moment (t, 0, ⟨0, Fin.pos i⟩) (t, 0, ⟨0, Fin.pos i⟩) =
            (b7Get 0 0 0 : ℝ) / (denM7 : ℝ) := by
          rw [hdiag]; simp [locIdx7]
        have h0i : m7Moment (t, 0, i) (t, 0, i) = (b7Get 0 i.1 i.1 : ℝ) / (denM7 : ℝ) := by
          rw [hdiag]; simp [locIdx7]
        have hzi : m7Moment (t, 2, i) (t, 2, i) = (b7Get 0 0 i.1 : ℝ) / (denM7 : ℝ) := by
          have hz := hz_diag i.1 hi
          rw [hdiag]; simp [locIdx7, hz]
        rw [h00, h0i, hzi]
        have h1 : (b7Get 0 0 i.1 : ℝ) ≤ (b7Get 0 0 0 : ℝ) := by exact_mod_cast hm.2.1
        have h2 : (b7Get 0 0 i.1 : ℝ) ≤ (b7Get 0 i.1 i.1 : ℝ) := by exact_mod_cast hm.2.2.1
        have h3 : (b7Get 0 0 0 : ℝ) + (b7Get 0 i.1 i.1 : ℝ) - (denM7 : ℝ) ≤
            (b7Get 0 0 i.1 : ℝ) := by exact_mod_cast hm.2.2.2
        refine ⟨div_le_div_of_nonneg_right h1 hdenR.le, div_le_div_of_nonneg_right h2 hdenR.le, ?_⟩
        rw [show (b7Get 0 0 0 : ℝ) / (denM7 : ℝ) + (b7Get 0 i.1 i.1 : ℝ) / (denM7 : ℝ) - 1 =
            ((b7Get 0 0 0 : ℝ) + (b7Get 0 i.1 i.1 : ℝ) - (denM7 : ℝ)) / (denM7 : ℝ) by
          field_simp [hdenR.ne']]
        exact div_le_div_of_nonneg_right h3 hdenR.le
    · intro t hB
      dsimp only
      rw [hdiag (t, 1, ⟨0, hB⟩), hdiag (t, 0, ⟨0, hB⟩)]
      simp [locIdx7, hc0_m]
    · intro t i hi1
      have hi_cases : i.1 = 1 ∨ i.1 = 2 := by have := i.isLt; omega
      rcases hi_cases with hi_eq | hi_eq
      · have hi' : i = ⟨1, by decide⟩ := Fin.ext hi_eq
        subst hi'
        simp only [hdiag, locIdx7]
        have hcast : ((b7Get 0 1 1 + b7Get 0 6 6 + b7Get 0 3 3 : Int) : ℝ) =
            ((b7Get 0 0 0 + 2 * b7Get 0 4 4 : Int) : ℝ) := congrArg Int.cast hmid_m1
        push_cast at hcast
        have hd := congrArg (· / (denM7 : ℝ)) hcast
        simp only [add_div, mul_div_assoc] at hd
        exact hd
      · have hi' : i = ⟨2, by decide⟩ := Fin.ext hi_eq
        subst hi'
        simp only [hdiag, locIdx7]
        have hcast : ((b7Get 0 2 2 + b7Get 0 7 7 + b7Get 0 4 4 : Int) : ℝ) =
            ((b7Get 0 1 1 + 2 * b7Get 0 5 5 : Int) : ℝ) := congrArg Int.cast hmid_m2
        push_cast at hcast
        have hd := congrArg (· / (denM7 : ℝ)) hcast
        simp only [add_div, mul_div_assoc] at hd
        exact hd
    · intro t hB
      simp only [hdiag, locIdx7]
      have hcast : ((b7Get 0 8 8 + b7Get 0 5 5 : Int) : ℝ) = (b7Get 0 2 2 : ℝ) :=
        congrArg Int.cast htop_m
      push_cast at hcast
      have hd := congrArg (· / (denM7 : ℝ)) hcast
      simp only [add_div] at hd
      exact hd
    · intro hB
      have hterm : ∀ t : Fin 7, m7Moment (t, 0, ⟨0, hB⟩) (t, 0, ⟨0, hB⟩) = (4 : ℝ) / 7 := by
        intro t
        have hloc : locIdx7 (0 : Fin 3) ⟨0, hB⟩ = 0 := by simp [locIdx7]
        rw [hdiag, hloc]
        have hcast : (7 : ℝ) * (b7Get 0 0 0 : ℝ) = 4 * (denM7 : ℝ) := by
          exact_mod_cast hsum_m
        rw [div_eq_div_iff hdenR.ne' (by norm_num : (7 : ℝ) ≠ 0)]
        linarith [hcast]
      have hsum7 : ∑ t : Fin 7, m7Moment (t, 0, ⟨0, hB⟩) (t, 0, ⟨0, hB⟩) = (4 : ℝ) := by
        simp_rw [hterm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      exact hsum7
  · intro hS hB t r
    set d0 : ℕ := (r.1.1 + 7 - t.1) % 7
    have hd0 : d0 < 7 := Nat.mod_lt _ (by decide)
    have hd1 : (r.1.1 + 7 - (t.1 + 1) % 7) % 7 = (d0 + 6) % 7 := by omega
    set rv : ℕ := locIdx7 r.2.1 r.2.2
    have hrv : rv < 9 := by simp [rv, locIdx7]; omega
    have hslice := hrlt_check d0 hd0 rv hrv
    rcases hslice with ⟨hz0_r, hc0_r, hmid_r1, hmid_r2, htop_r⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [m7Moment, locIdx7]
      change (sa7Lookup d0 6 rv : ℝ) / (denM7 : ℝ) = (sa7Lookup d0 0 rv : ℝ) / (denM7 : ℝ)
      rw [hz0_r]
    · simp only [m7Moment, locIdx7]
      change (sa7Lookup d0 3 rv : ℝ) / (denM7 : ℝ) = (sa7Lookup d0 0 rv : ℝ) / (denM7 : ℝ)
      rw [hc0_r]
    · intro i hi1
      have hi_cases : i.1 = 1 ∨ i.1 = 2 := by have := i.isLt; omega
      rcases hi_cases with hi_eq | hi_eq
      · have hi' : i = ⟨1, by decide⟩ := Fin.ext hi_eq
        subst hi'
        simp only [m7Moment, locIdx7]
        change (sa7Lookup d0 1 rv : ℝ) / (denM7 : ℝ) + (sa7Lookup d0 6 rv : ℝ) / (denM7 : ℝ) +
            (sa7Lookup d0 3 rv : ℝ) / (denM7 : ℝ) =
            (sa7Lookup ((r.1.1 + 7 - (t.1 + 1) % 7) % 7) 0 rv : ℝ) / (denM7 : ℝ) +
            2 * ((sa7Lookup d0 4 rv : ℝ) / (denM7 : ℝ))
        rw [hd1]
        have hcast : ((sa7Lookup d0 1 rv + sa7Lookup d0 6 rv + sa7Lookup d0 3 rv : Int) : ℝ) =
            ((sa7Lookup ((d0 + 6) % 7) 0 rv + 2 * sa7Lookup d0 4 rv : Int) : ℝ) :=
          congrArg Int.cast hmid_r1
        push_cast at hcast
        have hd := congrArg (· / (denM7 : ℝ)) hcast
        simp only [add_div, mul_div_assoc] at hd
        exact hd
      · have hi' : i = ⟨2, by decide⟩ := Fin.ext hi_eq
        subst hi'
        simp only [m7Moment, locIdx7]
        change (sa7Lookup d0 2 rv : ℝ) / (denM7 : ℝ) + (sa7Lookup d0 7 rv : ℝ) / (denM7 : ℝ) +
            (sa7Lookup d0 4 rv : ℝ) / (denM7 : ℝ) =
            (sa7Lookup ((r.1.1 + 7 - (t.1 + 1) % 7) % 7) 1 rv : ℝ) / (denM7 : ℝ) +
            2 * ((sa7Lookup d0 5 rv : ℝ) / (denM7 : ℝ))
        rw [hd1]
        have hcast : ((sa7Lookup d0 2 rv + sa7Lookup d0 7 rv + sa7Lookup d0 4 rv : Int) : ℝ) =
            ((sa7Lookup ((d0 + 6) % 7) 1 rv + 2 * sa7Lookup d0 5 rv : Int) : ℝ) :=
          congrArg Int.cast hmid_r2
        push_cast at hcast
        have hd := congrArg (· / (denM7 : ℝ)) hcast
        simp only [add_div, mul_div_assoc] at hd
        exact hd
    · simp only [m7Moment, locIdx7]
      change (sa7Lookup d0 8 rv : ℝ) / (denM7 : ℝ) + (sa7Lookup d0 5 rv : ℝ) / (denM7 : ℝ) =
          (sa7Lookup ((r.1.1 + 7 - (t.1 + 1) % 7) % 7) 2 rv : ℝ) / (denM7 : ℝ)
      rw [hd1]
      have hcast : ((sa7Lookup d0 8 rv + sa7Lookup d0 5 rv : Int) : ℝ) =
          ((sa7Lookup ((d0 + 6) % 7) 2 rv : Int) : ℝ) := congrArg Int.cast htop_r
      push_cast at hcast
      have hd := congrArg (· / (denM7 : ℝ)) hcast
      simp only [add_div] at hd
      exact hd
  · intro hB r
    set rv : ℕ := locIdx7 r.2.1 r.2.2
    have hrv : rv < 9 := by simp [rv, locIdx7]; omega
    have hsum_eq : (∑ t : Fin 7, sa7Lookup ((r.1.1 + 7 - t.1) % 7) 0 rv) =
        ∑ d ∈ Finset.range 7, sa7Lookup d 0 rv := by
      refine Finset.sum_bij (fun t _ => (r.1.1 + 7 - t.1) % 7) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
      · intro t1 _ t2 _ h; exact Fin.ext (by have := t1.isLt; have := t2.isLt; omega)
      · intro d hd
        simp only [Finset.mem_range] at hd
        refine ⟨⟨(r.1.1 + 7 - d) % 7, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _, ?_⟩
        dsimp; have := r.1.isLt; omega
      · intro _ _; rfl
    have hchk := hodd_check rv hrv
    rw [foldl_add_eq_sum, zero_add, list_map_range_sum_eq] at hchk
    have hdiag_r : sa7Lookup 0 rv rv = sa7Lookup ((r.1.1 + 7 - r.1.1) % 7) rv rv := by
      rw [show (r.1.1 + 7 - r.1.1) % 7 = 0 by omega]
    simp only [m7Moment, locIdx7] at *
    rw [← Finset.sum_div]
    have htopZ : (∑ t : Fin 7, sa7Lookup ((r.1.1 + 7 - t.1) % 7) 0 rv) =
        4 * sa7Lookup ((r.1.1 + 7 - r.1.1) % 7) rv rv := by
      rw [hsum_eq, ← hdiag_r]; exact hchk
    have htopR : (∑ t : Fin 7, (sa7Lookup ((r.1.1 + 7 - t.1) % 7) 0 rv : ℝ)) =
        4 * (sa7Lookup ((r.1.1 + 7 - r.1.1) % 7) rv rv : ℝ) := by
      exact_mod_cast htopZ
    change (∑ t : Fin 7, (sa7Lookup ((r.1.1 + 7 - t.1) % 7) 0 rv : ℝ)) / (denM7 : ℝ) =
        4 * ((sa7Lookup ((r.1.1 + 7 - r.1.1) % 7) rv rv : ℝ) / (denM7 : ℝ))
    rw [htopR]
    ring

private lemma pair_abs_square_nonneg (e x y : ℝ) :
    0 ≤ |e| * x ^ 2 + |e| * y ^ 2 + 2 * e * x * y := by
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    nlinarith [sq_nonneg (x + y)]
  · rw [abs_of_nonpos he]
    nlinarith [sq_nonneg (x - y)]

theorem diag_dom_quadratic_nonneg {N : ℕ} (E : Fin N → Fin N → ℝ)
    (hSym : ∀ a b, E a b = E b a)
    (hDD : ∀ a, (∑ b : Fin N, if b = a then 0 else |E a b|) ≤ E a a)
    (w : Fin N → ℝ) :
    0 ≤ ∑ a : Fin N, ∑ b : Fin N, w a * E a b * w b := by
  have h1 : 0 ≤ ∑ a : Fin N, (E a a - ∑ b : Fin N, if b = a then 0 else |E a b|) * (w a ^ 2) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (sub_nonneg.mpr (hDD a)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ a : Fin N, ∑ b : Fin N,
      if b = a then 0 else (|E a b| * w a ^ 2 + |E a b| * w b ^ 2 + 2 * E a b * w a * w b) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs
    · exact le_rfl
    · exact pair_abs_square_nonneg (E a b) (w a) (w b)
  have hswap : (∑ a : Fin N, ∑ b : Fin N, if b = a then (0 : ℝ) else |E a b| * w b ^ 2) =
      ∑ a : Fin N, (∑ b : Fin N, if b = a then (0 : ℝ) else |E a b|) * w a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba, hSym a b]
  have hid :
      2 * (∑ a : Fin N, (E a a - ∑ b : Fin N, if b = a then 0 else |E a b|) * w a ^ 2) +
        (∑ a : Fin N, ∑ b : Fin N,
          if b = a then 0 else (|E a b| * w a ^ 2 + |E a b| * w b ^ 2 + 2 * E a b * w a * w b)) =
        2 * (∑ a : Fin N, ∑ b : Fin N, w a * E a b * w b) := by
    have hsplit2 :
        (∑ a : Fin N, ∑ b : Fin N,
          if b = a then (0 : ℝ) else (|E a b| * w a ^ 2 + |E a b| * w b ^ 2 + 2 * E a b * w a * w b)) =
        (∑ a : Fin N, (∑ b : Fin N, if b = a then (0 : ℝ) else |E a b|) * w a ^ 2) +
          (∑ a : Fin N, ∑ b : Fin N, if b = a then (0 : ℝ) else |E a b| * w b ^ 2) +
          (∑ a : Fin N, ∑ b : Fin N, if b = a then (0 : ℝ) else 2 * E a b * w a * w b) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hwa : (∑ b : Fin N, if b = a then (0 : ℝ) else |E a b|) * w a ^ 2 =
          ∑ b : Fin N, if b = a then (0 : ℝ) else |E a b| * w a ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hwa, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have hdiag_split :
        (∑ a : Fin N, ∑ b : Fin N, w a * E a b * w b) =
          (∑ a : Fin N, E a a * w a ^ 2) +
          (∑ a : Fin N, ∑ b : Fin N, if b = a then (0 : ℝ) else w a * E a b * w b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : (∑ b : Fin N, w a * E a b * w b) =
          w a * E a a * w a + ∑ b ∈ Finset.univ.erase a, w a * E a b * w b :=
        (Finset.add_sum_erase Finset.univ (fun b => w a * E a b * w b) (Finset.mem_univ a)).symm
      have hself : E a a * w a ^ 2 = w a * E a a * w a := by ring
      have hsplit_zero : (∑ b : Fin N, if b = a then (0 : ℝ) else w a * E a b * w b) =
          ∑ b ∈ Finset.univ.erase a, w a * E a b * w b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        simp [hne]
      rw [hterm, hself, hsplit_zero]
    have h2off :
        (∑ a : Fin N, ∑ b : Fin N, if b = a then (0 : ℝ) else 2 * E a b * w a * w b) =
          2 * ∑ a : Fin N, ∑ b : Fin N, if b = a then (0 : ℝ) else w a * E a b * w b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have hlin1 :
        2 * (∑ a : Fin N, (E a a - ∑ b : Fin N, if b = a then 0 else |E a b|) * w a ^ 2) =
          2 * (∑ a : Fin N, E a a * w a ^ 2) -
          2 * (∑ a : Fin N, (∑ b : Fin N, if b = a then (0 : ℝ) else |E a b|) * w a ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit2, hswap, h2off, hlin1, hdiag_split]
    ring
  linarith

private def augVarToNat7_3 : AugCylVar 7 3 → ℕ
  | none => 0
  | some (t, k, i) => 1 + t.1 * 9 + k.1 * 3 + i.1

private def natToAugVar7_3 (n : ℕ) : AugCylVar 7 3 :=
  if h0 : n = 0 then none
  else
    let t := (n - 1) / 9
    let a := (n - 1) % 9
    let k := a / 3
    let i := a % 3
    if ht : t < 7 then
      some (⟨t, ht⟩, ⟨k, by omega⟩, ⟨i, by omega⟩)
    else none

private lemma augVar7_3_roundtrip (p : AugCylVar 7 3) :
    natToAugVar7_3 (augVarToNat7_3 p) = p ∧ augVarToNat7_3 p < 64 := by
  rcases p with _ | ⟨t, k, i⟩
  · simp [augVarToNat7_3, natToAugVar7_3]
  · have ht := t.isLt; have hk := k.isLt; have hi := i.isLt
    have hlt : 1 + t.1 * 9 + k.1 * 3 + i.1 < 64 := by omega
    refine ⟨?_, hlt⟩
    unfold augVarToNat7_3 natToAugVar7_3
    have hne : 1 + t.1 * 9 + k.1 * 3 + i.1 ≠ 0 := by omega
    have ht_eq : (1 + t.1 * 9 + k.1 * 3 + i.1 - 1) / 9 = t.1 := by omega
    have ha_eq : (1 + t.1 * 9 + k.1 * 3 + i.1 - 1) % 9 = k.1 * 3 + i.1 := by omega
    have hk_eq : (k.1 * 3 + i.1) / 3 = k.1 := by omega
    have hi_eq : (k.1 * 3 + i.1) % 3 = i.1 := by omega
    simp only [hne, ↓reduceDIte, ht_eq, ha_eq, hk_eq, hi_eq, ht]

private lemma natToAugVar7_3_lt (n : ℕ) (hn : n < 64) :
    augVarToNat7_3 (natToAugVar7_3 n) = n := by
  unfold natToAugVar7_3
  by_cases h0 : n = 0
  · subst h0; rfl
  · have ht : (n - 1) / 9 < 7 := by omega
    simp only [h0, ↓reduceDIte, ht, augVarToNat7_3]
    omega

private lemma sum_aug7_3_eq_fin64 (f : AugCylVar 7 3 → ℝ) :
    (∑ p : AugCylVar 7 3, f p) = ∑ i : Fin 64, f (natToAugVar7_3 i.1) := by
  refine Finset.sum_bij (fun p _ => ⟨augVarToNat7_3 p, (augVar7_3_roundtrip p).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p _ q _ h
    have hp := (augVar7_3_roundtrip p).1
    have hq := (augVar7_3_roundtrip q).1
    have hv : augVarToNat7_3 p = augVarToNat7_3 q := congrArg Fin.val h
    rw [← hp, hv, hq]
  · intro i _
    refine ⟨natToAugVar7_3 i.1, Finset.mem_univ _, Fin.ext (natToAugVar7_3_lt i.1 i.isLt)⟩
  · intro p _; rw [(augVar7_3_roundtrip p).1]

private lemma augMoment_m7_nat_eq (i j : Fin 64) :
    augMoment m7Moment (natToAugVar7_3 i.1) (natToAugVar7_3 j.1) =
      (m7Lookup i.1 j.1 : ℝ) / (denM7 : ℝ) := by
  have hden0 : (denM7 : ℝ) ≠ 0 := by
    have : 0 < denM7 := by decide
    exact_mod_cast this.ne'
  have hu : ∀ a < 9, u7[a]! = b7Get 0 a a := by
    have hsh := u7_eq_b7
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hsh
    exact hsh
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · simp [natToAugVar7_3, hi0, hj0, augMoment, m7Lookup, div_self hden0]
  · have hjt : (j.1 - 1) / 9 < 7 := by have := j.isLt; omega
    have hja : ((j.1 - 1) % 9) / 3 < 3 := by omega
    have hjb : ((j.1 - 1) % 9) % 3 < 3 := by omega
    have hloc : locIdx7 ⟨((j.1 - 1) % 9) / 3, hja⟩ ⟨((j.1 - 1) % 9) % 3, hjb⟩ = (j.1 - 1) % 9 := by
      simp only [locIdx7]; omega
    have hmod0 : (((j.1 - 1) / 9) + 7 - ((j.1 - 1) / 9)) % 7 = 0 := by omega
    have hu_eq := hu ((j.1 - 1) % 9) (Nat.mod_lt _ (by decide))
    simp only [natToAugVar7_3, hi0, hj0, hjt, ↓reduceDIte, augMoment, m7Moment, m7Lookup, hloc,
      hmod0, and_false, ↓reduceIte, hu_eq, sa7Lookup, show (0 : ℕ) ≤ 3 by decide]
  · have hit : (i.1 - 1) / 9 < 7 := by have := i.isLt; omega
    have hia : ((i.1 - 1) % 9) / 3 < 3 := by omega
    have hib : ((i.1 - 1) % 9) % 3 < 3 := by omega
    have hloc : locIdx7 ⟨((i.1 - 1) % 9) / 3, hia⟩ ⟨((i.1 - 1) % 9) % 3, hib⟩ = (i.1 - 1) % 9 := by
      simp only [locIdx7]; omega
    have hmod0 : (((i.1 - 1) / 9) + 7 - ((i.1 - 1) / 9)) % 7 = 0 := by omega
    have hu_eq := hu ((i.1 - 1) % 9) (Nat.mod_lt _ (by decide))
    simp only [natToAugVar7_3, hi0, hj0, hit, ↓reduceDIte, augMoment, m7Moment, m7Lookup, hloc,
      hmod0, and_true, ↓reduceIte, hu_eq, sa7Lookup, show (0 : ℕ) ≤ 3 by decide]
  · have hit : (i.1 - 1) / 9 < 7 := by have := i.isLt; omega
    have hjt : (j.1 - 1) / 9 < 7 := by have := j.isLt; omega
    have hia : ((i.1 - 1) % 9) / 3 < 3 := by omega
    have hib : ((i.1 - 1) % 9) % 3 < 3 := by omega
    have hja : ((j.1 - 1) % 9) / 3 < 3 := by omega
    have hjb : ((j.1 - 1) % 9) % 3 < 3 := by omega
    have hloci : locIdx7 ⟨((i.1 - 1) % 9) / 3, hia⟩ ⟨((i.1 - 1) % 9) % 3, hib⟩ = (i.1 - 1) % 9 := by
      simp only [locIdx7]; omega
    have hlocj : locIdx7 ⟨((j.1 - 1) % 9) / 3, hja⟩ ⟨((j.1 - 1) % 9) % 3, hjb⟩ = (j.1 - 1) % 9 := by
      simp only [locIdx7]; omega
    simp only [natToAugVar7_3, hi0, hj0, hit, hjt, ↓reduceDIte, augMoment, m7Moment, m7Lookup,
      hloci, hlocj, and_self, ↓reduceIte]

private lemma list_zip_map_dot_eq (l1 l2 : List Int) (hlen1 : l1.length = 28) (hlen2 : l2.length = 28)
    (f g : ℕ → Int) (hf : ∀ b < 28, l1[b]! = f b) (hg : ∀ b < 28, l2[b]! = g b) :
    ((l1.zip l2).map fun p => p.1 * p.2).foldl (· + ·) 0 =
      ∑ b ∈ Finset.range 28, f b * g b := by
  have hzip : (l1.zip l2).map (fun p => p.1 * p.2) = (List.range 28).map (fun b => f b * g b) := by
    refine List.ext_getElem ?_ ?_
    · simp [hlen1, hlen2]
    · intro k hk1 hk2
      have hk28 : k < 28 := by simp at hk2; exact hk2
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
      have h1 : l1[k] = f k := by
        simpa [getElem!_pos l1 k (by omega)] using hf k hk28
      have h2 : l2[k] = g k := by
        simpa [getElem!_pos l2 k (by omega)] using hg k hk28
      rw [h1, h2]
  rw [hzip, foldl_add_eq_sum, zero_add, list_map_range_sum_eq]

private lemma list_getElem!_lt (l : List Int) (k : ℕ) (hk : k < l.length) : l[k]! = l[k] :=
  getElem!_pos l k hk

private lemma gram_eq7 (i j : Fin 64) :
    4 * m7Lookup i.1 j.1 =
      ∑ a : Fin 28, ∑ b : Fin 28, matGet bLLL7 i.1 a * matGet gInt7 a b * matGet bLLL7 j.1 b := by
  have hcheck : ∀ lo hi, lo ≤ hi → checkGramChunk7 lo hi = true →
      ∀ ii, lo ≤ ii → ii < hi → ∀ jj < 64,
        (4 : Int) * m7Lookup ii jj = dotCol7 (bgList7 ii) jj := by
    intro lo hi _ hchk ii hlo hhi jj hjj
    unfold checkGramChunk7 at hchk
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
    have := hchk (ii - lo) (by omega) jj hjj
    rwa [show lo + (ii - lo) = ii by omega] at this
  have hrow : (4 : Int) * m7Lookup i.1 j.1 = dotCol7 (bgList7 i.1) j.1 := by
    rcases (by omega : i.1 < 16 ∨ (16 ≤ i.1 ∧ i.1 < 32) ∨ (32 ≤ i.1 ∧ i.1 < 48) ∨ 48 ≤ i.1) with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · exact hcheck 0 16 (by omega) checkGramChunk7_0_valid i.1 (by omega) h j.1 j.isLt
    · exact hcheck 16 32 (by omega) checkGramChunk7_1_valid i.1 h1 h2 j.1 j.isLt
    · exact hcheck 32 48 (by omega) checkGramChunk7_2_valid i.1 h1 h2 j.1 j.isLt
    · exact hcheck 48 64 (by omega) checkGramChunk7_3_valid i.1 h i.isLt j.1 j.isLt
  have hdot : dotCol7 (bgList7 i.1) j.1 =
      ∑ b ∈ Finset.range 28,
        (∑ a : Fin 28, matGet bLLL7 i.1 a * matGet gInt7 a b) * matGet bLLL7 j.1 b := by
    unfold dotCol7
    refine list_zip_map_dot_eq (bgList7 i.1) ((List.range 28).map fun b => matGet bLLL7 j.1 b)
      (by simp [bgList7]) (by simp) _ _ ?_ ?_
    · intro b hb
      dsimp [bgList7]
      have hlen : b < ((List.range 28).map fun b =>
          ((List.range 28).map fun a => matGet bLLL7 i.1 a * matGet gInt7 a b).foldl (· + ·) 0).length := by
        simp [hb]
      rw [list_getElem!_lt _ b hlen, List.getElem_map, List.getElem_range, foldl_add_eq_sum, zero_add,
        list_map_range_sum_eq]
      symm
      exact Fin.sum_univ_eq_sum_range (fun a : ℕ => matGet bLLL7 i.1 a * matGet gInt7 a b) 28
    · intro b hb
      have hlen : b < ((List.range 28).map fun b => matGet bLLL7 j.1 b).length := by simp [hb]
      rw [list_getElem!_lt _ b hlen, List.getElem_map, List.getElem_range]
  rw [hrow, hdot]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  exact Fin.sum_univ_eq_sum_range (fun b : ℕ => matGet bLLL7 i.1 a.1 * matGet gInt7 a.1 b * matGet bLLL7 j.1 b) 28

private lemma int_natAbs_cast_eq_abs (z : Int) :
    ((Int.ofNat (Int.natAbs z) : Int) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.cast_natCast]
    exact (abs_of_nonneg (Nat.cast_nonneg n)).symm
  | negSucc n =>
    simp only [Int.natAbs, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc]
    rw [abs_of_neg (neg_lt_zero.mpr (by positivity))]
    ring

private lemma quadratic_nonneg_of_factored_dd
    (M : Fin 64 → Fin 64 → ℝ) (B : Fin 64 → Fin 28 → ℝ)
    (G Q E : Fin 28 → Fin 28 → ℝ) (kQ denG : ℝ) (hk : 0 < kQ ^ 2) (hd : 0 ≤ denG)
    (hSym : ∀ a b, E a b = E b a)
    (hDD : ∀ a, (∑ b : Fin 28, if b = a then 0 else |E a b|) ≤ E a a)
    (hE : ∀ a b, E a b = kQ ^ 2 * G a b - denG * ∑ k : Fin 28, Q a k * Q b k)
    (hGram : ∀ i j, 4 * M i j = ∑ a : Fin 28, ∑ b : Fin 28, B i a * G a b * B j b)
    (u : Fin 64 → ℝ) :
    0 ≤ ∑ i : Fin 64, ∑ j : Fin 64, u i * M i j * u j := by
  set w : Fin 28 → ℝ := fun a => ∑ i : Fin 64, B i a * u i
  have hEDD : 0 ≤ ∑ a : Fin 28, ∑ b : Fin 28, w a * E a b * w b :=
    diag_dom_quadratic_nonneg E hSym hDD w
  have hQQ : 0 ≤ denG * ∑ k : Fin 28, (∑ a : Fin 28, Q a k * w a) ^ 2 :=
    mul_nonneg hd (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hE_id :
      (∑ a : Fin 28, ∑ b : Fin 28, w a * E a b * w b) +
        denG * ∑ k : Fin 28, (∑ a : Fin 28, Q a k * w a) ^ 2 =
      kQ ^ 2 * ∑ a : Fin 28, ∑ b : Fin 28, w a * G a b * w b := by
    have hq_expand :
        denG * ∑ k : Fin 28, (∑ a : Fin 28, Q a k * w a) ^ 2 =
          ∑ a : Fin 28, ∑ b : Fin 28, w a * (denG * ∑ k : Fin 28, Q a k * Q b k) * w b := by
      have hsq : ∀ k : Fin 28, (∑ a : Fin 28, Q a k * w a) ^ 2 =
          ∑ a : Fin 28, ∑ b : Fin 28, w a * (Q a k * Q b k) * w b := by
        intro k
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hq_expand, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hE a b]
    ring
  have hG_quad :
      ∑ a : Fin 28, ∑ b : Fin 28, w a * G a b * w b =
        4 * ∑ i : Fin 64, ∑ j : Fin 64, u i * M i j * u j := by
    have hexpand2 :
        ∑ a : Fin 28, ∑ b : Fin 28, w a * G a b * w b =
          ∑ i : Fin 64, ∑ j : Fin 64, u i *
            (∑ a : Fin 28, ∑ b : Fin 28, B i a * G a b * B j b) * u j := by
      have h1 : ∀ a b : Fin 28, w a * G a b * w b =
          ∑ i : Fin 64, ∑ j : Fin 64, u i * (B i a * G a b * B j b) * u j := by
        intro a b; dsimp [w]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hswap2 : ∀ b : Fin 28,
          (∑ a : Fin 28, ∑ i : Fin 64, ∑ j : Fin 64, u i * (B i a * G a b * B j b) * u j) =
          ∑ i : Fin 64, ∑ j : Fin 64, ∑ a : Fin 28, u i * (B i a * G a b * B j b) * u j := by
        intro b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp_rw [hswap2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hexpand2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hGram i j]
    ring
  nlinarith

theorem m7Moment_lasserre_psd : IsLasserreLevel2PSD 7 3 m7Moment := by
  intro v
  set u : Fin 64 → ℝ := fun i => v (natToAugVar7_3 i.1)
  set E : Fin 28 → Fin 28 → ℝ := fun a b => (eEntry7 a.1 b.1 : ℝ)
  have hechk := checkEDiagDom7_valid
  simp only [checkEDiagDom7, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hechk
  have hSym : ∀ a b : Fin 28, E a b = E b a := fun a b =>
    congrArg Int.cast (hechk.1 a.1 a.isLt b.1 b.isLt)
  have hDD : ∀ a : Fin 28, (∑ b : Fin 28, if b = a then 0 else |E a b|) ≤ E a a := by
    intro a
    have hle := hechk.2 a.1 a.isLt
    rw [foldl_add_eq_sum, zero_add, list_map_range_sum_eq] at hle
    have hleR : ((∑ j ∈ Finset.range 28,
        if j == a.1 then (0 : Int) else Int.ofNat (Int.natAbs (eEntry7 a.1 j)) : Int) : ℝ) ≤
        (eEntry7 a.1 a.1 : ℝ) := by
      exact_mod_cast hle
    have hsumR : (∑ b : Fin 28, if b = a then (0 : ℝ) else |E a b|) =
        ((∑ j ∈ Finset.range 28,
          if j == a.1 then (0 : Int) else Int.ofNat (Int.natAbs (eEntry7 a.1 j)) : Int) : ℝ) := by
      have hfin : (∑ b : Fin 28, if b = a then (0 : ℝ) else |E a b|) =
          ∑ b : Fin 28, if b.1 = a.1 then (0 : ℝ) else |(eEntry7 a.1 b.1 : ℝ)| := by
        refine Finset.sum_congr rfl fun b _ => by simp [Fin.ext_iff, E]
      rw [hfin, Fin.sum_univ_eq_sum_range (fun j => if j = a.1 then (0 : ℝ) else |(eEntry7 a.1 j : ℝ)|), Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = a.1
      · simp [hj]
      · have hne : (j == a.1) = false := beq_false_of_ne hj
        simp only [hj, ↓reduceIte, hne, Bool.false_eq_true]
        exact (int_natAbs_cast_eq_abs _).symm
    rw [hsumR]
    exact hleR
  have hk_pos : (0 : ℝ) < (kQ7 : ℝ) ^ 2 := by
    have : 0 < kQ7 := by decide
    have : (0 : ℝ) < (kQ7 : ℝ) := by exact_mod_cast this
    positivity
  have hdg : (0 : ℝ) ≤ (denG7 : ℝ) := by
    have : 0 ≤ denG7 := by decide
    exact_mod_cast this
  have hE : ∀ a b : Fin 28, E a b = (kQ7 : ℝ) ^ 2 * (matGet gInt7 a.1 b.1 : ℝ) -
      (denG7 : ℝ) * ∑ k : Fin 28, (matGet qInt7 a.1 k.1 : ℝ) * (matGet qInt7 b.1 k.1 : ℝ) := by
    intro a b
    dsimp [E, eEntry7]
    rw [foldl_add_eq_sum, zero_add, list_map_range_sum_eq, ← Fin.sum_univ_eq_sum_range]
    have hsub := Int.cast_sub (R := ℝ) ((kQ7 * kQ7) * matGet gInt7 a.1 b.1)
      (denG7 * ∑ i : Fin 28, matGet qInt7 a.1 i.1 * matGet qInt7 b.1 i.1)
    rw [hsub, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_sum]
    have hq_sum : (∑ i : Fin 28, ((matGet qInt7 a.1 i.1 * matGet qInt7 b.1 i.1 : Int) : ℝ)) =
        ∑ i : Fin 28, (matGet qInt7 a.1 i.1 : ℝ) * (matGet qInt7 b.1 i.1 : ℝ) :=
      Finset.sum_congr rfl fun k _ => Int.cast_mul _ _
    rw [hq_sum]
    ring
  have hGram : ∀ i j : Fin 64, 4 * (m7Lookup i.1 j.1 : ℝ) =
      ∑ a : Fin 28, ∑ b : Fin 28,
        (matGet bLLL7 i.1 a.1 : ℝ) * (matGet gInt7 a.1 b.1 : ℝ) * (matGet bLLL7 j.1 b.1 : ℝ) := by
    intro i j
    have hgZ := (gram_eq7 i j).symm
    have hgR := congrArg (Int.cast : Int → ℝ) hgZ
    have hsumR : ((∑ x : Fin 28, ∑ y : Fin 28,
        matGet bLLL7 i.1 x.1 * matGet gInt7 x.1 y.1 * matGet bLLL7 j.1 y.1 : Int) : ℝ) =
        ∑ a : Fin 28, ∑ b : Fin 28,
          (matGet bLLL7 i.1 a.1 : ℝ) * (matGet gInt7 a.1 b.1 : ℝ) * (matGet bLLL7 j.1 b.1 : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [Int.cast_mul, Int.cast_mul]
    rw [hsumR, Int.cast_mul] at hgR
    simpa using hgR.symm
  have hquad_m7_nonneg := quadratic_nonneg_of_factored_dd
    (fun i j => (m7Lookup i.1 j.1 : ℝ))
    (fun i a => (matGet bLLL7 i.1 a.1 : ℝ))
    (fun a b => (matGet gInt7 a.1 b.1 : ℝ))
    (fun a k => (matGet qInt7 a.1 k.1 : ℝ))
    E (kQ7 : ℝ) (denG7 : ℝ) hk_pos hdg hSym hDD hE hGram u
  have hdenR : (0 : ℝ) < (denM7 : ℝ) := by
    have : 0 < denM7 := by decide
    exact_mod_cast this
  have hgoal_eq :
      (∑ p : AugCylVar 7 3, ∑ q : AugCylVar 7 3, v p * augMoment m7Moment p q * v q) =
        (∑ i : Fin 64, ∑ j : Fin 64, u i * (m7Lookup i.1 j.1 : ℝ) * u j) / (denM7 : ℝ) := by
    rw [sum_aug7_3_eq_fin64, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_aug7_3_eq_fin64, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [augMoment_m7_nat_eq i j]
    dsimp [u]
    ring
  rw [hgoal_eq]
  exact div_nonneg hquad_m7_nonneg hdenR.le

/-- Shared helper: NO `B = 3` `{0, 1}` integer solution exists for `CausalCylinderFreeLP S 3 A`
whenever `S < 2 * A` (used uniformly for both `(7, 3, 4)` and `(28, 3, 16)`!). -/
private lemma no_binary_cycle_b3_of_gt_half {S A : ℕ} (hS : 1 ≤ S) (hgt : S < 2 * A)
    {x c z : Fin S → Fin 3 → ℝ} (hlp : CausalCylinderFreeLP S 3 A x c z)
    (hbin : ∀ (t : Fin S) (i : Fin 3), x t i = 0 ∨ x t i = 1) : False := by
  have hB : 1 ≤ 3 := by decide
  have hstep : ∀ t : Fin S,
      let t' : Fin S := ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩
      2 * pauliLinVal 3 (x t') =
        pauliLinVal 3 (x t) + 2 * pauliLinVal 3 (z t) + x t ⟨0, hB⟩ :=
    fun t => causal_cylinder_row_step_identity hS hB hlp t
  have hval_lt8 : ∀ t : Fin S, pauliLinVal 3 (x t) ≤ 7 := by
    intro t
    unfold pauliLinVal
    rw [Fin.sum_univ_three]
    rcases hbin t 0 with h0 | h0 <;> rcases hbin t 1 with h1 | h1 <;>
      rcases hbin t 2 with h2 | h2 <;> norm_num [h0, h1, h2]
  have hz_eq : ∀ t : Fin S, pauliLinVal 3 (z t) = x t 0 * pauliLinVal 3 (x t) := by
    intro t
    have hm := hlp.2.2.2.1 t
    have hz01 := hlp.2.2.1 t
    unfold pauliLinVal
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hzi : ∀ i : Fin 3, z t i = x t 0 * x t i := by
      intro i
      have hmi := hm i
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte] at hmi
        have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        rcases hbin t 0 with h0 | h0 <;> simp [h0, hmi]
      · simp only [hi0, ↓reduceIte] at hmi
        rcases hbin t 0 with h0 | h0
        · rw [show (⟨0, Fin.pos i⟩ : Fin 3) = 0 from rfl, h0] at hmi
          simp only [h0, zero_mul]
          linarith [(hz01 i).1, hmi.1]
        · rw [show (⟨0, Fin.pos i⟩ : Fin 3) = 0 from rfl, h0] at hmi
          simp only [h0, one_mul]
          linarith [hmi.2.1, hmi.2.2]
    rw [hzi 0, hzi 1, hzi 2]
    ring
  have hno_odd_next : ∀ t : Fin S,
      x t 0 + x ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩ 0 ≤ 1 := by
    intro t
    set t' : Fin S := ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩
    rcases hbin t 0 with h0 | h0
    · have hle1 : x t' 0 ≤ 1 := (hlp.1 t' 0).2
      linarith
    · -- First rule out X_u ≥ 5 when x u 0 = 1 (2 X_{u'} = 3 X_u + 1 ≥ 16 > 14)
      have hodd_le3 : ∀ u : Fin S, x u 0 = 1 → pauliLinVal 3 (x u) ≤ 3 := by
        intro u hu0
        set u' : Fin S := ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩
        have hsu := hstep u
        dsimp only at hsu
        rw [hz_eq u, show (⟨0, hB⟩ : Fin 3) = 0 from rfl, hu0, one_mul] at hsu
        have hU'7 := hval_lt8 u'
        rcases hbin u 1 with h1 | h1 <;> rcases hbin u 2 with h2 | h2
        · unfold pauliLinVal; rw [Fin.sum_univ_three]; norm_num [hu0, h1, h2]
        · have : pauliLinVal 3 (x u) = 5 := by unfold pauliLinVal; rw [Fin.sum_univ_three]; norm_num [hu0, h1, h2]
          linarith
        · unfold pauliLinVal; rw [Fin.sum_univ_three]; norm_num [hu0, h1, h2]
        · have : pauliLinVal 3 (x u) = 7 := by unfold pauliLinVal; rw [Fin.sum_univ_three]; norm_num [hu0, h1, h2]
          linarith
      -- Now for t with x t 0 = 1: if X_t = 3 then 2 X_{t'} = 10 -> X_{t'} = 5 (contradicts hodd_le3 t')!
      have hs := hstep t
      dsimp only at hs
      rw [hz_eq t, show (⟨0, hB⟩ : Fin 3) = 0 from rfl, h0, one_mul] at hs
      have hXt3 := hodd_le3 t h0
      have hX_val : pauliLinVal 3 (x t) = 1 + 2 * x t 1 + 4 * x t 2 := by
        unfold pauliLinVal; rw [Fin.sum_univ_three]; norm_num [h0]
      have hx2 : x t 2 = 0 := by
        rcases hbin t 2 with h2 | h2
        · exact h2
        · exfalso; have h1 : 0 ≤ x t 1 := (hlp.1 t 1).1; linarith
      have hx1 : x t 1 = 0 := by
        rcases hbin t 1 with h1 | h1
        · exact h1
        · exfalso
          have hXt_eq3 : pauliLinVal 3 (x t) = 3 := by linarith
          have hXt'_eq5 : pauliLinVal 3 (x t') = 5 := by linarith
          rcases hbin t' 0 with ht'0 | ht'0
          · have hX'_val : pauliLinVal 3 (x t') = 2 * x t' 1 + 4 * x t' 2 := by
              unfold pauliLinVal; rw [Fin.sum_univ_three]; norm_num [ht'0]
            rcases hbin t' 1 with h1' | h1' <;> rcases hbin t' 2 with h2' | h2' <;>
              norm_num [h1', h2'] at hX'_val <;> linarith
          · have ht'3 := hodd_le3 t' ht'0
            linarith
      rw [hX_val, hx1, hx2] at hs
      have hXt'_eq : pauliLinVal 3 (x t') = 2 := by linarith
      have hX'_val : pauliLinVal 3 (x t') = x t' 0 + 2 * x t' 1 + 4 * x t' 2 := by
        unfold pauliLinVal; rw [Fin.sum_univ_three]; norm_num
      rw [hX'_val] at hXt'_eq
      rcases hbin t' 0 with h0' | h0'
      · linarith
      · rcases hbin t' 1 with h1' | h1' <;> rcases hbin t' 2 with h2' | h2' <;>
          norm_num [h0', h1', h2'] at hXt'_eq
  have hsum_shift : ∑ t : Fin S, x ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩ 0 = ∑ t : Fin S, x t 0 := by
    refine Finset.sum_bij (fun t _ => ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t1 _ t2 _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have h1 := t1.isLt; have h2 := t2.isLt
      by_cases ht1 : t1.1 + 1 = S <;> by_cases ht2 : t2.1 + 1 = S
      · exact Fin.ext (by omega)
      · rw [ht1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
      · rw [ht2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · intro u _
      refine ⟨⟨(u.1 + S - 1) % S, Nat.mod_lt _ hS⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      have hu := u.isLt
      by_cases hu0 : u.1 = 0
      · have h1 : (0 + S - 1) % S = S - 1 := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (S - 1 + 1) % S = 0 := by
          rw [show S - 1 + 1 = S by omega, Nat.mod_self]
        rw [hu0, h1, h2]
      · have h1 : (u.1 + S - 1) % S = u.1 - 1 := by
          rw [show u.1 + S - 1 = S + (u.1 - 1) by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (u.1 - 1 + 1) % S = u.1 := by
          rw [show u.1 - 1 + 1 = u.1 by omega]
          exact Nat.mod_eq_of_lt hu
        rw [h1, h2]
    · intro _ _; rfl
  have hsum_le : ∑ t : Fin S, (x t 0 + x ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩ 0) ≤ (S : ℝ) := by
    calc ∑ t : Fin S, (x t 0 + x ⟨(t.1 + 1) % S, Nat.mod_lt _ hS⟩ 0)
        ≤ ∑ _t : Fin S, (1 : ℝ) := Finset.sum_le_sum fun t _ => hno_odd_next t
      _ = (S : ℝ) := by simp
  have hA_eq : ∑ t : Fin S, x t 0 = (A : ℝ) := hlp.2.2.2.2.2.2.2 hB
  rw [Finset.sum_add_distrib, hsum_shift, hA_eq] at hsum_le
  have hgtR : (S : ℝ) < 2 * (A : ℝ) := by exact_mod_cast hgt
  linarith

/-- **Base Barrier (`free_word_lasserre_level2_sdp_cylinder_barrier_7_3_4`):**
on `(S = 7, B = 3, A = 4)` (`2^7 - 3^4 = 47 > 0`), `m7Moment` satisfies full `CausalCylinderLevel2SA 7 3 4`
AND strict `IsLasserreLevel2PSD 7 3`, while zero `{0, 1}` integer solutions exist. -/
theorem free_word_lasserre_level2_sdp_cylinder_barrier_7_3_4 :
    (0 : ℤ) < (2 : ℤ) ^ 7 - (3 : ℤ) ^ 4 ∧
    (∀ x c z : Fin 7 → Fin 3 → ℝ, CausalCylinderFreeLP 7 3 4 x c z →
      (∀ t i, x t i = 0 ∨ x t i = 1) → False) ∧
    (∃ M : CylVar 7 3 → CylVar 7 3 → ℝ,
      CausalCylinderLevel2SA 7 3 4 M ∧ IsLasserreLevel2PSD 7 3 M) :=
  ⟨by decide, fun _ _ _ hlp hbin => no_binary_cycle_b3_of_gt_half (by decide) (by decide) hlp hbin,
    ⟨m7Moment, m7Moment_level2_sa, m7Moment_lasserre_psd⟩⟩

/-! ## 5. Side B (`B-69`, `S = 28, B = 3, A = 16`, `D = 2^28 - 3^16 > 2^27`) -/

def lift4 (p : CylVar 28 3) : CylVar 7 3 :=
  (⟨p.1.1 % 7, Nat.mod_lt _ (by decide)⟩, p.2)

noncomputable def m28Moment : CylVar 28 3 → CylVar 28 3 → ℝ :=
  fun p q => m7Moment (lift4 p) (lift4 q)

private lemma lift4_next_mod (t : Fin 28) :
    ((t.1 + 1) % 28) % 7 = (t.1 % 7 + 1) % 7 := by
  have : 7 ∣ 28 := by decide
  omega

private lemma sum_fin28_mod7 (f : Fin 7 → ℝ) :
    (∑ t : Fin 28, f ⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩) = 4 * ∑ s : Fin 7, f s := by
  have h1 : (∑ t : Fin 28, f ⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩) =
      ∑ p : Fin 4 × Fin 7, f p.2 := by
    refine Finset.sum_bij
      (fun t _ => (⟨t.1 / 7, by omega⟩, ⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t1 _ t2 _ h
      have hq : t1.1 / 7 = t2.1 / 7 := congrArg (fun p => p.1.1) h
      have hr : t1.1 % 7 = t2.1 % 7 := congrArg (fun p => p.2.1) h
      exact Fin.ext (by omega)
    · intro ⟨q, r⟩ _
      refine ⟨⟨q.1 * 7 + r.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [h1, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

theorem m28Moment_level2_sa : CausalCylinderLevel2SA 28 3 16 m28Moment := by
  have h7 := m7Moment_level2_sa
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q; exact h7.1 (lift4 p) (lift4 q)
  · intro p; exact h7.2.1 (lift4 p)
  · intro p q; exact h7.2.2.1 (lift4 p) (lift4 q)
  · intro t i hB; exact h7.2.2.2.1 ⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩ i hB
  · -- CausalCylinderFreeLP 28 3 16
    rcases h7.2.2.2.2.1 with ⟨hx, hc, hz, hmc, hc0, hmid, htop, hsum⟩
    refine ⟨fun t i => hx _ i, fun t i => hc _ i, fun t i => hz _ i, fun t i => hmc _ i,
      fun t hB => hc0 _ hB, ?_, ?_, ?_⟩
    · intro t i hi1
      have hm := hmid ⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩ i hi1
      have hl : (⟨((t.1 + 1) % 28) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
          ⟨(t.1 % 7 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext (lift4_next_mod t)
      simpa [m28Moment, lift4, hl] using hm
    · intro t hB
      have ht := htop ⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩ hB
      have hl : (⟨((t.1 + 1) % 28) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
          ⟨(t.1 % 7 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext (lift4_next_mod t)
      simpa [m28Moment, lift4, hl] using ht
    · intro hB
      have hsum7 := hsum hB
      have hsplit28 := sum_fin28_mod7 (fun s => m7Moment (s, 0, ⟨0, hB⟩) (s, 0, ⟨0, hB⟩))
      simp only [m28Moment, lift4]
      rw [hsplit28, hsum7]
      norm_num
  · intro hS hB t r
    have hr := h7.2.2.2.2.2.1 (by decide) hB ⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩ (lift4 r)
    have hl : (⟨((t.1 + 1) % 28) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
        ⟨(t.1 % 7 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext (lift4_next_mod t)
    rcases hr with ⟨hr1, hr2, hr3, hr4⟩
    refine ⟨hr1, hr2, ?_, ?_⟩
    · intro i hi1
      simpa [m28Moment, lift4, hl] using hr3 i hi1
    · simpa [m28Moment, lift4, hl] using hr4
  · intro hB r
    have hsum7 := h7.2.2.2.2.2.2 hB (lift4 r)
    have hsplit28 := sum_fin28_mod7 (fun s => m7Moment (s, 0, ⟨0, hB⟩) (lift4 r))
    change (∑ t : Fin 28, m7Moment (⟨t.1 % 7, Nat.mod_lt _ (by decide)⟩, 0, ⟨0, hB⟩) (lift4 r)) =
      (16 : ℝ) * m7Moment (lift4 r) (lift4 r)
    rw [hsplit28, hsum7]
    ring

def augLift4 : AugCylVar 28 3 → AugCylVar 7 3
  | none => none
  | some p => some (lift4 p)

theorem m28Moment_lasserre_psd : IsLasserreLevel2PSD 28 3 m28Moment := by
  intro v
  set w : AugCylVar 7 3 → ℝ := fun a =>
    ∑ i ∈ Finset.univ.filter (fun i => augLift4 i = a), v i
  have hm_eq : ∀ i j : AugCylVar 28 3,
      augMoment m28Moment i j = augMoment m7Moment (augLift4 i) (augLift4 j) := by
    intro i j
    rcases i with _ | p <;> rcases j with _ | q <;> rfl
  have hfib : (∑ i : AugCylVar 28 3, ∑ j : AugCylVar 28 3, v i * augMoment m28Moment i j * v j) =
      ∑ a : AugCylVar 7 3, ∑ b : AugCylVar 7 3, w a * augMoment m7Moment a b * w b := by
    have hL : ∀ f : AugCylVar 28 3 → ℝ, (∑ i : AugCylVar 28 3, f i) =
        ∑ a : AugCylVar 7 3, ∑ i ∈ Finset.univ.filter (fun i => augLift4 i = a), f i := by
      intro f
      exact (Finset.sum_fiberwise Finset.univ augLift4 f).symm
    rw [hL]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ i ∈ Finset.univ.filter (fun i => augLift4 i = a),
        (∑ j : AugCylVar 28 3, v i * augMoment m28Moment i j * v j) =
          ∑ b : AugCylVar 7 3, v i * augMoment m7Moment a b * w b := by
      intro i hi
      have hia : augLift4 i = a := (Finset.mem_filter.mp hi).2
      rw [hL]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : augLift4 j = b := (Finset.mem_filter.mp hj).2
      rw [hm_eq, hia, hjb]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [hfib]
  exact m7Moment_lasserre_psd w

/-- **Barrier `B-68` (`free_word_lasserre_level2_sdp_cylinder_barrier_28_3_16`):**
on `(S = 28, B = 3, A = 16)` (`D = 2^28 - 3^16 = 225,388,735 > 2^27`, zero `{0, 1}` integer solutions),
the 4-fold periodic lift of `m7Moment` satisfies BOTH full Level-2 Sherali–Adams `CausalCylinderLevel2SA 28 3 16`
AND full Level-2 Lasserre Sum-of-Squares PSD `IsLasserreLevel2PSD 28 3`. -/
theorem free_word_lasserre_level2_sdp_cylinder_barrier_28_3_16 :
    (2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - (3 : ℤ) ^ 16 ∧
    (∀ x c z : Fin 28 → Fin 3 → ℝ, CausalCylinderFreeLP 28 3 16 x c z →
      (∀ t i, x t i = 0 ∨ x t i = 1) → False) ∧
    (∃ M : CylVar 28 3 → CylVar 28 3 → ℝ,
      CausalCylinderLevel2SA 28 3 16 M ∧ IsLasserreLevel2PSD 28 3 M) :=
  ⟨by decide, fun _ _ _ hlp hbin => no_binary_cycle_b3_of_gt_half (by decide) (by decide) hlp hbin,
    ⟨m28Moment, m28Moment_level2_sa, m28Moment_lasserre_psd⟩⟩

/-- Non-vacuity witness for `B-68` (`(S = 28, B = 3, A = 16)` with `D = 2^28 - 3^16 > 2^27`). -/
example : ∃ M : CylVar 28 3 → CylVar 28 3 → ℝ,
    (2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - (3 : ℤ) ^ 16 ∧
    CausalCylinderLevel2SA 28 3 16 M ∧ IsLasserreLevel2PSD 28 3 M :=
  ⟨m28Moment, by decide, m28Moment_level2_sa, m28Moment_lasserre_psd⟩

#print axioms certSA2_28_17_4_not_lasserre_psd
#print axioms causal_cylinder_fixed_word_lasserre2_refutes_ghostWord28
#print axioms free_word_lasserre_level2_sdp_cylinder_barrier_7_3_4
#print axioms free_word_lasserre_level2_sdp_cylinder_barrier_28_3_16

end CollatzSynthesis.CylinderLasserre2SDPBarrier
