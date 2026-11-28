import CollatzLean.Base3KummerBorrow
import PerfectoidBridge.TwoBodyControlBarrier
import Mathlib.Tactic

/-!
# Phase 58 (Frontier 2B): Base-3 Permutation & Radius-1 De Bruijn Ising Barriers (`B-20b`, `B-20c`)

Complements `CollatzLean.Base3KummerBorrow` (`B-20a`) with two universally quantified
impossibility barriers above `2^27`:

1. **Barrier `B-20b` — Permutation-Invariant Ternary Anagram Wall
   (`no_symmetric_base3_lyapunov_above_threshold`):**
   Using the infinite family `base3AnagramSeed k := (1404 * 81^k + 71) / 5`, for **every**
   threshold `M : ℕ`, **every** `StrictMono g : ℕ → ℝ`, and **every** permutation-invariant
   functional `Φ : List ℕ → ℝ` (`l₁.Perm l₂ → Φ l₁ = Φ l₂`), `g(n) + Φ(base3Digits n)` fails to
   decrease at `n = base3AnagramSeed M > M`.
2. **Barrier `B-20c` — Full `18`-Dimensional Radius-1 Base-3 De Bruijn Ising Farkas Barrier
   (`no_one_step_base3_deBruijn_ising_lyapunov_above_134m`):**
   Upgrading from symmetric digit counts to arbitrary 1-step potentials over ALL 18 radius-1
   local ternary features:
   `base3IsingPot g ψ_lsb ψ_msb φ K n := g n + ψ_lsb d₀ + ψ_msb d_{L-1} + ∑ φ(d_i) + ∑ K(d_i, d_{i+1})`,
   an exact 7-seed, 28-bit positive integer Farkas dual ray above `2^27` (`∑ w_i · Δfeat_i = 0`,
   with all 7 transitions strictly rising `syracuseStep s_i > s_i`) proves `B-20c` against
   **every** `StrictMono g` and **every** `(ψ_lsb, ψ_msb, φ, K)`.
-/

namespace PerfectoidBridge

open scoped BigOperators
open CollatzLean

noncomputable section

/-- Adjacent pair decomposition of a digit list: `[d₀, d₁, d₂, ...] ↦ [(d₀, d₁), (d₁, d₂), ...]`. -/
def adjDigitPairs3 : List ℕ → List (ℕ × ℕ)
  | a :: b :: xs => (a, b) :: adjDigitPairs3 (b :: xs)
  | _ => []

private theorem adjDigitPairs3_lt_three (ds : List ℕ) (h : ∀ d ∈ ds, d < 3) :
    ∀ p ∈ adjDigitPairs3 ds, p.1 < 3 ∧ p.2 < 3 := by
  induction ds with
  | nil => intro p hp; simp [adjDigitPairs3] at hp
  | cons a rest ih =>
    cases rest with
    | nil => intro p hp; simp [adjDigitPairs3] at hp
    | cons b xs =>
      intro p hp
      simp only [adjDigitPairs3, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨h a (by simp), h b (by simp)⟩
      · exact ih (fun d hd => h d (by simp [hd])) p hp

/-- **Exact `18`-Dimensional Base-3 De Bruijn Feature Vector:**
    - `0..2`: 3 trit counts (`φ(d)`)
    - `3..11`: 9 adjacent 2-gram transition counts (`K(d_i, d_{i+1})`)
    - `12..14`: 3 LSB boundary indicators (`ψ_lsb(d₀)`)
    - `15..17`: 3 MSB boundary indicators (`ψ_msb(d_{L-1})`). -/
def base3Feat18 (ds : List ℕ) (j : Fin 18) : ℕ :=
  if j.1 < 3 then ds.count j.1
  else if j.1 < 12 then
    let idx := j.1 - 3
    (adjDigitPairs3 ds).count (idx / 3, idx % 3)
  else if j.1 < 15 then
    if ds.head? = some (j.1 - 12) then 1 else 0
  else
    if ds.getLast? = some (j.1 - 15) then 1 else 0

/-- Arbitrary `18`-feature radius-1 Base-3 De Bruijn Ising potential over `ℝ`. -/
def base3IsingPot (g : ℕ → ℝ) (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  let ds := base3Digits n
  g n +
    (ds.head?.map ψ_lsb).getD 0 +
    (ds.getLast?.map ψ_msb).getD 0 +
    (ds.map φ).sum +
    ((adjDigitPairs3 ds).map (fun p => K p.1 p.2)).sum

private def weightBasis18 (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (j : Fin 18) : ℝ :=
  if j.1 < 3 then φ j.1
  else if j.1 < 12 then
    let idx := j.1 - 3
    K (idx / 3) (idx % 3)
  else if j.1 < 15 then ψ_lsb (j.1 - 12)
  else ψ_msb (j.1 - 15)

private theorem sum_map_eq_count3 (φ : ℕ → ℝ) (ds : List ℕ) (h3 : ∀ d ∈ ds, d < 3) :
    (ds.map φ).sum = ∑ d ∈ Finset.range 3, (ds.count d : ℝ) * φ d := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha : a < 3 := h3 a (by simp)
    have hrest : ∀ d ∈ ds, d < 3 := fun d hd => h3 d (by simp [hd])
    rw [List.map_cons, List.sum_cons, ih hrest]
    have hsplit : ∀ k ∈ Finset.range 3,
        (((a :: ds).count k : ℕ) : ℝ) * φ k =
          (ds.count k : ℝ) * φ k + (if k = a then φ a else 0) := by
      intro k _
      by_cases hka : k = a
      · subst hka
        simp
        ring
      · have hne : (a == k) = false := beq_false_of_ne (fun h => hka h.symm)
        simp [List.count_cons, hka, hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdelta : (∑ k ∈ Finset.range 3, if k = a then φ a else 0) = φ a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr ha))
    rw [hdelta]
    ring

private theorem sum_map_eq_pair9 (K : ℕ → ℕ → ℝ) (ps : List (ℕ × ℕ))
    (h3 : ∀ p ∈ ps, p.1 < 3 ∧ p.2 < 3) :
    (ps.map (fun p => K p.1 p.2)).sum =
      ∑ idx ∈ Finset.range 9, (ps.count (idx / 3, idx % 3) : ℝ) * K (idx / 3) (idx % 3) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : p.1 < 3 ∧ p.2 < 3 := h3 p (by simp)
    have hrest : ∀ q ∈ ps, q.1 < 3 ∧ q.2 < 3 := fun q hq => h3 q (by simp [hq])
    rw [List.map_cons, List.sum_cons, ih hrest]
    let p_idx := p.1 * 3 + p.2
    have hp_lt : p_idx < 9 := by dsimp [p_idx]; omega
    have hp_pair : (p_idx / 3, p_idx % 3) = p := by
      ext <;> dsimp [p_idx] <;> omega
    have hsplit : ∀ idx ∈ Finset.range 9,
        (((p :: ps).count (idx / 3, idx % 3) : ℕ) : ℝ) * K (idx / 3) (idx % 3) =
          (ps.count (idx / 3, idx % 3) : ℝ) * K (idx / 3) (idx % 3) +
            (if idx = p_idx then K p.1 p.2 else 0) := by
      intro idx _
      have hc :
          ((p :: ps).count (idx / 3, idx % 3) : ℝ) =
            (ps.count (idx / 3, idx % 3) : ℝ) + (if idx = p_idx then 1 else 0) := by
        rw [List.count_cons]
        by_cases hidx : idx = p_idx
        · subst hidx
          rw [hp_pair]
          simp
        · have hpair_ne : p ≠ (idx / 3, idx % 3) := by
            intro h
            apply hidx
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            dsimp [p_idx]
            omega
          have hne : (p == (idx / 3, idx % 3)) = false := beq_false_of_ne hpair_ne
          simp [hne, hidx]
      rw [hc]
      by_cases hidx : idx = p_idx
      · subst hidx
        have h1 : p_idx / 3 = p.1 := congrArg Prod.fst hp_pair
        have h2 : p_idx % 3 = p.2 := congrArg Prod.snd hp_pair
        rw [hp_pair, h1, h2]
        simp
        ring
      · simp [hidx]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdelta : (∑ idx ∈ Finset.range 9, if idx = p_idx then K p.1 p.2 else 0) = K p.1 p.2 := by
      rw [Finset.sum_eq_single p_idx]
      · simp
      · intro idx _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hp_lt))
    rw [hdelta]
    ring

private theorem option_map_getD_eq_sum3 (ψ : ℕ → ℝ) (o : Option ℕ)
    (h3 : ∀ d, o = some d → d < 3) :
    (o.map ψ).getD 0 = ∑ d ∈ Finset.range 3, (if o = some d then (1 : ℝ) else 0) * ψ d := by
  cases o with
  | none => simp
  | some d0 =>
    have hd0 : d0 < 3 := h3 d0 rfl
    simp only [Option.map_some, Option.getD_some]
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hne
      have hopt : (some d0 == some d) = false := by simp [hne.symm]
      simp [hne.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hd0))

private lemma list_head?_mem3 {xs : List ℕ} {d : ℕ} (h : xs.head? = some d) : d ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

private theorem base3IsingPot_eq_sum_feat18 (g : ℕ → ℝ) (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (n : ℕ) :
    base3IsingPot g ψ_lsb ψ_msb φ K n =
      g n + ∑ j : Fin 18, (base3Feat18 (base3Digits n) j : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K j := by
  dsimp only [base3IsingPot]
  set ds := base3Digits n
  have h3 : ∀ d ∈ ds, d < 3 := base3Digits_lt_three n
  have hp3 : ∀ p ∈ adjDigitPairs3 ds, p.1 < 3 ∧ p.2 < 3 := adjDigitPairs3_lt_three ds h3
  have hhead3 : ∀ d, ds.head? = some d → d < 3 := fun d hd => h3 d (list_head?_mem3 hd)
  have hlast3 : ∀ d, ds.getLast? = some d → d < 3 := by
    intro d hd
    exact h3 d (List.mem_of_mem_getLast? hd)
  rw [sum_map_eq_count3 φ ds h3, sum_map_eq_pair9 K (adjDigitPairs3 ds) hp3,
    option_map_getD_eq_sum3 ψ_lsb ds.head? hhead3,
    option_map_getD_eq_sum3 ψ_msb ds.getLast? hlast3]
  have hcast :
      (∑ j : Fin 18, (base3Feat18 ds j : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K j) =
        ∑ x ∈ Finset.range 18, if hx : x < 18 then
          (base3Feat18 ds ⟨x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0 := by
    symm
    refine Finset.sum_bij (fun x hx => ⟨x, Finset.mem_range.mp hx⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.1, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩)
      (fun x hx => by simp [Finset.mem_range.mp hx])
  have hsplit18 :
      (∑ x ∈ Finset.range 18, if hx : x < 18 then
        (base3Feat18 ds ⟨x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0) =
      (∑ x ∈ Finset.range 3, if hx : x < 18 then
        (base3Feat18 ds ⟨x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0) +
      (∑ x ∈ Finset.range 9, if hx : 3 + x < 18 then
        (base3Feat18 ds ⟨3 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨3 + x, hx⟩ else 0) +
      (∑ x ∈ Finset.range 3, if hx : 12 + x < 18 then
        (base3Feat18 ds ⟨12 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨12 + x, hx⟩ else 0) +
      (∑ x ∈ Finset.range 3, if hx : 15 + x < 18 then
        (base3Feat18 ds ⟨15 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨15 + x, hx⟩ else 0) := by
    have s1 := Finset.sum_range_add
      (fun x => if hx : x < 18 then (base3Feat18 ds ⟨x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0)
      3 15
    have s2 := Finset.sum_range_add
      (fun x => if hx : 3 + x < 18 then (base3Feat18 ds ⟨3 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨3 + x, hx⟩ else 0)
      9 6
    have s3 := Finset.sum_range_add
      (fun x => if hx : 12 + x < 18 then (base3Feat18 ds ⟨12 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨12 + x, hx⟩ else 0)
      3 3
    simp only [show 3 + 15 = 18 by rfl, show 9 + 6 = 15 by rfl, show 3 + 3 = 6 by rfl] at s1 s2 s3
    rw [s1, s2]
    have h12 : ∀ x, (if hx : 3 + (9 + x) < 18 then
        (base3Feat18 ds ⟨3 + (9 + x), hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨3 + (9 + x), hx⟩ else 0) =
        (if hx : 12 + x < 18 then
        (base3Feat18 ds ⟨12 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨12 + x, hx⟩ else 0) := by
      intro x; simp only [show 3 + (9 + x) = 12 + x by omega]
    have h15 : ∀ x, (if hx : 12 + (3 + x) < 18 then
        (base3Feat18 ds ⟨12 + (3 + x), hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨12 + (3 + x), hx⟩ else 0) =
        (if hx : 15 + x < 18 then
        (base3Feat18 ds ⟨15 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨15 + x, hx⟩ else 0) := by
      intro x; simp only [show 12 + (3 + x) = 15 + x by omega]
    rw [Finset.sum_congr rfl (fun x _ => h12 x), s3, Finset.sum_congr rfl (fun x _ => h15 x)]
    ring
  rw [hcast, hsplit18]
  have f1 : (∑ d ∈ Finset.range 3, (ds.count d : ℝ) * φ d) =
      ∑ x ∈ Finset.range 3, if hx : x < 18 then
        (base3Feat18 ds ⟨x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx3 : x < 3 := Finset.mem_range.mp hx
    have hx18 : x < 18 := by omega
    simp [hx18, base3Feat18, weightBasis18, hx3]
  have f2 : (∑ idx ∈ Finset.range 9, ((adjDigitPairs3 ds).count (idx / 3, idx % 3) : ℝ) * K (idx / 3) (idx % 3)) =
      ∑ x ∈ Finset.range 9, if hx : 3 + x < 18 then
        (base3Feat18 ds ⟨3 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨3 + x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx9 : x < 9 := Finset.mem_range.mp hx
    have hx18 : 3 + x < 18 := by omega
    have hnot3 : ¬ (3 + x < 3) := by omega
    have hlt12 : 3 + x < 12 := by omega
    simp [hx18, base3Feat18, weightBasis18, hnot3, hlt12]
  have f3 : (∑ d ∈ Finset.range 3, (if ds.head? = some d then (1 : ℝ) else 0) * ψ_lsb d) =
      ∑ x ∈ Finset.range 3, if hx : 12 + x < 18 then
        (base3Feat18 ds ⟨12 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨12 + x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx3 : x < 3 := Finset.mem_range.mp hx
    have hx18 : 12 + x < 18 := by omega
    have hnot3 : ¬ (12 + x < 3) := by omega
    have hnot12 : ¬ (12 + x < 12) := by omega
    have hlt15 : 12 + x < 15 := by omega
    simp [hx18, base3Feat18, weightBasis18, hnot3, hnot12, hlt15]
  have f4 : (∑ d ∈ Finset.range 3, (if ds.getLast? = some d then (1 : ℝ) else 0) * ψ_msb d) =
      ∑ x ∈ Finset.range 3, if hx : 15 + x < 18 then
        (base3Feat18 ds ⟨15 + x, hx⟩ : ℝ) * weightBasis18 ψ_lsb ψ_msb φ K ⟨15 + x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx3 : x < 3 := Finset.mem_range.mp hx
    have hx18 : 15 + x < 18 := by omega
    have hnot3 : ¬ (15 + x < 3) := by omega
    have hnot12 : ¬ (15 + x < 12) := by omega
    have hnot15 : ¬ (15 + x < 15) := by omega
    simp [hx18, base3Feat18, weightBasis18, hnot3, hnot12, hnot15]
  rw [← f1, ← f2, ← f3, ← f4]
  ring

/-! ### 1. Barrier `B-20b`: Universal Permutation-Invariant Base-3 Anagram Wall -/

/-- **Barrier `B-20b` (Permutation-Invariant Ternary Anagram Wall):**
    for **every** threshold `M : ℕ`, **every** strictly monotone `g : ℕ → ℝ`, and **every**
    permutation-invariant functional `Φ : List ℕ → ℝ` (`l₁.Perm l₂ → Φ l₁ = Φ l₂`),
    there exists an odd integer `n > M` (`base3AnagramSeed M`) whose single Syracuse step
    strictly increases `g n + Φ (base3Digits n)`. -/
theorem no_symmetric_base3_lyapunov_above_threshold (M : ℕ) (g : ℕ → ℝ) (hg : StrictMono g)
    (Φ : List ℕ → ℝ) (hperm : ∀ l₁ l₂ : List ℕ, l₁.Perm l₂ → Φ l₁ = Φ l₂) :
    ∃ n : ℕ, M < n ∧ n % 2 = 1 ∧
      g n + Φ (base3Digits n) < g (syracuseStep n) + Φ (base3Digits (syracuseStep n)) := by
  let n := base3AnagramSeed M
  have hgt : M < n := lt_base3AnagramSeed M
  have hodd : n % 2 = 1 := base3AnagramSeed_odd M
  have hrise : n < syracuseStep n := base3AnagramSeed_lt_syracuse M
  have hperm_digits : (base3Digits (syracuseStep n)).Perm (base3Digits n) :=
    List.perm_iff_count.mpr (fun d => base3AnagramSeed_digit_count_eq M d)
  have hphi : Φ (base3Digits (syracuseStep n)) = Φ (base3Digits n) :=
    hperm _ _ hperm_digits
  have hg_lt : g n < g (syracuseStep n) := hg hrise
  refine ⟨n, hgt, hodd, ?_⟩
  linarith

/-- Non-Vacuity Witness for `B-20b`: `base3AnagramSeed 6 > 2^27` rises with identical trit multiset. -/
example : 134217728 < base3AnagramSeed 6 ∧ base3AnagramSeed 6 % 2 = 1 ∧
    base3AnagramSeed 6 < syracuseStep (base3AnagramSeed 6) ∧
    (base3Digits (syracuseStep (base3AnagramSeed 6))).Perm (base3Digits (base3AnagramSeed 6)) :=
  ⟨base3AnagramSeed_six_gt_134m, base3AnagramSeed_odd 6, base3AnagramSeed_lt_syracuse 6,
    List.perm_iff_count.mpr (fun d => base3AnagramSeed_digit_count_eq 6 d)⟩

/-! ### 2. Barrier `B-20c`: Exact 7-Seed `18`-Dim Ternary De Bruijn Ising Farkas Certificate -/

private def b20Seeds : Fin 7 → ℕ :=
  ![150031739, 157801031, 166812611, 447500555, 504982019, 507702071, 512577095]

private def b20Targets : Fin 7 → ℕ :=
  ![225047609, 236701547, 250218917, 671250833, 757473029, 761553107, 768865643]

private def b20Weights : Fin 7 → ℕ :=
  ![236, 346, 193, 6, 206, 218, 543]

private def base3Feat18Fast22 (n : ℕ) (j : Fin 18) : ℕ :=
  base3Feat18 (base3DigitsFuel 22 n) j

private theorem base3Feat18Fast22_eq {n : ℕ} (hn : n < 3 ^ 22) (j : Fin 18) :
    base3Feat18Fast22 n j = base3Feat18 (base3Digits n) j := by
  simp only [base3Feat18Fast22, base3DigitsFuel_eq_base3Digits 22 n hn]

private def featVec18Fast22 (n : ℕ) : List ℕ :=
  let ds := base3DigitsFuel 22 n
  let ps := adjDigitPairs3 ds
  let hd := ds.head?
  let lst := ds.getLast?
  (List.range 3).map ds.count ++
    ((List.range 9).map (fun idx => ps.count (idx / 3, idx % 3)) ++
      ((List.range 3).map (fun d => if hd = some d then 1 else 0) ++
        (List.range 3).map (fun d => if lst = some d then 1 else 0)))

private def nthNat3 : List ℕ → ℕ → ℕ
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat3 xs k
  | [], _ => 0

private def nthInt3 : List ℤ → ℕ → ℤ
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthInt3 xs k
  | [], _ => 0

private theorem nthNat3_append (xs ys : List ℕ) :
    ∀ j : ℕ, nthNat3 (xs ++ ys) j = if j < xs.length then nthNat3 xs j else nthNat3 ys (j - xs.length) := by
  induction xs with
  | nil => intro j; simp
  | cons x xs ih =>
    intro j
    cases j with
    | zero => simp [nthNat3]
    | succ j =>
      simp only [List.cons_append, List.length_cons, nthNat3]
      rw [ih j]
      have hlt : (j + 1 < xs.length + 1) ↔ (j < xs.length) := by omega
      have hsub : j + 1 - (xs.length + 1) = j - xs.length := by omega
      simp [hlt, hsub]

private theorem nthNat3_map_range {n : ℕ} (f : ℕ → ℕ) :
    ∀ j : ℕ, j < n → nthNat3 ((List.range n).map f) j = f j := by
  have haux : ∀ (xs : List ℕ) (k : ℕ), k < xs.length → nthNat3 (xs.map f) k = f (nthNat3 xs k) := by
    intro xs k hk
    induction xs generalizing k with
    | nil => simp at hk
    | cons x xs ih =>
      cases k with
      | zero => simp [nthNat3]
      | succ k => exact ih k (by simp at hk; omega)
  have hrange : ∀ m k : ℕ, k < m → nthNat3 (List.range m) k = k := by
    intro m k hk
    induction m generalizing k with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, nthNat3_append]
      by_cases hkm : k < m
      · have hlen : (List.range m).length = m := List.length_range
        rw [hlen, ite_eq_left_iff.mpr (fun h => absurd hkm h)]
        exact ih k hkm
      · have hk_eq : k = m := by omega
        subst hk_eq
        have hlen : (List.range k).length = k := List.length_range
        rw [hlen, ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl k)), Nat.sub_self]
        rfl
  intro j hj
  rw [haux (List.range n) j (by simpa using hj), hrange n j hj]

private theorem featVec18Fast22_length (n : ℕ) : (featVec18Fast22 n).length = 18 := by
  simp [featVec18Fast22]

private theorem featVec18Fast22_nth (n j : ℕ) (hj : j < 18) :
    nthNat3 (featVec18Fast22 n) j = base3Feat18Fast22 n ⟨j, hj⟩ := by
  dsimp only [featVec18Fast22, base3Feat18Fast22, base3Feat18]
  rw [nthNat3_append, List.length_map, List.length_range]
  by_cases h1 : j < 3
  · simp only [h1, ite_true]
    rw [nthNat3_map_range _ j h1]
  · simp only [h1, ite_false]
    rw [nthNat3_append, List.length_map, List.length_range]
    by_cases h2 : j < 12
    · have hj2 : j - 3 < 9 := by omega
      simp only [hj2, ite_true]
      rw [nthNat3_map_range _ (j - 3) hj2]
      simp [h2]
    · have hge2 : ¬ (j - 3 < 9) := by omega
      simp only [hge2, ite_false]
      rw [nthNat3_append, List.length_map, List.length_range]
      have hsub2 : j - 3 - 9 = j - 12 := by omega
      rw [hsub2]
      by_cases h3 : j < 15
      · have hj3 : j - 12 < 3 := by omega
        simp only [hj3, ite_true]
        rw [nthNat3_map_range _ (j - 12) hj3]
        simp [h2, h3]
      · have hge3 : ¬ (j - 12 < 3) := by omega
        have hsub3 : j - 12 - 3 = j - 15 := by omega
        simp only [hge3, ite_false]
        rw [hsub3, nthNat3_map_range _ (j - 15) (by omega)]
        simp [h2, h3]

private theorem nthInt3_replicate_zero : ∀ m j : ℕ, nthInt3 (List.replicate m 0) j = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, j + 1 => nthInt3_replicate_zero m j

private def addScaledVec3 (w : ℤ) : List ℕ → List ℕ → List ℤ → List ℤ
  | t :: ts, s :: ss, a :: acc => (a + w * ((t : ℤ) - (s : ℤ))) :: addScaledVec3 w ts ss acc
  | _, _, acc => acc

private theorem addScaledVec3_length (w : ℤ) :
    ∀ ts ss acc, ts.length = acc.length → ss.length = acc.length →
      (addScaledVec3 w ts ss acc).length = acc.length
  | [], _, [], _, _ => rfl
  | _ :: ts, _ :: ss, _ :: acc, h1, h2 => by
    simp only [addScaledVec3, List.length_cons] at h1 h2 ⊢
    exact congrArg Nat.succ (addScaledVec3_length w ts ss acc (by omega) (by omega))
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, _, [], h1, _ => by simp at h1

private theorem addScaledVec3_nth (w : ℤ) :
    ∀ ts ss acc, ts.length = acc.length → ss.length = acc.length →
      ∀ j : ℕ, j < acc.length →
        nthInt3 (addScaledVec3 w ts ss acc) j =
          nthInt3 acc j + w * ((nthNat3 ts j : ℤ) - (nthNat3 ss j : ℤ))
  | t :: ts, s :: ss, a :: acc, h1, h2, 0, hj => by simp [addScaledVec3, nthInt3, nthNat3]
  | t :: ts, s :: ss, a :: acc, h1, h2, j + 1, hj => by
    simp only [addScaledVec3, nthInt3, nthNat3]
    exact addScaledVec3_nth w ts ss acc (by simp at h1; omega) (by simp at h2; omega) j
      (by simp at hj; omega)
  | [], _, _ :: _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2, _, _ => by simp at h2
  | _, _, [], _, _, j, hj => by simp at hj

private def b20StepVec (acc : List ℤ) (i : Fin 7) : List ℤ :=
  addScaledVec3 (b20Weights i : ℤ) (featVec18Fast22 (b20Targets i)) (featVec18Fast22 (b20Seeds i)) acc

private def b20FarkasTotals : List ℤ :=
  (List.finRange 7).foldl b20StepVec (List.replicate 18 0)

private theorem b20FarkasTotals_zero : b20FarkasTotals = List.replicate 18 0 := by
  decide

private theorem foldl_b20StepVec_length (xs : List (Fin 7)) (init : List ℤ)
    (hinit : init.length = 18) : (xs.foldl b20StepVec init).length = 18 := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons i xs ih =>
    apply ih
    dsimp [b20StepVec]
    rw [addScaledVec3_length _ _ _ _ (by rw [featVec18Fast22_length, hinit])
      (by rw [featVec18Fast22_length, hinit])]
    exact hinit

private theorem foldl_b20StepVec_nth (xs : List (Fin 7)) (init : List ℤ)
    (hinit : init.length = 18) (j : ℕ) (hj : j < 18) :
    nthInt3 (xs.foldl b20StepVec init) j =
      nthInt3 init j +
        (xs.map (fun i => (b20Weights i : ℤ) *
          ((base3Feat18Fast22 (b20Targets i) ⟨j, hj⟩ : ℤ) -
            (base3Feat18Fast22 (b20Seeds i) ⟨j, hj⟩ : ℤ)))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons i xs ih =>
    have hstep_len : (b20StepVec init i).length = 18 := by
      dsimp [b20StepVec]
      rw [addScaledVec3_length _ _ _ _ (by rw [featVec18Fast22_length, hinit])
        (by rw [featVec18Fast22_length, hinit])]
      exact hinit
    rw [List.foldl_cons, ih (b20StepVec init i) hstep_len]
    dsimp only [b20StepVec]
    rw [addScaledVec3_nth _ _ _ _ (by rw [featVec18Fast22_length, hinit])
      (by rw [featVec18Fast22_length, hinit]) j (by rw [hinit]; exact hj),
      featVec18Fast22_nth _ j hj, featVec18Fast22_nth _ j hj]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem b20_seeds_check :
    ∀ i : Fin 7,
      134217728 < b20Seeds i ∧ b20Seeds i % 2 = 1 ∧
        3 * b20Seeds i + 1 = 2 * b20Targets i ∧ b20Targets i % 2 = 1 ∧
        b20Seeds i < b20Targets i ∧ b20Targets i < 3 ^ 22 ∧ 0 < b20Weights i := by
  decide

private theorem b20_farkas_ortho_fast :
    ∀ j : Fin 18,
      ∑ i : Fin 7, (b20Weights i : ℤ) *
        ((base3Feat18Fast22 (b20Targets i) j : ℤ) - (base3Feat18Fast22 (b20Seeds i) j : ℤ)) = 0 := by
  intro j
  have hsum_list :
      (∑ i : Fin 7, (b20Weights i : ℤ) *
        ((base3Feat18Fast22 (b20Targets i) j : ℤ) - (base3Feat18Fast22 (b20Seeds i) j : ℤ))) =
      ((List.finRange 7).map (fun i => (b20Weights i : ℤ) *
        ((base3Feat18Fast22 (b20Targets i) j : ℤ) -
          (base3Feat18Fast22 (b20Seeds i) j : ℤ)))).sum := by
    rw [← Fin.sum_univ_def]
  have hget := foldl_b20StepVec_nth (List.finRange 7) (List.replicate 18 0)
    (by simp) j.1 j.isLt
  have hfin : (⟨j.1, j.isLt⟩ : Fin 18) = j := Fin.eta j j.isLt
  change nthInt3 b20FarkasTotals j.1 =
    nthInt3 (List.replicate 18 (0 : ℤ)) j.1 +
      ((List.finRange 7).map (fun i => (b20Weights i : ℤ) *
        ((base3Feat18Fast22 (b20Targets i) ⟨j.1, j.isLt⟩ : ℤ) -
          (base3Feat18Fast22 (b20Seeds i) ⟨j.1, j.isLt⟩ : ℤ)))).sum at hget
  rw [b20FarkasTotals_zero, nthInt3_replicate_zero, zero_add, hfin] at hget
  rw [hsum_list, ← hget]

private theorem b20_seed_props (i : Fin 7) :
    134217728 < b20Seeds i ∧ b20Seeds i % 2 = 1 ∧
      syracuseStep (b20Seeds i) = b20Targets i ∧
      b20Seeds i < b20Targets i ∧ b20Targets i < 3 ^ 22 ∧ 0 < b20Weights i := by
  have h := b20_seeds_check i
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  unfold syracuseStep
  rw [h.2.2.1]
  have hodd := h.2.2.2.1
  have hstep1 : oddPart (2 * b20Targets i) = oddPart ((2 * b20Targets i) / 2) := by
    rw [oddPart]
    have hc : 0 < 2 * b20Targets i ∧ (2 * b20Targets i) % 2 = 0 := by omega
    simp [hc]
  have hdiv : (2 * b20Targets i) / 2 = b20Targets i := by omega
  have hstep2 : oddPart (b20Targets i) = b20Targets i := by
    rw [oddPart]
    have hc : ¬ (0 < b20Targets i ∧ b20Targets i % 2 = 0) := by omega
    simp [hc]
  rw [hstep1, hdiv, hstep2]

private theorem b20_farkas_ortho (j : Fin 18) :
    ∑ i : Fin 7, (b20Weights i : ℤ) *
      ((base3Feat18 (base3Digits (b20Targets i)) j : ℤ) -
        (base3Feat18 (base3Digits (b20Seeds i)) j : ℤ)) = 0 := by
  have hbool := b20_farkas_ortho_fast j
  have hcongr :
      (∑ i : Fin 7, (b20Weights i : ℤ) *
        ((base3Feat18 (base3Digits (b20Targets i)) j : ℤ) -
          (base3Feat18 (base3Digits (b20Seeds i)) j : ℤ))) =
      ∑ i : Fin 7, (b20Weights i : ℤ) *
        ((base3Feat18Fast22 (b20Targets i) j : ℤ) - (base3Feat18Fast22 (b20Seeds i) j : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hp := b20_seed_props i
    have hs_lt : b20Seeds i < 3 ^ 22 := lt_trans hp.2.2.2.1 hp.2.2.2.2.1
    have ht_lt : b20Targets i < 3 ^ 22 := hp.2.2.2.2.1
    rw [base3Feat18Fast22_eq ht_lt j, base3Feat18Fast22_eq hs_lt j]
  rw [hcongr]
  exact hbool

private lemma b20_weighted_diff_expand (w : ℝ) (g ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (a b : ℕ) :
    w * (base3IsingPot g ψ_lsb ψ_msb φ K b - base3IsingPot g ψ_lsb ψ_msb φ K a) =
      w * (g b - g a) +
        ∑ j : Fin 18, weightBasis18 ψ_lsb ψ_msb φ K j *
          (w * ((base3Feat18 (base3Digits b) j : ℝ) - (base3Feat18 (base3Digits a) j : ℝ))) := by
  rw [base3IsingPot_eq_sum_feat18 g ψ_lsb ψ_msb φ K b,
    base3IsingPot_eq_sum_feat18 g ψ_lsb ψ_msb φ K a]
  set fb : Fin 18 → ℝ := fun j => (base3Feat18 (base3Digits b) j : ℝ)
  set fa : Fin 18 → ℝ := fun j => (base3Feat18 (base3Digits a) j : ℝ)
  set W : Fin 18 → ℝ := weightBasis18 ψ_lsb ψ_msb φ K
  have hsum :
      (g b + ∑ j : Fin 18, fb j * W j) - (g a + ∑ j : Fin 18, fa j * W j) =
        (g b - g a) + ∑ j : Fin 18, (fb j - fa j) * W j := by
    have hsub :
        (∑ j : Fin 18, fb j * W j) - ∑ j : Fin 18, fa j * W j =
          ∑ j : Fin 18, (fb j - fa j) * W j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  rw [hsum, mul_add, Finset.mul_sum]
  refine congrArg (w * (g b - g a) + ·) (Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- **Barrier `B-20c` (`18`-Dimensional Radius-1 Base-3 De Bruijn Ising Farkas Barrier):**
    for **every** strictly monotone `g : ℕ → ℝ` and **every** choice of ternary digit, 2-gram,
    LSB, and MSB potentials `ψ_lsb ψ_msb φ : ℕ → ℝ`, `K : ℕ → ℕ → ℝ`, there exists an odd
    integer `n > 134,217,728` whose single Syracuse step strictly increases
    `base3IsingPot g ψ_lsb ψ_msb φ K`. -/
theorem no_one_step_base3_deBruijn_ising_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : StrictMono g)
    (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      base3IsingPot g ψ_lsb ψ_msb φ K n < base3IsingPot g ψ_lsb ψ_msb φ K (syracuseStep n) := by
  by_contra h_all
  push Not at h_all
  have h_seeds_le : ∀ i : Fin 7,
      base3IsingPot g ψ_lsb ψ_msb φ K (b20Targets i) -
        base3IsingPot g ψ_lsb ψ_msb φ K (b20Seeds i) ≤ 0 := by
    intro i
    have hp := b20_seed_props i
    have hle := h_all (b20Seeds i) hp.1 hp.2.1
    rw [hp.2.2.1] at hle
    linarith
  have h_weighted_nonpos :
      ∑ i : Fin 7, (b20Weights i : ℝ) *
        (base3IsingPot g ψ_lsb ψ_msb φ K (b20Targets i) -
          base3IsingPot g ψ_lsb ψ_msb φ K (b20Seeds i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have hw : (0 : ℝ) ≤ (b20Weights i : ℝ) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hw (h_seeds_le i)
  have h_expand :
      (∑ i : Fin 7, (b20Weights i : ℝ) *
        (base3IsingPot g ψ_lsb ψ_msb φ K (b20Targets i) -
          base3IsingPot g ψ_lsb ψ_msb φ K (b20Seeds i))) =
      (∑ i : Fin 7, (b20Weights i : ℝ) * (g (b20Targets i) - g (b20Seeds i))) +
      ∑ j : Fin 18, weightBasis18 ψ_lsb ψ_msb φ K j *
        (∑ i : Fin 7, (b20Weights i : ℝ) *
          ((base3Feat18 (base3Digits (b20Targets i)) j : ℝ) -
            (base3Feat18 (base3Digits (b20Seeds i)) j : ℝ))) := by
    rw [Finset.sum_congr rfl (fun i _ =>
        b20_weighted_diff_expand (b20Weights i : ℝ) g ψ_lsb ψ_msb φ K (b20Seeds i) (b20Targets i)),
      Finset.sum_add_distrib, Finset.sum_comm]
    refine congrArg ((∑ i : Fin 7, (b20Weights i : ℝ) * (g (b20Targets i) - g (b20Seeds i))) + ·)
      (Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm)
  have h_ortho_real : ∀ j : Fin 18,
      (∑ i : Fin 7, (b20Weights i : ℝ) *
        ((base3Feat18 (base3Digits (b20Targets i)) j : ℝ) -
          (base3Feat18 (base3Digits (b20Seeds i)) j : ℝ))) = 0 := by
    intro j
    exact_mod_cast b20_farkas_ortho j
  have h_g_pos :
      0 < ∑ i : Fin 7, (b20Weights i : ℝ) * (g (b20Targets i) - g (b20Seeds i)) := by
    have hlt : ∑ _i : Fin 7, (0 : ℝ) <
        ∑ i : Fin 7, (b20Weights i : ℝ) * (g (b20Targets i) - g (b20Seeds i)) := by
      apply Finset.sum_lt_sum
      · intro i _
        have hp := b20_seed_props i
        have hw : (0 : ℝ) ≤ (b20Weights i : ℝ) := by positivity
        have hdg : 0 ≤ g (b20Targets i) - g (b20Seeds i) := sub_nonneg.mpr (le_of_lt (hg hp.2.2.2.1))
        exact mul_nonneg hw hdg
      · refine ⟨0, Finset.mem_univ 0, ?_⟩
        have hp := b20_seed_props 0
        have hw : (0 : ℝ) < (b20Weights 0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2
        have hdg : 0 < g (b20Targets 0) - g (b20Seeds 0) := sub_pos.mpr (hg hp.2.2.2.1)
        exact mul_pos hw hdg
    simpa using hlt
  have h_feat_zero :
      (∑ j : Fin 18, weightBasis18 ψ_lsb ψ_msb φ K j *
        (∑ i : Fin 7, (b20Weights i : ℝ) *
          ((base3Feat18 (base3Digits (b20Targets i)) j : ℝ) -
            (base3Feat18 (base3Digits (b20Seeds i)) j : ℝ)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [h_ortho_real j, mul_zero]
  rw [h_feat_zero, add_zero] at h_expand
  linarith

end

end PerfectoidBridge
