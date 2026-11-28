import CollatzLean.Base6ChannelConservation
import PerfectoidBridge.TwoBodyControlBarrier
import Mathlib.Tactic

/-!
# Phase 57 (Frontier 1B): Base-6 Permutation & Radius-1 De Bruijn Ising Barriers (`B-16`)

Complements `CollatzLean.Base6ChannelConservation` with two universally quantified impossibility
barriers above `2^27`:

1. **Barrier `B-16a` — Permutation-Invariant Base-6 Anagram Wall (`no_symmetric_base6_lyapunov_above_threshold`):**
   Using the infinite family `base6AnagramSeed k := 2 * 6^(k + 3) - 113` (`k = M`), for **every**
   threshold `M : ℕ`, **every** `StrictMono g : ℕ → ℝ`, and **every** permutation-invariant
   functional `Φ : List ℕ → ℝ` (`l₁.Perm l₂ → Φ l₁ = Φ l₂`), `g(n) + Φ(base6Digits n)` fails to
   decrease at `n = base6AnagramSeed M > M`.
2. **Barrier `B-16b` — Full `54`-Dimensional Radius-1 Base-6 De Bruijn Ising Farkas Barrier
   (`no_one_step_base6_deBruijn_ising_lyapunov_above_134m`):**
   Even upgrading from symmetric digit counts to arbitrary 1-step potentials over ALL 54 radius-1
   local base-6 features:
   `base6IsingPot g ψ_lsb ψ_msb φ K n := g n + ψ_lsb d₀ + ψ_msb d_{L-1} + ∑ φ(d_i) + ∑ K(d_i, d_{i+1})`,
   an exact 31-seed, 28-bit positive integer Farkas dual ray above `2^27` (`∑ w_i · Δfeat_i = 0`,
   with all 31 transitions strictly rising `syracuseStep s_i > s_i`) proves `B-16b` against
   **every** `StrictMono g` and **every** `(ψ_lsb, ψ_msb, φ, K)`.
-/

namespace PerfectoidBridge

open scoped BigOperators
open CollatzLean

noncomputable section

/-- Adjacent pair decomposition of a digit list: `[d₀, d₁, d₂, ...] ↦ [(d₀, d₁), (d₁, d₂), ...]`. -/
def adjDigitPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: xs => (a, b) :: adjDigitPairs (b :: xs)
  | _ => []

private theorem adjDigitPairs_lt_six (ds : List ℕ) (h : ∀ d ∈ ds, d < 6) :
    ∀ p ∈ adjDigitPairs ds, p.1 < 6 ∧ p.2 < 6 := by
  induction ds with
  | nil => intro p hp; simp [adjDigitPairs] at hp
  | cons a rest ih =>
    cases rest with
    | nil => intro p hp; simp [adjDigitPairs] at hp
    | cons b xs =>
      intro p hp
      simp only [adjDigitPairs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨h a (by simp), h b (by simp)⟩
      · exact ih (fun d hd => h d (by simp [hd])) p hp

/-- **Exact `54`-Dimensional Base-6 De Bruijn Feature Vector:**
    - `0..5`: 6 digit counts (`φ(d)`)
    - `6..41`: 36 adjacent 2-gram transition counts (`K(d_i, d_{i+1})`)
    - `42..47`: 6 LSB boundary indicators (`ψ_lsb(d₀)`)
    - `48..53`: 6 MSB boundary indicators (`ψ_msb(d_{L-1})`). -/
def base6Feat54 (ds : List ℕ) (j : Fin 54) : ℕ :=
  if j.1 < 6 then ds.count j.1
  else if j.1 < 42 then
    let idx := j.1 - 6
    (adjDigitPairs ds).count (idx / 6, idx % 6)
  else if j.1 < 48 then
    if ds.head? = some (j.1 - 42) then 1 else 0
  else
    if ds.getLast? = some (j.1 - 48) then 1 else 0

/-- Arbitrary `54`-feature radius-1 Base-6 De Bruijn Ising potential over `ℝ`. -/
def base6IsingPot (g : ℕ → ℝ) (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  let ds := base6Digits n
  g n +
    (ds.head?.map ψ_lsb).getD 0 +
    (ds.getLast?.map ψ_msb).getD 0 +
    (ds.map φ).sum +
    ((adjDigitPairs ds).map (fun p => K p.1 p.2)).sum

private def weightBasis54 (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (j : Fin 54) : ℝ :=
  if j.1 < 6 then φ j.1
  else if j.1 < 42 then
    let idx := j.1 - 6
    K (idx / 6) (idx % 6)
  else if j.1 < 48 then ψ_lsb (j.1 - 42)
  else ψ_msb (j.1 - 48)

private theorem sum_map_eq_count6 (φ : ℕ → ℝ) (ds : List ℕ) (h6 : ∀ d ∈ ds, d < 6) :
    (ds.map φ).sum = ∑ d ∈ Finset.range 6, (ds.count d : ℝ) * φ d := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha : a < 6 := h6 a (by simp)
    have hrest : ∀ d ∈ ds, d < 6 := fun d hd => h6 d (by simp [hd])
    rw [List.map_cons, List.sum_cons, ih hrest]
    have hsplit : ∀ k ∈ Finset.range 6,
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
    have hdelta : (∑ k ∈ Finset.range 6, if k = a then φ a else 0) = φ a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr ha))
    rw [hdelta]
    ring

private theorem sum_map_eq_pair36 (K : ℕ → ℕ → ℝ) (ps : List (ℕ × ℕ))
    (h6 : ∀ p ∈ ps, p.1 < 6 ∧ p.2 < 6) :
    (ps.map (fun p => K p.1 p.2)).sum =
      ∑ idx ∈ Finset.range 36, (ps.count (idx / 6, idx % 6) : ℝ) * K (idx / 6) (idx % 6) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : p.1 < 6 ∧ p.2 < 6 := h6 p (by simp)
    have hrest : ∀ q ∈ ps, q.1 < 6 ∧ q.2 < 6 := fun q hq => h6 q (by simp [hq])
    rw [List.map_cons, List.sum_cons, ih hrest]
    let p_idx := p.1 * 6 + p.2
    have hp_idx : p_idx < 36 := by dsimp [p_idx]; omega
    have hsplit : ∀ idx ∈ Finset.range 36,
        (((p :: ps).count (idx / 6, idx % 6) : ℕ) : ℝ) * K (idx / 6) (idx % 6) =
          (ps.count (idx / 6, idx % 6) : ℝ) * K (idx / 6) (idx % 6) +
            (if idx = p_idx then K p.1 p.2 else 0) := by
      intro idx _
      have hc : ((p :: ps).count (idx / 6, idx % 6) : ℝ) =
          (ps.count (idx / 6, idx % 6) : ℝ) + (if idx = p_idx then 1 else 0) := by
        rw [List.count_cons]
        by_cases hcond : idx = p_idx
        · subst hcond
          have hd1 : p_idx / 6 = p.1 := by dsimp [p_idx]; omega
          have hd2 : p_idx % 6 = p.2 := by dsimp [p_idx]; omega
          have heq : (p == (p_idx / 6, p_idx % 6)) = true := by simp [hd1, hd2]
          simp [heq]
        · have hne_pair : p ≠ (idx / 6, idx % 6) := by
            intro heq
            have h1 : idx / 6 = p.1 := congrArg Prod.fst heq.symm
            have h2 : idx % 6 = p.2 := congrArg Prod.snd heq.symm
            have hidx : idx = p_idx := by dsimp [p_idx]; omega
            exact hcond hidx
          have hbeq : (p == (idx / 6, idx % 6)) = false := beq_false_of_ne hne_pair
          simp [hbeq, hcond]
      rw [hc]
      by_cases hcond : idx = p_idx
      · subst hcond
        have hd1 : p_idx / 6 = p.1 := by dsimp [p_idx]; omega
        have hd2 : p_idx % 6 = p.2 := by dsimp [p_idx]; omega
        simp [hd1, hd2]; ring
      · simp [hcond]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdelta : (∑ idx ∈ Finset.range 36, if idx = p_idx then K p.1 p.2 else 0) = K p.1 p.2 := by
      rw [Finset.sum_eq_single p_idx]
      · simp
      · intro idx _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hp_idx))
    rw [hdelta]
    ring

private theorem option_map_getD_eq_sum6 (f : ℕ → ℝ) (o : Option ℕ) (ho : ∀ d, o = some d → d < 6) :
    (o.map f).getD 0 = ∑ d ∈ Finset.range 6, (if o = some d then (1 : ℝ) else 0) * f d := by
  cases o with
  | none => simp
  | some d0 =>
    have hd0 : d0 < 6 := ho d0 rfl
    simp only [Option.map_some, Option.getD_some]
    rw [Finset.sum_eq_single d0]
    · simp
    · intro d _ hne
      have hne' : some d0 ≠ some d := fun h => hne (Option.some.inj h).symm
      simp [hne']
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hd0))

private lemma list_head?_mem {xs : List ℕ} {d : ℕ} (h : xs.head? = some d) : d ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

private theorem base6IsingPot_eq_sum_feat54 (g : ℕ → ℝ) (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (n : ℕ) :
    base6IsingPot g ψ_lsb ψ_msb φ K n =
      g n + ∑ j : Fin 54, (base6Feat54 (base6Digits n) j : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K j := by
  dsimp only [base6IsingPot]
  set ds := base6Digits n
  have h6 : ∀ d ∈ ds, d < 6 := base6Digits_lt_six n
  have hp6 : ∀ p ∈ adjDigitPairs ds, p.1 < 6 ∧ p.2 < 6 := adjDigitPairs_lt_six ds h6
  have hhead6 : ∀ d, ds.head? = some d → d < 6 := fun d hd => h6 d (list_head?_mem hd)
  have hlast6 : ∀ d, ds.getLast? = some d → d < 6 := by
    intro d hd
    exact h6 d (List.mem_of_mem_getLast? hd)
  rw [sum_map_eq_count6 φ ds h6, sum_map_eq_pair36 K (adjDigitPairs ds) hp6,
    option_map_getD_eq_sum6 ψ_lsb ds.head? hhead6,
    option_map_getD_eq_sum6 ψ_msb ds.getLast? hlast6]
  have hcast :
      (∑ j : Fin 54, (base6Feat54 ds j : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K j) =
        ∑ x ∈ Finset.range 54, if hx : x < 54 then
          (base6Feat54 ds ⟨x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0 := by
    symm
    refine Finset.sum_bij (fun x hx => ⟨x, Finset.mem_range.mp hx⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.1, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩)
      (fun x hx => by simp [Finset.mem_range.mp hx])
  have hsplit54 :
      (∑ x ∈ Finset.range 54, if hx : x < 54 then
        (base6Feat54 ds ⟨x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0) =
      (∑ x ∈ Finset.range 6, if hx : x < 54 then
        (base6Feat54 ds ⟨x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0) +
      (∑ x ∈ Finset.range 36, if hx : 6 + x < 54 then
        (base6Feat54 ds ⟨6 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨6 + x, hx⟩ else 0) +
      (∑ x ∈ Finset.range 6, if hx : 42 + x < 54 then
        (base6Feat54 ds ⟨42 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨42 + x, hx⟩ else 0) +
      (∑ x ∈ Finset.range 6, if hx : 48 + x < 54 then
        (base6Feat54 ds ⟨48 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨48 + x, hx⟩ else 0) := by
    have s1 := Finset.sum_range_add
      (fun x => if hx : x < 54 then (base6Feat54 ds ⟨x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0)
      6 48
    have s2 := Finset.sum_range_add
      (fun x => if hx : 6 + x < 54 then (base6Feat54 ds ⟨6 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨6 + x, hx⟩ else 0)
      36 12
    have s3 := Finset.sum_range_add
      (fun x => if hx : 42 + x < 54 then (base6Feat54 ds ⟨42 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨42 + x, hx⟩ else 0)
      6 6
    simp only [show 6 + 48 = 54 by rfl, show 36 + 12 = 48 by rfl, show 6 + 6 = 12 by rfl] at s1 s2 s3
    rw [s1, s2]
    have h42 : ∀ x, (if hx : 6 + (36 + x) < 54 then
        (base6Feat54 ds ⟨6 + (36 + x), hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨6 + (36 + x), hx⟩ else 0) =
        (if hx : 42 + x < 54 then
        (base6Feat54 ds ⟨42 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨42 + x, hx⟩ else 0) := by
      intro x; simp only [show 6 + (36 + x) = 42 + x by omega]
    have h48 : ∀ x, (if hx : 42 + (6 + x) < 54 then
        (base6Feat54 ds ⟨42 + (6 + x), hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨42 + (6 + x), hx⟩ else 0) =
        (if hx : 48 + x < 54 then
        (base6Feat54 ds ⟨48 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨48 + x, hx⟩ else 0) := by
      intro x; simp only [show 42 + (6 + x) = 48 + x by omega]
    rw [Finset.sum_congr rfl (fun x _ => h42 x), s3, Finset.sum_congr rfl (fun x _ => h48 x)]
    ring
  rw [hcast, hsplit54]
  have f1 : (∑ d ∈ Finset.range 6, (ds.count d : ℝ) * φ d) =
      ∑ x ∈ Finset.range 6, if hx : x < 54 then
        (base6Feat54 ds ⟨x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx6 : x < 6 := Finset.mem_range.mp hx
    have hx54 : x < 54 := by omega
    simp [hx54, base6Feat54, weightBasis54, hx6]
  have f2 : (∑ idx ∈ Finset.range 36, ((adjDigitPairs ds).count (idx / 6, idx % 6) : ℝ) * K (idx / 6) (idx % 6)) =
      ∑ x ∈ Finset.range 36, if hx : 6 + x < 54 then
        (base6Feat54 ds ⟨6 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨6 + x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx36 : x < 36 := Finset.mem_range.mp hx
    have hx54 : 6 + x < 54 := by omega
    have hnot6 : ¬ (6 + x < 6) := by omega
    have hlt42 : 6 + x < 42 := by omega
    simp [hx54, base6Feat54, weightBasis54, hnot6, hlt42]
  have f3 : (∑ d ∈ Finset.range 6, (if ds.head? = some d then (1 : ℝ) else 0) * ψ_lsb d) =
      ∑ x ∈ Finset.range 6, if hx : 42 + x < 54 then
        (base6Feat54 ds ⟨42 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨42 + x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx6 : x < 6 := Finset.mem_range.mp hx
    have hx54 : 42 + x < 54 := by omega
    have hnot6 : ¬ (42 + x < 6) := by omega
    have hnot42 : ¬ (42 + x < 42) := by omega
    have hlt48 : 42 + x < 48 := by omega
    simp [hx54, base6Feat54, weightBasis54, hnot6, hnot42, hlt48]
  have f4 : (∑ d ∈ Finset.range 6, (if ds.getLast? = some d then (1 : ℝ) else 0) * ψ_msb d) =
      ∑ x ∈ Finset.range 6, if hx : 48 + x < 54 then
        (base6Feat54 ds ⟨48 + x, hx⟩ : ℝ) * weightBasis54 ψ_lsb ψ_msb φ K ⟨48 + x, hx⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx6 : x < 6 := Finset.mem_range.mp hx
    have hx54 : 48 + x < 54 := by omega
    have hnot6 : ¬ (48 + x < 6) := by omega
    have hnot42 : ¬ (48 + x < 42) := by omega
    have hnot48 : ¬ (48 + x < 48) := by omega
    simp [hx54, base6Feat54, weightBasis54, hnot6, hnot42, hnot48]
  rw [← f1, ← f2, ← f3, ← f4]
  ring

/-! ### 1. Barrier `B-16a`: Universal Permutation-Invariant Base-6 Anagram Wall -/

/-- **Barrier `B-16a` (Permutation-Invariant Base-6 Anagram Wall):**
    for **every** threshold `M : ℕ`, **every** strictly monotone `g : ℕ → ℝ`, and **every**
    permutation-invariant functional `Φ : List ℕ → ℝ` (`l₁.Perm l₂ → Φ l₁ = Φ l₂`),
    there exists an odd integer `n > M` (namely `base6AnagramSeed M`) whose single Syracuse step
    strictly increases `g n + Φ (base6Digits n)`. -/
theorem no_symmetric_base6_lyapunov_above_threshold (M : ℕ) (g : ℕ → ℝ) (hg : StrictMono g)
    (Φ : List ℕ → ℝ) (hperm : ∀ l₁ l₂ : List ℕ, l₁.Perm l₂ → Φ l₁ = Φ l₂) :
    ∃ n : ℕ, M < n ∧ n % 2 = 1 ∧
      g n + Φ (base6Digits n) < g (syracuseStep n) + Φ (base6Digits (syracuseStep n)) := by
  let n := base6AnagramSeed M
  have hgt : M < n := lt_base6AnagramSeed M
  have hodd : n % 2 = 1 := base6AnagramSeed_odd M
  have hrise : n < syracuseStep n := base6AnagramSeed_lt_syracuse M
  have hperm_digits : (base6Digits (syracuseStep n)).Perm (base6Digits n) :=
    List.perm_iff_count.mpr (fun d => base6AnagramSeed_digit_count_eq M d)
  have hphi : Φ (base6Digits (syracuseStep n)) = Φ (base6Digits n) :=
    hperm _ _ hperm_digits
  have hg_lt : g n < g (syracuseStep n) := hg hrise
  refine ⟨n, hgt, hodd, ?_⟩
  linarith

/-- Explicit Non-Vacuity Witness for `B-16a`: `base6AnagramSeed 8 = 725,593,999 > 2^27` jumps to
    `1,088,390,999` with an identical multiset of base-6 digits. -/
example : 134217728 < base6AnagramSeed 8 ∧ base6AnagramSeed 8 % 2 = 1 ∧
    syracuseStep (base6AnagramSeed 8) = 1088390999 ∧
    (base6Digits (syracuseStep (base6AnagramSeed 8))).Perm (base6Digits (base6AnagramSeed 8)) := by
  refine ⟨base6AnagramSeed_eight_gt_134m, base6AnagramSeed_odd 8, ?_,
    List.perm_iff_count.mpr (fun d => base6AnagramSeed_digit_count_eq 8 d)⟩
  rw [syracuseStep_base6AnagramSeed 8]

/-! ### 2. Barrier `B-16b`: Exact 31-Seed `54`-Dim Base-6 De Bruijn Ising Farkas Certificate -/

private def b16Seeds : Fin 31 → ℕ :=
  ![383722127, 470147015, 2210554775, 2216946551, 2221423859, 2283403463,
    2290405703, 2387546471, 2411281415, 2415524867, 2453579255, 2504283419,
    2521911791, 2581254779, 2594858783, 2667998087, 2687611967, 2692672871,
    2693216411, 2695261151, 2706035219, 2717158403, 2743628639, 2750198507,
    2759807963, 2843224271, 2853237395, 2858237435, 2867313011, 2871900443,
    2884109783]

private def b16Targets : Fin 31 → ℕ :=
  ![575583191, 705220523, 3315832163, 3325419827, 3332135789, 3425105195,
    3435608555, 3581319707, 3616922123, 3623287301, 3680368883, 3756425129,
    3782867687, 3871882169, 3892288175, 4001997131, 4031417951, 4039009307,
    4039824617, 4042891727, 4059052829, 4075737605, 4115442959, 4125297761,
    4139711945, 4264836407, 4279856093, 4287356153, 4300969517, 4307850665,
    4326164675]

private def b16Weights : Fin 31 → ℕ :=
  ![8729216, 4768502, 2144181, 2804094, 22575957, 79901007,
    27279595, 11083787, 8188501, 18680073, 16060676, 7591599,
    85927488, 17534667, 2385349, 32185599, 10003746, 38241107,
    137108687, 17682200, 54214396, 42415645, 17691732, 57484276,
    1897102, 72190035, 55672077, 33162763, 24983797, 97996883,
    14618414]

private def base6Feat54Fast16 (n : ℕ) (j : Fin 54) : ℕ :=
  base6Feat54 (base6DigitsFuel 16 n) j

private theorem base6Feat54Fast16_eq {n : ℕ} (hn : n < 6 ^ 16) (j : Fin 54) :
    base6Feat54Fast16 n j = base6Feat54 (base6Digits n) j := by
  simp only [base6Feat54Fast16, base6DigitsFuel_eq_base6Digits 16 n hn]

private def featVec54Fast16 (n : ℕ) : List ℕ :=
  let ds := base6DigitsFuel 16 n
  let ps := adjDigitPairs ds
  let hd := ds.head?
  let lst := ds.getLast?
  (List.range 6).map ds.count ++
    ((List.range 36).map (fun idx => ps.count (idx / 6, idx % 6)) ++
      ((List.range 6).map (fun d => if hd = some d then 1 else 0) ++
        (List.range 6).map (fun d => if lst = some d then 1 else 0)))

private def nthNat : List ℕ → ℕ → ℕ
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k
  | [], _ => 0

private def nthInt : List ℤ → ℕ → ℤ
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthInt xs k
  | [], _ => 0

private theorem nthNat_append (xs ys : List ℕ) :
    ∀ j : ℕ, nthNat (xs ++ ys) j = if j < xs.length then nthNat xs j else nthNat ys (j - xs.length) := by
  induction xs with
  | nil => intro j; simp [nthNat]
  | cons x xs ih =>
    intro j
    cases j with
    | zero => simp [nthNat]
    | succ j =>
      simp only [List.cons_append, List.length_cons, nthNat]
      rw [ih j]
      have hlt : (j + 1 < xs.length + 1) ↔ (j < xs.length) := by omega
      have hsub : j + 1 - (xs.length + 1) = j - xs.length := by omega
      simp [hlt, hsub]

private theorem nthNat_map_range {n : ℕ} (f : ℕ → ℕ) :
    ∀ j : ℕ, j < n → nthNat ((List.range n).map f) j = f j := by
  have haux : ∀ (xs : List ℕ) (k : ℕ), k < xs.length → nthNat (xs.map f) k = f (nthNat xs k) := by
    intro xs k hk
    induction xs generalizing k with
    | nil => simp at hk
    | cons x xs ih =>
      cases k with
      | zero => simp [nthNat]
      | succ k => exact ih k (by simp at hk; omega)
  have hrange : ∀ m k : ℕ, k < m → nthNat (List.range m) k = k := by
    intro m k hk
    induction m generalizing k with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, nthNat_append]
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

private theorem featVec54Fast16_length (n : ℕ) : (featVec54Fast16 n).length = 54 := by
  simp [featVec54Fast16]

private theorem featVec54Fast16_nth (n j : ℕ) (hj : j < 54) :
    nthNat (featVec54Fast16 n) j = base6Feat54Fast16 n ⟨j, hj⟩ := by
  dsimp only [featVec54Fast16, base6Feat54Fast16, base6Feat54]
  rw [nthNat_append, List.length_map, List.length_range]
  by_cases h1 : j < 6
  · simp only [h1, ite_true]
    rw [nthNat_map_range _ j h1]
  · simp only [h1, ite_false]
    rw [nthNat_append, List.length_map, List.length_range]
    by_cases h2 : j < 42
    · have hj2 : j - 6 < 36 := by omega
      simp only [hj2, ite_true]
      rw [nthNat_map_range _ (j - 6) hj2]
      simp [h1, h2]
    · have hge2 : ¬ (j - 6 < 36) := by omega
      simp only [hge2, ite_false]
      rw [nthNat_append, List.length_map, List.length_range]
      have hsub2 : j - 6 - 36 = j - 42 := by omega
      rw [hsub2]
      by_cases h3 : j < 48
      · have hj3 : j - 42 < 6 := by omega
        simp only [hj3, ite_true]
        rw [nthNat_map_range _ (j - 42) hj3]
        simp [h1, h2, h3]
      · have hge3 : ¬ (j - 42 < 6) := by omega
        have hj4 : j - 42 - 6 < 6 := by omega
        have hsub3 : j - 42 - 6 = j - 48 := by omega
        simp only [hge3, ite_false]
        rw [hsub3, nthNat_map_range _ (j - 48) (by omega)]
        simp [h1, h2, h3]

private theorem nthInt_replicate_zero : ∀ m j : ℕ, nthInt (List.replicate m 0) j = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, j + 1 => nthInt_replicate_zero m j

private def addScaledVec (w : ℤ) : List ℕ → List ℕ → List ℤ → List ℤ
  | t :: ts, s :: ss, a :: acc => (a + w * ((t : ℤ) - (s : ℤ))) :: addScaledVec w ts ss acc
  | _, _, acc => acc

private theorem addScaledVec_length (w : ℤ) :
    ∀ ts ss acc, ts.length = acc.length → ss.length = acc.length →
      (addScaledVec w ts ss acc).length = acc.length
  | [], _, [], _, _ => rfl
  | _ :: ts, _ :: ss, _ :: acc, h1, h2 => by
    simp only [addScaledVec, List.length_cons] at h1 h2 ⊢
    exact congrArg Nat.succ (addScaledVec_length w ts ss acc (by omega) (by omega))
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, _, [], h1, _ => by simp at h1

private theorem addScaledVec_nth (w : ℤ) :
    ∀ ts ss acc, ts.length = acc.length → ss.length = acc.length →
      ∀ j : ℕ, j < acc.length →
        nthInt (addScaledVec w ts ss acc) j =
          nthInt acc j + w * ((nthNat ts j : ℤ) - (nthNat ss j : ℤ))
  | t :: ts, s :: ss, a :: acc, h1, h2, 0, hj => by simp [addScaledVec, nthInt, nthNat]
  | t :: ts, s :: ss, a :: acc, h1, h2, j + 1, hj => by
    simp only [addScaledVec, nthInt, nthNat]
    exact addScaledVec_nth w ts ss acc (by simp at h1; omega) (by simp at h2; omega) j
      (by simp at hj; omega)
  | [], _, _ :: _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2, _, _ => by simp at h2
  | _, _, [], _, _, j, hj => by simp at hj

private def b16StepVec (acc : List ℤ) (i : Fin 31) : List ℤ :=
  addScaledVec (b16Weights i : ℤ) (featVec54Fast16 (b16Targets i)) (featVec54Fast16 (b16Seeds i)) acc

private def b16FarkasTotals : List ℤ :=
  (List.finRange 31).foldl b16StepVec (List.replicate 54 0)

private theorem b16FarkasTotals_zero : b16FarkasTotals = List.replicate 54 0 := by
  decide

private theorem foldl_b16StepVec_length (xs : List (Fin 31)) (init : List ℤ)
    (hinit : init.length = 54) : (xs.foldl b16StepVec init).length = 54 := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons i xs ih =>
    apply ih
    dsimp [b16StepVec]
    rw [addScaledVec_length _ _ _ _ (by rw [featVec54Fast16_length, hinit])
      (by rw [featVec54Fast16_length, hinit])]
    exact hinit

private theorem foldl_b16StepVec_nth (xs : List (Fin 31)) (init : List ℤ)
    (hinit : init.length = 54) (j : ℕ) (hj : j < 54) :
    nthInt (xs.foldl b16StepVec init) j =
      nthInt init j +
        (xs.map (fun i => (b16Weights i : ℤ) *
          ((base6Feat54Fast16 (b16Targets i) ⟨j, hj⟩ : ℤ) -
            (base6Feat54Fast16 (b16Seeds i) ⟨j, hj⟩ : ℤ)))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons i xs ih =>
    have hstep_len : (b16StepVec init i).length = 54 := by
      dsimp [b16StepVec]
      rw [addScaledVec_length _ _ _ _ (by rw [featVec54Fast16_length, hinit])
        (by rw [featVec54Fast16_length, hinit])]
      exact hinit
    rw [List.foldl_cons, ih (b16StepVec init i) hstep_len]
    dsimp only [b16StepVec]
    rw [addScaledVec_nth _ _ _ _ (by rw [featVec54Fast16_length, hinit])
      (by rw [featVec54Fast16_length, hinit]) j (by rw [hinit]; exact hj),
      featVec54Fast16_nth _ j hj, featVec54Fast16_nth _ j hj]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem b16_seeds_check :
    ∀ i : Fin 31,
      134217728 < b16Seeds i ∧ b16Seeds i % 2 = 1 ∧
        3 * b16Seeds i + 1 = 2 * b16Targets i ∧ b16Targets i % 2 = 1 ∧
        b16Seeds i < b16Targets i ∧ b16Targets i < 6 ^ 16 ∧ 0 < b16Weights i := by
  decide

private theorem b16_farkas_ortho_fast :
    ∀ j : Fin 54,
      ∑ i : Fin 31, (b16Weights i : ℤ) *
        ((base6Feat54Fast16 (b16Targets i) j : ℤ) - (base6Feat54Fast16 (b16Seeds i) j : ℤ)) = 0 := by
  intro j
  have hsum_list :
      (∑ i : Fin 31, (b16Weights i : ℤ) *
        ((base6Feat54Fast16 (b16Targets i) j : ℤ) - (base6Feat54Fast16 (b16Seeds i) j : ℤ))) =
      ((List.finRange 31).map (fun i => (b16Weights i : ℤ) *
        ((base6Feat54Fast16 (b16Targets i) j : ℤ) -
          (base6Feat54Fast16 (b16Seeds i) j : ℤ)))).sum := by
    rw [← Fin.sum_univ_def]
  have hget := foldl_b16StepVec_nth (List.finRange 31) (List.replicate 54 0)
    (by simp) j.1 j.isLt
  have hfin : (⟨j.1, j.isLt⟩ : Fin 54) = j := Fin.eta j j.isLt
  change nthInt b16FarkasTotals j.1 =
    nthInt (List.replicate 54 (0 : ℤ)) j.1 +
      ((List.finRange 31).map (fun i => (b16Weights i : ℤ) *
        ((base6Feat54Fast16 (b16Targets i) ⟨j.1, j.isLt⟩ : ℤ) -
          (base6Feat54Fast16 (b16Seeds i) ⟨j.1, j.isLt⟩ : ℤ)))).sum at hget
  rw [b16FarkasTotals_zero, nthInt_replicate_zero, zero_add, hfin] at hget
  rw [hsum_list, ← hget]

private theorem b16_seed_props (i : Fin 31) :
    134217728 < b16Seeds i ∧ b16Seeds i % 2 = 1 ∧
      syracuseStep (b16Seeds i) = b16Targets i ∧
      b16Seeds i < b16Targets i ∧ b16Targets i < 6 ^ 16 ∧ 0 < b16Weights i := by
  have h := b16_seeds_check i
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  unfold syracuseStep
  rw [h.2.2.1]
  have hodd := h.2.2.2.1
  have hstep1 : oddPart (2 * b16Targets i) = oddPart ((2 * b16Targets i) / 2) := by
    rw [oddPart]
    have hc : 0 < 2 * b16Targets i ∧ (2 * b16Targets i) % 2 = 0 := by omega
    simp [hc]
  have hdiv : (2 * b16Targets i) / 2 = b16Targets i := by omega
  have hstep2 : oddPart (b16Targets i) = b16Targets i := by
    rw [oddPart]
    have hc : ¬ (0 < b16Targets i ∧ b16Targets i % 2 = 0) := by omega
    simp [hc]
  rw [hstep1, hdiv, hstep2]

private theorem b16_farkas_ortho (j : Fin 54) :
    ∑ i : Fin 31, (b16Weights i : ℤ) *
      ((base6Feat54 (base6Digits (b16Targets i)) j : ℤ) -
        (base6Feat54 (base6Digits (b16Seeds i)) j : ℤ)) = 0 := by
  have hbool := b16_farkas_ortho_fast j
  have hcongr :
      (∑ i : Fin 31, (b16Weights i : ℤ) *
        ((base6Feat54 (base6Digits (b16Targets i)) j : ℤ) -
          (base6Feat54 (base6Digits (b16Seeds i)) j : ℤ))) =
      ∑ i : Fin 31, (b16Weights i : ℤ) *
        ((base6Feat54Fast16 (b16Targets i) j : ℤ) - (base6Feat54Fast16 (b16Seeds i) j : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hp := b16_seed_props i
    have hs_lt : b16Seeds i < 6 ^ 16 := lt_trans hp.2.2.2.1 hp.2.2.2.2.1
    have ht_lt : b16Targets i < 6 ^ 16 := hp.2.2.2.2.1
    rw [base6Feat54Fast16_eq ht_lt j, base6Feat54Fast16_eq hs_lt j]
  rw [hcongr]
  exact hbool

private lemma b16_weighted_diff_expand (w : ℝ) (g ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (a b : ℕ) :
    w * (base6IsingPot g ψ_lsb ψ_msb φ K b - base6IsingPot g ψ_lsb ψ_msb φ K a) =
      w * (g b - g a) +
        ∑ j : Fin 54, weightBasis54 ψ_lsb ψ_msb φ K j *
          (w * ((base6Feat54 (base6Digits b) j : ℝ) - (base6Feat54 (base6Digits a) j : ℝ))) := by
  rw [base6IsingPot_eq_sum_feat54 g ψ_lsb ψ_msb φ K b,
    base6IsingPot_eq_sum_feat54 g ψ_lsb ψ_msb φ K a]
  set fb : Fin 54 → ℝ := fun j => (base6Feat54 (base6Digits b) j : ℝ)
  set fa : Fin 54 → ℝ := fun j => (base6Feat54 (base6Digits a) j : ℝ)
  set W : Fin 54 → ℝ := weightBasis54 ψ_lsb ψ_msb φ K
  have hsum :
      (g b + ∑ j : Fin 54, fb j * W j) - (g a + ∑ j : Fin 54, fa j * W j) =
        (g b - g a) + ∑ j : Fin 54, (fb j - fa j) * W j := by
    have hsub :
        (∑ j : Fin 54, fb j * W j) - ∑ j : Fin 54, fa j * W j =
          ∑ j : Fin 54, (fb j - fa j) * W j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  rw [hsum, mul_add, Finset.mul_sum]
  refine congrArg (w * (g b - g a) + ·) (Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- **Barrier `B-16b` (`54`-Dimensional Radius-1 Base-6 De Bruijn Ising Farkas Barrier):**
    for **every** strictly monotone `g : ℕ → ℝ` and **every** choice of digit, 2-gram, LSB, and
    MSB potentials `ψ_lsb ψ_msb φ : ℕ → ℝ`, `K : ℕ → ℕ → ℝ`, there exists an odd integer
    `n > 134,217,728` whose single Syracuse step strictly increases `base6IsingPot g ψ_lsb ψ_msb φ K`. -/
theorem no_one_step_base6_deBruijn_ising_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : StrictMono g)
    (ψ_lsb ψ_msb φ : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      base6IsingPot g ψ_lsb ψ_msb φ K n < base6IsingPot g ψ_lsb ψ_msb φ K (syracuseStep n) := by
  by_contra h_all
  push Not at h_all
  have h_seeds_le : ∀ i : Fin 31,
      base6IsingPot g ψ_lsb ψ_msb φ K (b16Targets i) -
        base6IsingPot g ψ_lsb ψ_msb φ K (b16Seeds i) ≤ 0 := by
    intro i
    have hp := b16_seed_props i
    have hle := h_all (b16Seeds i) hp.1 hp.2.1
    rw [hp.2.2.1] at hle
    linarith
  have h_weighted_nonpos :
      ∑ i : Fin 31, (b16Weights i : ℝ) *
        (base6IsingPot g ψ_lsb ψ_msb φ K (b16Targets i) -
          base6IsingPot g ψ_lsb ψ_msb φ K (b16Seeds i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have hw : (0 : ℝ) ≤ (b16Weights i : ℝ) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hw (h_seeds_le i)
  have h_expand :
      (∑ i : Fin 31, (b16Weights i : ℝ) *
        (base6IsingPot g ψ_lsb ψ_msb φ K (b16Targets i) -
          base6IsingPot g ψ_lsb ψ_msb φ K (b16Seeds i))) =
      (∑ i : Fin 31, (b16Weights i : ℝ) * (g (b16Targets i) - g (b16Seeds i))) +
      ∑ j : Fin 54, weightBasis54 ψ_lsb ψ_msb φ K j *
        (∑ i : Fin 31, (b16Weights i : ℝ) *
          ((base6Feat54 (base6Digits (b16Targets i)) j : ℝ) -
            (base6Feat54 (base6Digits (b16Seeds i)) j : ℝ))) := by
    rw [Finset.sum_congr rfl (fun i _ =>
        b16_weighted_diff_expand (b16Weights i : ℝ) g ψ_lsb ψ_msb φ K (b16Seeds i) (b16Targets i)),
      Finset.sum_add_distrib, Finset.sum_comm]
    refine congrArg ((∑ i : Fin 31, (b16Weights i : ℝ) * (g (b16Targets i) - g (b16Seeds i))) + ·)
      (Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm)
  have h_ortho_real : ∀ j : Fin 54,
      (∑ i : Fin 31, (b16Weights i : ℝ) *
        ((base6Feat54 (base6Digits (b16Targets i)) j : ℝ) -
          (base6Feat54 (base6Digits (b16Seeds i)) j : ℝ))) = 0 := by
    intro j
    exact_mod_cast b16_farkas_ortho j
  have h_g_pos :
      0 < ∑ i : Fin 31, (b16Weights i : ℝ) * (g (b16Targets i) - g (b16Seeds i)) := by
    have hlt : ∑ _i : Fin 31, (0 : ℝ) <
        ∑ i : Fin 31, (b16Weights i : ℝ) * (g (b16Targets i) - g (b16Seeds i)) := by
      apply Finset.sum_lt_sum
      · intro i _
        have hp := b16_seed_props i
        have hw : (0 : ℝ) ≤ (b16Weights i : ℝ) := by positivity
        have hdg : 0 ≤ g (b16Targets i) - g (b16Seeds i) := sub_nonneg.mpr (le_of_lt (hg hp.2.2.2.1))
        exact mul_nonneg hw hdg
      · refine ⟨0, Finset.mem_univ 0, ?_⟩
        have hp := b16_seed_props 0
        have hw : (0 : ℝ) < (b16Weights 0 : ℝ) := by exact_mod_cast hp.2.2.2.2.2
        have hdg : 0 < g (b16Targets 0) - g (b16Seeds 0) := sub_pos.mpr (hg hp.2.2.2.1)
        exact mul_pos hw hdg
    simpa using hlt
  rw [h_expand] at h_weighted_nonpos
  simp only [h_ortho_real, mul_zero, Finset.sum_const_zero, add_zero] at h_weighted_nonpos
  linarith

/-- Explicit Non-Vacuity Witness for `B-16b`: `(b16Seeds 0, b16Targets 0)` = `(383722127, 575583191)`. -/
example : 134217728 < b16Seeds 0 ∧ b16Seeds 0 % 2 = 1 ∧
    syracuseStep (b16Seeds 0) = b16Targets 0 ∧ b16Seeds 0 < b16Targets 0 := by
  have hp := b16_seed_props 0
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

end

end PerfectoidBridge
