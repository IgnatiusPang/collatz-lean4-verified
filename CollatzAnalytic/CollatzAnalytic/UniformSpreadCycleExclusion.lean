import Mathlib.Tactic
import CollatzLean.ChristoffelCycles
import CollatzAnalytic.NoChristoffelCycles

/-!
# Uniform spread cycle exclusion (Phase 67, Track 1)

A positive cycle of the shortcut map `T x = x / 2 | (3 x + 1) / 2` whose elements all lie in
`[m, M]` with `M ≤ 3 * m` is the trivial cycle `{1, 2}`.  The statement is uniform in the period
`S`, hence in the number of circuits: every nontrivial cycle has `x_max > 3 * x_min`.

Proof outline (all on an abstract periodic orbit `f : ℕ → ℕ`, `SpreadOrbit`):

1. threshold parity: `f k` is odd iff `f k < 2 * m` (`SpreadOrbit.odd_iff_lt`);
2. adjacency in the orbit is propagated by one step when the two members have the same parity
   (`SpreadOrbit.adj_step`), and an adjacent pair of different parities is sent to `(M, m)`
   (`SpreadOrbit.adj_mixed`);
3. the pair `(T M, T m) = (M / 2, (3 m + 1) / 2)` is adjacent (`SpreadOrbit.adj_start`), so the
   two orbits read the same parity word `u` until the first disagreement, after which they
   return to `M`, `m`: both are cycles of period `t + 2` with words `u ++ [1, 0]`, `u ++ [0, 1]`;
4. the cycle equation gives `(2 ^ (t + 2) - 3 ^ (A + 1)) * (q - p) = 2 ^ t`, so by
   `not_dvd_smooth_of_ge_three` the period is `2` (`swap_pair_period`), forcing `M = 2`.

The second part is the bridge "bounded spread ⇒ bounded discrepancy" in exponential form:
`3 ^ c ≤ 3 ^ D₀ * 2 ^ L` for every window with `c` odd steps among `L` steps.
Only this exponential window form is proved here: the linear forms `HasWordDiscrepancy` /
`HasUpperDiscrepancy` (`ones * S ≤ L * A + D₀ * S`) are strictly stronger (`A / S < log₃ 2`) and
are not derived.  Scope note: spread `≤ 3` forces a balanced (Christoffel) parity word, so the
main theorem is a spread-form relative of `no_nontrivial_balanced_cycle`, proved independently.

The `+ 1` is used: the `3 n - 1` cycle `{5, 7, 10}` has spread `2 ≤ 3` (`minus_foil`).
-/

namespace CollatzAnalytic.UniformSpreadCycleExclusion

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles

/-! ## 0. Elementary orbit algebra -/

theorem iterShortcut_succ_right (t y : ℕ) :
    iterShortcut (t + 1) y = shortcutStep (iterShortcut t y) := by
  rw [iterShortcut_add]; rfl

theorem parityVec_add_one (t y : ℕ) :
    parityVec (t + 1) y = parityVec t y ++ [iterShortcut t y % 2 == 1] := by
  rw [parityVec_add]; rfl

theorem parityVec_add_two (t y : ℕ) :
    parityVec (t + 2) y =
      parityVec t y ++ [iterShortcut t y % 2 == 1, iterShortcut (t + 1) y % 2 == 1] := by
  rw [parityVec_add, iterShortcut_succ_right]; rfl

/-- Two starting points whose orbits have the same parities for `t` steps read the same word. -/
theorem parityVec_congr {a b : ℕ} :
    ∀ t : ℕ, (∀ s < t, iterShortcut s a % 2 = iterShortcut s b % 2) →
      parityVec t a = parityVec t b
  | 0, _ => rfl
  | t + 1, h => by
    rw [parityVec_add_one, parityVec_add_one, parityVec_congr t (fun s hs => h s (by omega)),
      h t (by omega)]

private theorem iterShortcut_pos_local : ∀ (k x : ℕ), 1 ≤ x → 1 ≤ iterShortcut k x
  | 0, _, hx => hx
  | k + 1, x, hx =>
    iterShortcut_pos_local k (shortcutStep x) (by unfold shortcutStep; split <;> omega)

/-! ## 1. The single final swap forces period two -/

/-- Two distinct cycles of the same period `t + 2` whose parity words are `u ++ [1, 0]` and
`u ++ [0, 1]` have `t = 0`: the cycle equation gives
`(2 ^ (t + 2) - 3 ^ (A + 1)) * (q - p) = 2 ^ t`. -/
theorem swap_pair_period {p q t : ℕ} (hpq : p < q)
    (hword : parityVec t p = parityVec t q)
    (hp1 : iterShortcut t p % 2 = 1) (hp2 : iterShortcut (t + 1) p % 2 = 0)
    (hq1 : iterShortcut t q % 2 = 0) (hq2 : iterShortcut (t + 1) q % 2 = 1)
    (hpc : iterShortcut (t + 2) p = p) (hqc : iterShortcut (t + 2) q = q) : t = 0 := by
  have wp : parityVec (t + 2) p = parityVec t p ++ [true, false] := by
    rw [parityVec_add_two]; simp [hp1, hp2]
  have wq : parityVec (t + 2) q = parityVec t p ++ [false, true] := by
    rw [parityVec_add_two, hword]; simp [hq1, hq2]
  have o1 : shortcutOnes [true, false] = 1 := rfl
  have o2 : shortcutOnes [false, true] = 1 := rfl
  have d1 : shortcutWordDrift [true, false] = 1 := rfl
  have d2 : shortcutWordDrift [false, true] = 2 := rfl
  have Ep := parityVec_shortcut_diophantine (t + 2) p
  have Eq := parityVec_shortcut_diophantine (t + 2) q
  rw [wp, hpc, shortcutOnes_append, shortcutWordDrift_append, parityVec_length, o1, d1] at Ep
  rw [wq, hqc, shortcutOnes_append, shortcutWordDrift_append, parityVec_length, o2, d2] at Eq
  generalize shortcutOnes (parityVec t p) = a at Ep Eq
  generalize shortcutWordDrift (parityVec t p) = d at Ep Eq
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hpq
  have key : 2 ^ (t + 2) * (e + 1) = 3 ^ (a + 1) * (e + 1) + 2 ^ t := by nlinarith [Ep, Eq]
  have h2t : 0 < 2 ^ t := by positivity
  have hlt : 3 ^ (a + 1) < 2 ^ (t + 2) := by
    by_contra hge
    have := Nat.mul_le_mul_right (e + 1) (Nat.le_of_not_lt hge)
    omega
  have hmul : (2 ^ (t + 2) - 3 ^ (a + 1)) * (e + 1) = 2 ^ t := by
    rw [Nat.sub_mul]; omega
  by_contra ht
  exact not_dvd_smooth_of_ge_three (S := t + 2) (A := a + 1) (by omega) (by omega) hlt 0 t
    (Dvd.intro (e + 1) (by rw [hmul]; simp))

/-- Non-vacuity of `swap_pair_period`: the trivial cycle, `p = 1`, `q = 2`, `t = 0`. -/
example : (1 : ℕ) < 2 ∧ parityVec 0 1 = parityVec 0 2 ∧
    iterShortcut 0 1 % 2 = 1 ∧ iterShortcut (0 + 1) 1 % 2 = 0 ∧
    iterShortcut 0 2 % 2 = 0 ∧ iterShortcut (0 + 1) 2 % 2 = 1 ∧
    iterShortcut (0 + 2) 1 = 1 ∧ iterShortcut (0 + 2) 2 = 2 := by decide

/-! ## 2. Orbits of bounded spread -/

/-- A periodic shortcut orbit `f` with all values in `[m, M]`, `M ≤ 3 * m`. -/
structure SpreadOrbit (f : ℕ → ℕ) (S m M : ℕ) : Prop where
  step : ∀ k, f (k + 1) = shortcutStep (f k)
  per : ∀ k, f (k + S) = f k
  lo : ∀ k, m ≤ f k
  hi : ∀ k, f k ≤ M
  spread : M ≤ 3 * m
  m_pos : 1 ≤ m
  S_pos : 1 ≤ S

namespace SpreadOrbit

variable {f : ℕ → ℕ} {S m M : ℕ}

theorem step_cases (h : SpreadOrbit f S m M) (k : ℕ) :
    (f k % 2 = 0 ∧ 2 * f (k + 1) = f k) ∨ (f k % 2 = 1 ∧ 2 * f (k + 1) = 3 * f k + 1) := by
  have h1 := h.step k
  simp only [shortcutStep] at h1
  split_ifs at h1 with he <;> omega

theorem pred (h : SpreadOrbit f S m M) (k : ℕ) : ∃ k', f k = f (k' + 1) := by
  refine ⟨k + S - 1, ?_⟩
  have hS := h.S_pos
  have e : k + S - 1 + 1 = k + S := by omega
  rw [e, h.per k]

theorem iter_eq (h : SpreadOrbit f S m M) : ∀ t k, iterShortcut t (f k) = f (k + t)
  | 0, _ => rfl
  | t + 1, k => by
    have e : k + (t + 1) = k + 1 + t := by omega
    rw [e, ← iter_eq h t (k + 1), h.step k]; rfl

/-- **(1) Threshold parity.** In an orbit of spread `≤ 3`, odd means below `2 * m`. -/
theorem odd_iff_lt (h : SpreadOrbit f S m M) (k : ℕ) : f k % 2 = 1 ↔ f k < 2 * m := by
  have := h.step_cases k
  have := h.lo (k + 1)
  have := h.hi (k + 1)
  have := h.spread
  omega

/-- **(2) Image separation.** Every even image is below every odd image. -/
theorem even_image_lt_odd_image (h : SpreadOrbit f S m M) {a b : ℕ}
    (ha : f a % 2 = 0) (hb : f b % 2 = 1) : f (a + 1) < f (b + 1) := by
  have := h.step_cases a
  have := h.step_cases b
  have := h.hi a
  have := h.lo b
  have := h.spread
  omega

/-- **(3a) Adjacency propagation.** An adjacent pair of equal parities maps to an adjacent
pair. -/
theorem adj_step (h : SpreadOrbit f S m M) {a b : ℕ} (hlt : f a < f b)
    (hgap : ∀ k, ¬ (f a < f k ∧ f k < f b)) (hpar : f a % 2 = f b % 2) :
    f (a + 1) < f (b + 1) ∧ ∀ k, ¬ (f (a + 1) < f k ∧ f k < f (b + 1)) := by
  have sa := h.step_cases a
  have sb := h.step_cases b
  refine ⟨by omega, ?_⟩
  intro k
  obtain ⟨k', hk'⟩ := h.pred k
  have sk := h.step_cases k'
  have := hgap k'
  have := h.lo a
  have := h.hi b
  have := h.lo k'
  have := h.hi k'
  have := h.spread
  omega

/-- **(3b) Adjacency exit.** An adjacent pair of different parities maps to `(M, m)`. -/
theorem adj_mixed (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) {a b : ℕ}
    (hlt : f a < f b) (hgap : ∀ k, ¬ (f a < f k ∧ f k < f b)) (hpar : f a % 2 ≠ f b % 2) :
    f a % 2 = 1 ∧ f b % 2 = 0 ∧ f (a + 1) = M ∧ f (b + 1) = m := by
  have oa := h.odd_iff_lt a
  have ob := h.odd_iff_lt b
  have sa := h.step_cases a
  have sb := h.step_cases b
  obtain ⟨j', hj'⟩ := h.pred j
  obtain ⟨i', hi'⟩ := h.pred i
  have sj := h.step_cases j'
  have si := h.step_cases i'
  have oj := h.odd_iff_lt j'
  have oi := h.odd_iff_lt i'
  have := hgap j'
  have := hgap i'
  have := h.hi (a + 1)
  have := h.lo (b + 1)
  have := h.hi j'
  have := h.lo i'
  have := h.spread
  have := h.m_pos
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **(4a) Start pair.** `T M = M / 2` and `T m = (3 m + 1) / 2` are adjacent in the orbit. -/
theorem adj_start (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    f (j + 1) < f (i + 1) ∧ ∀ k, ¬ (f (j + 1) < f k ∧ f k < f (i + 1)) := by
  have si := h.step_cases i
  have sj := h.step_cases j
  have := h.lo (i + 1)
  have := h.hi (j + 1)
  have := h.spread
  have := h.m_pos
  refine ⟨by omega, ?_⟩
  intro k
  obtain ⟨k', hk'⟩ := h.pred k
  have sk := h.step_cases k'
  have := h.lo k'
  have := h.hi k'
  omega

/-- **(4b) Chain.** While the two orbits agree in parity, they stay adjacent. -/
theorem adj_chain (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    ∀ t : ℕ, (∀ s < t, f (j + 1 + s) % 2 = f (i + 1 + s) % 2) →
      f (j + 1 + t) < f (i + 1 + t) ∧ ∀ k, ¬ (f (j + 1 + t) < f k ∧ f k < f (i + 1 + t))
  | 0, _ => h.adj_start hi hj
  | t + 1, hpar => by
    obtain ⟨hlt, hgap⟩ := adj_chain h hi hj t (fun s hs => hpar s (by omega))
    exact h.adj_step hlt hgap (hpar t (by omega))

/-- The parities of the two orbits must disagree somewhere (`M` is nobody's lower neighbour). -/
theorem exists_parity_split (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    ∃ t, f (j + 1 + t) % 2 ≠ f (i + 1 + t) % 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨hlt, -⟩ := h.adj_chain hi hj (S - 1) (fun s _ => hne s)
  have hS := h.S_pos
  have e : j + 1 + (S - 1) = j + S := by omega
  rw [e, h.per j, hj] at hlt
  have := h.hi (i + 1 + (S - 1))
  omega

/-- **(5) Orbits of spread `≤ 3` have maximum `2`.** -/
theorem max_eq_two (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    M = 2 := by
  classical
  have hex := h.exists_parity_split hi hj
  have hmin : ∀ s < Nat.find hex, f (j + 1 + s) % 2 = f (i + 1 + s) % 2 :=
    fun s hs => not_not.mp (Nat.find_min hex hs)
  have hsplit := Nat.find_spec hex
  generalize Nat.find hex = t at hmin hsplit
  obtain ⟨hlt, hgap⟩ := h.adj_chain hi hj t hmin
  obtain ⟨hpo, hqe, hpM, hqm⟩ := h.adj_mixed hi hj hlt hgap hsplit
  obtain ⟨hlt0, -⟩ := h.adj_start hi hj
  -- parities at `t + 1`: `M` is even, `m` is odd
  have sj := h.step_cases j
  have si := h.step_cases i
  have hMe : M % 2 = 0 := by
    have := h.hi (j + 1); omega
  have hmo : m % 2 = 1 := by
    have := h.lo (i + 1); have := h.m_pos; omega
  have ht : t = 0 := by
    refine swap_pair_period (p := f (j + 1)) (q := f (i + 1)) hlt0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact parityVec_congr t (fun s hs => by rw [h.iter_eq, h.iter_eq]; exact hmin s hs)
    · rw [h.iter_eq]; exact hpo
    · rw [h.iter_eq, ← Nat.add_assoc, hpM]; exact hMe
    · rw [h.iter_eq]; exact hqe
    · rw [h.iter_eq, ← Nat.add_assoc, hqm]; exact hmo
    · have e : j + 1 + (t + 2) = j + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (j + 1 + t + 1), hpM, ← hj, ← h.step j]
    · have e : i + 1 + (t + 2) = i + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (i + 1 + t + 1), hqm, ← hi, ← h.step i]
  subst ht
  have s1 := h.step_cases (j + 1)
  simp only [Nat.add_zero] at hpo hpM
  omega

end SpreadOrbit

/-! ## 3. Main theorems on `iterShortcut` -/

theorem spreadOrbit_of_cycle {S x m M : ℕ} (hS : 1 ≤ S) (hcyc : iterShortcut S x = x)
    (hm : 1 ≤ m) (hlo : ∀ k, m ≤ iterShortcut k x) (hhi : ∀ k, iterShortcut k x ≤ M)
    (hspread : M ≤ 3 * m) : SpreadOrbit (fun k => iterShortcut k x) S m M where
  step := fun k => iterShortcut_succ_right k x
  per := fun k => by
    show iterShortcut (k + S) x = iterShortcut k x
    rw [Nat.add_comm, iterShortcut_add, hcyc]
  lo := hlo
  hi := hhi
  spread := hspread
  m_pos := hm
  S_pos := hS

/-- **Uniform spread cycle exclusion.** A positive shortcut cycle of any period `S` whose
elements all lie in `[m, M]`, with `m` and `M` attained and `M ≤ 3 * m`, is the trivial cycle. -/
theorem no_nontrivial_cycle_of_spread_le_three (S x m M : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hlo : ∀ k, m ≤ iterShortcut k x) (hhi : ∀ k, iterShortcut k x ≤ M)
    (hm : ∃ i, iterShortcut i x = m) (hM : ∃ j, iterShortcut j x = M)
    (hspread : M ≤ 3 * m) : x = 1 ∨ x = 2 := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hM
  have hm1 : 1 ≤ m := hi ▸ iterShortcut_pos_local i x hx
  have h := spreadOrbit_of_cycle hS hcyc hm1 hlo hhi hspread
  have hM2 : M = 2 := h.max_eq_two (i := i) (j := j) hi hj
  have h0 : x ≤ M := hhi 0
  omega

/-- **Bound-free form.** A positive shortcut cycle in which every element is at most three
times every other element is the trivial cycle. -/
theorem no_nontrivial_cycle_of_orbit_spread_le_three (S x : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hspread : ∀ i j, iterShortcut i x ≤ 3 * iterShortcut j x) : x = 1 ∨ x = 2 := by
  classical
  have hP : ∃ v, ∃ i, iterShortcut i x = v := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hP
  have hlo : ∀ k, iterShortcut i x ≤ iterShortcut k x :=
    fun k => hi ▸ Nat.find_min' hP ⟨k, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ k, iterShortcut k x ≤ iterShortcut j x := by
    by_contra hne
    push Not at hne
    have hunb : ∀ n, ∃ k, n ≤ iterShortcut k x := by
      intro n
      induction n with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨k', hk'⟩ := hne k
        exact ⟨k', by omega⟩
    obtain ⟨k, hk⟩ := hunb (3 * iterShortcut 0 x + 1)
    have := hspread k 0
    omega
  exact no_nontrivial_cycle_of_spread_le_three S x _ _ hS hx hcyc hlo hj ⟨i, rfl⟩ ⟨j, rfl⟩
    (hspread j i)

/-- **Contrapositive.** Every nontrivial positive cycle has `x_max > 3 * x_min`. -/
theorem nontrivial_cycle_spread_gt_three (S x : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x) (hnontriv : ¬ (x = 1 ∨ x = 2)) :
    ∃ i j, 3 * iterShortcut j x < iterShortcut i x := by
  by_contra hne
  push Not at hne
  exact hnontriv (no_nontrivial_cycle_of_orbit_spread_le_three S x hS hx hcyc hne)

/-! ### Non-vacuity and foils -/

private theorem iter_one_two : ∀ k n : ℕ, n = 1 ∨ n = 2 →
    iterShortcut k n = 1 ∨ iterShortcut k n = 2
  | 0, _, h => h
  | k + 1, n, h => by
    rcases h with rfl | rfl
    · exact iter_one_two k 2 (Or.inr rfl)
    · exact iter_one_two k 1 (Or.inl rfl)

/-- Non-vacuity: every hypothesis of `no_nontrivial_cycle_of_spread_le_three` holds for the
trivial cycle `{1, 2}` (spread `2 ≤ 3`), so the nontriviality conclusion cannot be dropped. -/
example : (1 : ℕ) ≤ 2 ∧ (1 : ℕ) ≤ 1 ∧ iterShortcut 2 1 = 1 ∧
    (∀ k, 1 ≤ iterShortcut k 1) ∧ (∀ k, iterShortcut k 1 ≤ 2) ∧
    (∃ i, iterShortcut i 1 = 1) ∧ (∃ j, iterShortcut j 1 = 2) ∧ 2 ≤ 3 * 1 :=
  ⟨by decide, by decide, rfl,
    fun k => by rcases iter_one_two k 1 (Or.inl rfl) with h | h <;> omega,
    fun k => by rcases iter_one_two k 1 (Or.inl rfl) with h | h <;> omega,
    ⟨0, rfl⟩, ⟨1, rfl⟩, by decide⟩

example : ∀ i j, iterShortcut i 1 ≤ 3 * iterShortcut j 1 := fun i j => by
  rcases iter_one_two i 1 (Or.inl rfl) with h | h <;>
    rcases iter_one_two j 1 (Or.inl rfl) with h' | h' <;> omega

private theorem iterMinus_five : ∀ k n : ℕ, n = 5 ∨ n = 7 ∨ n = 10 →
    5 ≤ iterShortcutMinus k n ∧ iterShortcutMinus k n ≤ 10
  | 0, n, h => by
    show 5 ≤ n ∧ n ≤ 10
    omega
  | k + 1, n, h => by
    rcases h with rfl | rfl | rfl
    · exact iterMinus_five k 7 (Or.inr (Or.inl rfl))
    · exact iterMinus_five k 10 (Or.inr (Or.inr rfl))
    · exact iterMinus_five k 5 (Or.inl rfl)

/-- **`3 n - 1` foil.** The analogous statement is false for the `3 n - 1` shortcut map: the
cycle `{5, 7, 10}` has period `3`, spread `10 ≤ 3 * 5`, bounds attained, and is nontrivial.
(Its word `110` has `|2 ^ 3 - 3 ^ 2| = 1`, the exit that Levi ben Gerson closes for `+ 1`.) -/
theorem minus_foil :
    iterShortcutMinus 3 5 = 5 ∧
    (∀ k, 5 ≤ iterShortcutMinus k 5) ∧ (∀ k, iterShortcutMinus k 5 ≤ 10) ∧
    iterShortcutMinus 0 5 = 5 ∧ iterShortcutMinus 2 5 = 10 ∧ 10 ≤ 3 * 5 ∧
    ¬ ((5 : ℕ) = 1 ∨ (5 : ℕ) = 2) :=
  ⟨rfl, fun k => (iterMinus_five k 5 (Or.inl rfl)).1,
    fun k => (iterMinus_five k 5 (Or.inl rfl)).2, rfl, rfl, by decide, by decide⟩

/-! ## 4. Bridge: bounded spread ⇒ bounded discrepancy (exponential form) -/

/-- **Window bound.** If an orbit segment starts at a value `≥ m` and ends `L` steps later at a
value `≤ M ≤ 3 ^ D₀ * m`, then its `c` odd steps satisfy `3 ^ c ≤ 3 ^ D₀ * 2 ^ L`
(each odd step multiplies by at least `3 / 2`, each even step by exactly `1 / 2`). -/
theorem three_pow_window_le (D₀ L x i m M : ℕ) (hm : 1 ≤ m)
    (hlo : m ≤ iterShortcut i x) (hhi : iterShortcut (i + L) x ≤ M)
    (hspread : M ≤ 3 ^ D₀ * m) :
    3 ^ shortcutOnes (parityVec L (iterShortcut i x)) ≤ 3 ^ D₀ * 2 ^ L := by
  have hd := parityVec_shortcut_diophantine L (iterShortcut i x)
  rw [← iterShortcut_add] at hd
  generalize shortcutOnes (parityVec L (iterShortcut i x)) = c at hd ⊢
  apply Nat.le_of_mul_le_mul_right _ hm
  calc 3 ^ c * m ≤ 3 ^ c * iterShortcut i x := Nat.mul_le_mul_left _ hlo
    _ ≤ 2 ^ L * iterShortcut (i + L) x := by omega
    _ ≤ 2 ^ L * M := Nat.mul_le_mul_left _ hhi
    _ ≤ 2 ^ L * (3 ^ D₀ * m) := Nat.mul_le_mul_left _ hspread
    _ = 3 ^ D₀ * 2 ^ L * m := by ring

/-- **Spread `≤ 3 ^ D₀` ⇒ exponential discrepancy `D₀`** for every window of the orbit. -/
theorem spread_three_pow_window_le (D₀ x m M : ℕ) (hm : 1 ≤ m)
    (hlo : ∀ k, m ≤ iterShortcut k x) (hhi : ∀ k, iterShortcut k x ≤ M)
    (hspread : M ≤ 3 ^ D₀ * m) (i L : ℕ) :
    3 ^ shortcutOnes (parityVec L (iterShortcut i x)) ≤ 3 ^ D₀ * 2 ^ L :=
  three_pow_window_le D₀ L x i m M hm (hlo i) (hhi (i + L)) hspread

/-- Non-vacuity of the window bound above `2 ^ 27`: `x = 2 ^ 28`, one even step, `D₀ = 0`. -/
example : ∃ x > 2 ^ 27, ∃ m M : ℕ, 1 ≤ m ∧ m ≤ iterShortcut 0 x ∧
    iterShortcut (0 + 1) x ≤ M ∧ M ≤ 3 ^ 0 * m :=
  ⟨2 ^ 28, by decide, 2 ^ 27, 2 ^ 27, by decide, by decide, by decide, by decide⟩

/-- Non-vacuity of the all-window form with a nontrivial spread: the trivial cycle has
`m = 1`, `M = 2 ≤ 3 ^ 1 * 1`. -/
example : (1 : ℕ) ≤ 1 ∧ (∀ k, 1 ≤ iterShortcut k 1) ∧ (∀ k, iterShortcut k 1 ≤ 2) ∧
    2 ≤ 3 ^ 1 * 1 :=
  ⟨le_refl _, fun k => by rcases iter_one_two k 1 (Or.inl rfl) with h | h <;> omega,
    fun k => by rcases iter_one_two k 1 (Or.inl rfl) with h | h <;> omega, by decide⟩

end CollatzAnalytic.UniformSpreadCycleExclusion

#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.swap_pair_period
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.SpreadOrbit.max_eq_two
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.no_nontrivial_cycle_of_spread_le_three
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.no_nontrivial_cycle_of_orbit_spread_le_three
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.minus_foil
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.three_pow_window_le
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.spread_three_pow_window_le
