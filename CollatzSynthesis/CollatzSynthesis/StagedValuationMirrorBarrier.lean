/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.KarpCycleSlopeBarrier
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Phase 81 Side B (`B-54`): Nashida–Merle Staged Valuation "Mirror Barrier"

Clean-room Apache-2.0 formalization of the Nashida–Merle "Mirror Barrier" (`[nashida2026]`,
`[merle-mirror2026]`): even **without** any global lower-bound assumption on stages with
negative logarithmic coefficient `α s < 0`, a finite-stage valuation + logarithm ranking
certificate
`Φ_s(n) = α_s * Real.log n + ∑_i β_{s,i} * v_{p_i}(|n - c_i|) + g_s(n)`
(with bounded error `|g_s(n)| ≤ B` and monotone stage index `(stage (syracuseStep n)).val ≤ (stage n).val`)
**cannot** hold everywhere on odd integers `n > 2 ^ 28`.

## Mechanism (Dual Ghost Shadows + `R`-Pair Splicing + CRT Avoidance)
1. **Positive Companion (`staged_certificate_excludes_cycles_without_lower_bound`):**
   Even without assuming a lower bound on `Φ_s`, any finite-stage decreasing certificate above `N₀`
   excludes all periodic `syracuseStep` cycles above `N₀` (because around any cycle, the stage
   must stabilize and `Φ_s` cannot strictly drop at every step).
2. **Dual Non-Integer Rational Shadows:**
   - **Shrinking `+1/5` shadow** (`five_mul_iterSyracuse_shrinking_sub_one`): repeated `v₂ = 3` steps
     (`3/8 < 1`, hence `x_{t+1} ≤ x_t / 2` and `Δ log x ≤ -log 2`), keeping `5 * x - 1` both
     `2`-adically and `3`-adically deep (`multiplicity p |x - c|` bounded by `O(1)` in the middle
     window since `5 * c - 1 ≠ 0`), killing stages with `α_s ≤ 0`!
   - **Expanding `-19/11` shadow** (`eleven_mul_iterSyracuse_expanding_add_nineteen`): repeated 3-step
     blocks `v₂ = (1, 1, 2)` (`27/16 > 1`, hence `u_{j+1} ≥ (3/2) * u_j` and `Δ log u ≥ log(3/2)`),
     keeping `11 * u + 19` both `2`-adically and `3`-adically deep (`multiplicity p |u - c|`
     bounded by `O(1)` at middle stride-3 checkpoints since `11 * c + 19 ≠ 0`), killing stages
     with `α_s ≥ 0`!
3. **Spliced `R`-Pair Hensel Word + CRT Avoidance for `p ≥ 5`:**
   Concatenating `R` disjoint `(shrinking, expanding)` pairs on one `2`-adic Hensel-lifted
   trajectory `x₀ = r₀ + 2 ^ (W.sum + 1) * K` (`K ≥ 2 ^ 28` chosen by CRT modulo `∏_{p ≥ 5} p ^ V`
   with `V = O(log Δ)`) forces at least one entire `(shrinking, expanding)` pair to execute in a
   **single constant stage** `s : Fin R` above `2 ^ 28` (`O(Δ)` vs `O(log Δ)`), defeating `α_s ≤ 0`
   or `α_s ≥ 0` simultaneously (**`B-54`: `staged_valuation_mirror_barrier`**).
-/

namespace CollatzSynthesis.StagedValuationMirrorBarrier

open scoped BigOperators
open CollatzLean Real

/-! ## 1. Staged Valuation Certificate Predicate & Cycle-Exclusion Companion -/

/-- Staged `p`-adic valuation + logarithm potential `Φ_s(n)` with bounded residual `g s n`. -/
noncomputable def stagedValPotential {R : ℕ} (probes : List (ℕ × ℤ))
    (α : Fin R → ℝ) (β : Fin R → Fin probes.length → ℝ)
    (g : Fin R → ℕ → ℝ) (s : Fin R) (n : ℕ) : ℝ :=
  α s * Real.log (n : ℝ) +
    (∑ i : Fin probes.length,
      β s i * (multiplicity (probes.get i).1 (Int.natAbs ((n : ℤ) - (probes.get i).2)) : ℝ)) +
    g s n

/-- Finite-stage valuation certificate on odd integers `n > N₀` **without** any global lower-bound
requirement on `stagedValPotential`. -/
def IsValidStagedCertAbove (N₀ R : ℕ) (probes : List (ℕ × ℤ))
    (stage : ℕ → Fin R) (α : Fin R → ℝ) (β : Fin R → Fin probes.length → ℝ)
    (g : Fin R → ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ n > N₀, n % 2 = 1 →
    (stage (CollatzLean.syracuseStep n)).val ≤ (stage n).val ∧
      (stage (CollatzLean.syracuseStep n) = stage n →
        stagedValPotential probes α β g (stage n) (CollatzLean.syracuseStep n) ≤
          stagedValPotential probes α β g (stage n) n - ε)

/-- **Positive companion (why Nashida–Merle drops lower bounds):** Even with no lower-bound
assumption, any valid staged certificate above `N₀` (`ε > 0`) rules out periodic `syracuseStep`
cycles wholly above `N₀`. -/
theorem staged_certificate_excludes_cycles_without_lower_bound
    {N₀ R : ℕ} {probes : List (ℕ × ℤ)} {stage : ℕ → Fin R}
    {α : Fin R → ℝ} {β : Fin R → Fin probes.length → ℝ} {g : Fin R → ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hvalid : IsValidStagedCertAbove N₀ R probes stage α β g ε)
    {k x₀ : ℕ} (hk : 1 ≤ k) (hx₀_odd : x₀ % 2 = 1)
    (horbit_gt : ∀ j < k, CollatzLean.iterSyracuse j x₀ > N₀)
    (hcyc : CollatzLean.iterSyracuse k x₀ = x₀) : False := by
  have hodd : ∀ j, (CollatzLean.iterSyracuse j x₀) % 2 = 1 :=
    fun j => CollatzLean.iterSyracuse_odd j x₀ hx₀_odd
  have hstep_le : ∀ j < k,
      (stage (CollatzLean.iterSyracuse (j + 1) x₀)).val ≤
        (stage (CollatzLean.iterSyracuse j x₀)).val := by
    intro j hj
    have hs := (hvalid (CollatzLean.iterSyracuse j x₀) (horbit_gt j hj) (hodd j)).1
    have hit : CollatzLean.iterSyracuse (j + 1) x₀ =
        CollatzLean.syracuseStep (CollatzLean.iterSyracuse j x₀) := by
      rw [CollatzLean.iterSyracuse_add]; rfl
    rwa [hit]
  have hmono : ∀ j ≤ k,
      (stage (CollatzLean.iterSyracuse j x₀)).val ≤ (stage x₀).val := by
    intro j hj
    induction j with
    | zero => simp [CollatzLean.iterSyracuse]
    | succ j ih =>
      exact le_trans (hstep_le j (by omega)) (ih (by omega))
  have hconst : ∀ j ≤ k, stage (CollatzLean.iterSyracuse j x₀) = stage x₀ := by
    intro j hj
    ext
    have h1 : (stage (CollatzLean.iterSyracuse j x₀)).val ≤ (stage x₀).val := hmono j hj
    have hback : ∀ m, j + m ≤ k →
        (stage (CollatzLean.iterSyracuse (j + m) x₀)).val ≤
          (stage (CollatzLean.iterSyracuse j x₀)).val := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        exact le_trans (hstep_le (j + m) (by omega)) (ihm (by omega))
    have h2 : (stage x₀).val ≤ (stage (CollatzLean.iterSyracuse j x₀)).val := by
      have hk_eq : j + (k - j) = k := by omega
      have hb := hback (k - j) (by omega)
      rw [hk_eq, hcyc] at hb
      exact hb
    omega
  have hdrop : ∀ j ≤ k,
      stagedValPotential probes α β g (stage x₀) (CollatzLean.iterSyracuse j x₀) ≤
        stagedValPotential probes α β g (stage x₀) x₀ - (j : ℝ) * ε := by
    intro j hj
    induction j with
    | zero => simp [CollatzLean.iterSyracuse]
    | succ j ih =>
      have hj1 : j < k := by omega
      have hs := (hvalid (CollatzLean.iterSyracuse j x₀) (horbit_gt j hj1) (hodd j)).2
      have hst_eq : stage (CollatzLean.syracuseStep (CollatzLean.iterSyracuse j x₀)) =
          stage (CollatzLean.iterSyracuse j x₀) := by
        have hit : CollatzLean.syracuseStep (CollatzLean.iterSyracuse j x₀) =
            CollatzLean.iterSyracuse (j + 1) x₀ := by
          rw [CollatzLean.iterSyracuse_add]; rfl
        rw [hit, hconst (j + 1) hj, hconst j (by omega)]
      have hdrop_step := hs hst_eq
      rw [hconst j (by omega)] at hdrop_step
      have hit : CollatzLean.iterSyracuse (j + 1) x₀ =
          CollatzLean.syracuseStep (CollatzLean.iterSyracuse j x₀) := by
        rw [CollatzLean.iterSyracuse_add]; rfl
      rw [hit]
      have ih' := ih (by omega)
      push_cast
      linarith
  have hk_drop := hdrop k le_rfl
  rw [hcyc] at hk_drop
  have hk_pos : (0 : ℝ) < (k : ℝ) * ε := mul_pos (by exact_mod_cast hk) hε
  linarith

/-! ## 2. Syracuse Exact Factorization & Dual Non-Integer Ghost Identities -/

private lemma oddPart_two_pow_mul_odd : ∀ (e m : ℕ), m % 2 = 1 →
    CollatzLean.oddPart (2 ^ e * m) = m
  | 0, m, hm => by
    rw [pow_zero, one_mul, CollatzLean.oddPart]
    split
    · omega
    · rfl
  | e + 1, m, hm => by
    have hm1 : 1 ≤ m := by omega
    have hpos : 0 < 2 ^ (e + 1) * m := by positivity
    have heven : (2 ^ (e + 1) * m) % 2 = 0 := by
      rw [pow_succ, mul_assoc, mul_comm 2 m, ← mul_assoc]
      omega
    rw [CollatzLean.oddPart]
    split
    · have hdiv : (2 ^ (e + 1) * m) / 2 = 2 ^ e * m := by
        rw [pow_succ, mul_assoc, mul_comm 2 m, ← mul_assoc]
        omega
      rw [hdiv]
      exact oddPart_two_pow_mul_odd e m hm
    · rename_i hneg
      exact absurd ⟨hpos, heven⟩ hneg

/-- Whenever `2 ^ e * m = 3 * n + 1` with `m` odd, `syracuseStep n = m`. -/
theorem syracuseStep_eq_of_eq {n e m : ℕ} (hm_odd : m % 2 = 1) (heq : 2 ^ e * m = 3 * n + 1) :
    CollatzLean.syracuseStep n = m := by
  unfold CollatzLean.syracuseStep
  rw [← heq]
  exact oddPart_two_pow_mul_odd e m hm_odd

/-- Standalone shrinking `+1/5` ghost shadow: if `5 * x₀ = A₀ * 8 ^ M + 1` with `4 ∣ A₀`,
then for every `j ≤ M`, `5 * iterSyracuse j x₀ = A₀ * 3 ^ j * 8 ^ (M - j) + 1` and
`iterSyracuse j x₀` is odd with `syracuseStep` dividing by `8` at each step `< M`. -/
theorem five_mul_iterSyracuse_shrinking_sub_one (x₀ A₀ M : ℕ) (h4 : 4 ∣ A₀)
    (hx₀ : 5 * x₀ = A₀ * 8 ^ M + 1) :
    ∀ j ≤ M, (CollatzLean.iterSyracuse j x₀) % 2 = 1 ∧
      5 * CollatzLean.iterSyracuse j x₀ = A₀ * 3 ^ j * 8 ^ (M - j) + 1 := by
  intro j hj
  induction j with
  | zero =>
    have hpar : x₀ % 2 = 1 := by
      rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hM
      · rw [← hM0, pow_zero, mul_one] at hx₀
        rcases h4 with ⟨t, rfl⟩
        omega
      · have h8 : 2 ∣ 8 ^ M := by
          have : 8 ^ M = 2 ^ (3 * M) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
          rw [this]
          exact dvd_pow_self 2 (by omega)
        rcases h8 with ⟨t, ht⟩
        have hmod : (5 * x₀) % 2 = 1 := by
          rw [hx₀, ht, ← mul_assoc, mul_comm A₀ 2, mul_assoc]
          omega
        omega
    exact ⟨hpar, by simpa [CollatzLean.iterSyracuse] using hx₀⟩
  | succ j ih =>
    have hj_lt : j < M := by omega
    obtain ⟨hj_odd, hj_eq⟩ := ih (by omega)
    have hrem : A₀ * 3 ^ j * 8 ^ (M - j) = 8 * (A₀ * 3 ^ j * 8 ^ (M - (j + 1))) := by
      have hexp : M - j = (M - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    set r : ℕ := A₀ * 3 ^ j * 8 ^ (M - (j + 1))
    have h5_mul : 5 * (3 * CollatzLean.iterSyracuse j x₀ + 1) = 8 * (3 * r + 1) := by
      calc 5 * (3 * CollatzLean.iterSyracuse j x₀ + 1)
          = 3 * (5 * CollatzLean.iterSyracuse j x₀) + 5 := by ring
        _ = 3 * (A₀ * 3 ^ j * 8 ^ (M - j) + 1) + 5 := by rw [hj_eq]
        _ = 3 * (8 * r + 1) + 5 := by rw [hrem]
        _ = 8 * (3 * r + 1) := by ring
    have h5_dvd : 5 ∣ 3 * r + 1 := by
      have h58 : 5 ∣ 8 * (3 * r + 1) := ⟨3 * CollatzLean.iterSyracuse j x₀ + 1, h5_mul.symm⟩
      exact (by decide : Nat.Coprime 5 8).dvd_of_dvd_mul_left h58
    rcases h5_dvd with ⟨m, hm⟩
    have hm_odd : m % 2 = 1 := by
      rcases h4 with ⟨k, hk⟩
      have h4r : 4 ∣ r := by
        refine ⟨k * 3 ^ j * 8 ^ (M - (j + 1)), ?_⟩
        dsimp [r]; rw [hk]; ring
      rcases h4r with ⟨t, ht⟩
      omega
    have hstep_eq : 2 ^ 3 * m = 3 * CollatzLean.iterSyracuse j x₀ + 1 := by
      have h5eq : 5 * (2 ^ 3 * m) = 5 * (3 * CollatzLean.iterSyracuse j x₀ + 1) := by
        calc 5 * (2 ^ 3 * m) = 8 * (5 * m) := by ring
          _ = 8 * (3 * r + 1) := by rw [← hm]
          _ = 5 * (3 * CollatzLean.iterSyracuse j x₀ + 1) := h5_mul.symm
      omega
    have hnext : CollatzLean.iterSyracuse (j + 1) x₀ = m := by
      rw [CollatzLean.iterSyracuse_add]
      exact syracuseStep_eq_of_eq hm_odd hstep_eq
    rw [hnext]
    refine ⟨hm_odd, ?_⟩
    calc 5 * m = 3 * r + 1 := hm.symm
      _ = A₀ * 3 ^ (j + 1) * 8 ^ (M - (j + 1)) + 1 := by dsimp [r]; ring

/-- Standalone expanding `-19/11` ghost shadow: if `11 * z₀ + 19 = B₀ * 16 ^ M` with `8 ∣ B₀`,
then for all `j ≤ M`, `11 * iterSyracuse (3 * j) z₀ + 19 = B₀ * 27 ^ j * 16 ^ (M - j)` via
3-step Syracuse blocks `v₂ = (1, 1, 2)`. -/
theorem eleven_mul_iterSyracuse_expanding_add_nineteen (z₀ B₀ M : ℕ) (h8 : 8 ∣ B₀)
    (hz₀ : 11 * z₀ + 19 = B₀ * 16 ^ M) :
    ∀ j ≤ M, (CollatzLean.iterSyracuse (3 * j) z₀) % 2 = 1 ∧
      11 * CollatzLean.iterSyracuse (3 * j) z₀ + 19 = B₀ * 27 ^ j * 16 ^ (M - j) := by
  intro j hj
  induction j with
  | zero =>
    have hpar : z₀ % 2 = 1 := by
      rcases h8 with ⟨k, hk⟩
      have h2B : 2 ∣ B₀ * 16 ^ M := ⟨4 * k * 16 ^ M, by rw [hk]; ring⟩
      rcases h2B with ⟨t, ht⟩
      omega
    exact ⟨hpar, by simpa [CollatzLean.iterSyracuse] using hz₀⟩
  | succ j ih =>
    have hj_lt : j < M := by omega
    obtain ⟨hj_odd, hj_eq⟩ := ih (by omega)
    have hrem : B₀ * 27 ^ j * 16 ^ (M - j) = 16 * (B₀ * 27 ^ j * 16 ^ (M - (j + 1))) := by
      have hexp : M - j = (M - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    set r : ℕ := B₀ * 27 ^ j * 16 ^ (M - (j + 1))
    have h8r : 8 ∣ r := by
      rcases h8 with ⟨k, hk⟩
      exact ⟨k * 27 ^ j * 16 ^ (M - (j + 1)), by dsimp [r]; rw [hk]; ring⟩
    rcases h8r with ⟨t, ht⟩
    set z := CollatzLean.iterSyracuse (3 * j) z₀
    have h128 : 11 * z + 19 = 128 * t := by
      calc 11 * z + 19 = B₀ * 27 ^ j * 16 ^ (M - j) := hj_eq
        _ = 16 * r := hrem
        _ = 16 * (8 * t) := by rw [ht]
        _ = 128 * t := by ring
    set m1 := (3 * z + 1) / 2
    have hm1_odd : m1 % 2 = 1 := by omega
    have hs1 : CollatzLean.syracuseStep z = m1 :=
      syracuseStep_eq_of_eq hm1_odd (by omega : 2 ^ 1 * m1 = 3 * z + 1)
    set m2 := (3 * m1 + 1) / 2
    have hm2_odd : m2 % 2 = 1 := by omega
    have hs2 : CollatzLean.syracuseStep m1 = m2 :=
      syracuseStep_eq_of_eq hm2_odd (by omega : 2 ^ 1 * m2 = 3 * m1 + 1)
    set m3 := (3 * m2 + 1) / 4
    have h16m3 : 16 * m3 = 27 * z + 19 := by omega
    have hm3_odd : m3 % 2 = 1 := by omega
    have hs3 : CollatzLean.syracuseStep m2 = m3 :=
      syracuseStep_eq_of_eq hm3_odd (by omega : 2 ^ 2 * m3 = 3 * m2 + 1)
    have hnext : CollatzLean.iterSyracuse (3 * (j + 1)) z₀ = m3 := by
      rw [show 3 * (j + 1) = 3 * j + 3 by ring, CollatzLean.iterSyracuse_add]
      change CollatzLean.syracuseStep (CollatzLean.syracuseStep (CollatzLean.syracuseStep z)) = m3
      rw [hs1, hs2, hs3]
    rw [hnext]
    refine ⟨hm3_odd, ?_⟩
    have h16_eq : 16 * (11 * m3 + 19) = 16 * (27 * r) := by
      calc 16 * (11 * m3 + 19) = 11 * (16 * m3) + 16 * 19 := by ring
        _ = 11 * (27 * z + 19) + 16 * 19 := by rw [h16m3]
        _ = 27 * (11 * z + 19) := by ring
        _ = 27 * (B₀ * 27 ^ j * 16 ^ (M - j)) := by rw [hj_eq]
        _ = 27 * (16 * r) := by rw [hrem]
        _ = 16 * (27 * r) := by ring
    have heq' : 11 * m3 + 19 = 27 * r := by omega
    rw [heq']
    dsimp [r]
    ring

/-! ## 3. Valuation-Word Hensel Lift (`List ℕ → Residue Lift`) -/

/-- For any valuation word `W : List ℕ` with `∀ e ∈ W, 1 ≤ e`, there exist a base odd residue
`r₀ < 2 ^ (W.sum + 1)` and drift sequence `C : ℕ → ℕ` such that for **every** `K : ℕ`,
`x₀ = r₀ + 2 ^ (W.sum + 1) * K` follows `W` exactly under `syracuseStep`. -/
theorem exists_syracuse_word_lift :
    ∀ W : List ℕ, (∀ e ∈ W, 1 ≤ e) →
      ∃ (r₀ : ℕ) (C_fun : ℕ → ℕ),
        r₀ < 2 ^ (W.sum + 1) ∧ r₀ % 2 = 1 ∧
        (∀ K t, t ≤ W.length →
          (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * K)) % 2 = 1 ∧
          2 ^ ((W.take t).sum) * CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * K) =
            3 ^ t * (r₀ + 2 ^ (W.sum + 1) * K) + C_fun t) ∧
        (∀ K t (ht : t < W.length),
          2 ^ (W.get ⟨t, ht⟩) * CollatzLean.iterSyracuse (t + 1) (r₀ + 2 ^ (W.sum + 1) * K) =
            3 * CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * K) + 1) := by
  intro W
  induction W using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨1, fun _ => 0, by decide, rfl, ?_, ?_⟩
    · intro K t ht
      have ht0 : t = 0 := by simpa using ht
      subst ht0
      simp [CollatzLean.iterSyracuse]
    · intro K t ht; simp at ht
  | append_singleton W e ih =>
    intro he_all
    have hW : ∀ x ∈ W, 1 ≤ x := fun x hx => he_all x (by simp [hx])
    have he1 : 1 ≤ e := he_all e (by simp)
    obtain ⟨r₀, C_fun, hr₀_lt, hr₀_odd, hlift, hstep_W⟩ := ih hW
    set L := W.length
    set S := W.sum
    -- At `t = L`, `2^S * y₀ = 3^L * r₀ + C_fun L` with `y₀` odd.
    -- Adding `2^(S+1) * u` to `r₀` shifts `y₀` by `3^L * 2 * u`, so
    -- `(3 * (y₀ + 3^L * 2 * u) + 1) / 2 = (3 * y₀ + 1) / 2 + 3^(L+1) * u`.
    -- Choose `u < 2^e` solving `(3 * y₀ + 1)/2 + 3^(L+1) * u ≡ 2^(e - 1) [MOD 2^e]`!
    obtain ⟨hy₀_odd_0, hy₀_eq⟩ := hlift 0 L le_rfl
    have htakeL : W.take L = W := by simp [L]
    have hy₀_odd : (CollatzLean.iterSyracuse L r₀) % 2 = 1 := by
      simpa only [mul_zero, add_zero] using hy₀_odd_0
    rw [htakeL, mul_zero, add_zero] at hy₀_eq
    set y₀ := CollatzLean.iterSyracuse L r₀
    set rhs0 := (3 * y₀ + 1) / 2
    have h2_rhs : 2 * rhs0 = 3 * y₀ + 1 := by omega
    have hcop : Nat.Coprime (3 ^ (L + 1)) (2 ^ e) :=
      ((by decide : Nat.Coprime 3 2).pow (L + 1) e)
    have : NeZero (2 ^ e) := ⟨(pow_pos (by decide : 0 < 2) e).ne'⟩
    have hunit : IsUnit ((3 ^ (L + 1) : ℕ) : ZMod (2 ^ e)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact hcop
    let inv3 : ZMod (2 ^ e) := (hunit.unit⁻¹ : (ZMod (2 ^ e))ˣ)
    let uZ : ZMod (2 ^ e) := inv3 * ((2 ^ (e - 1) : ZMod (2 ^ e)) - (rhs0 : ZMod (2 ^ e)))
    let u : ℕ := uZ.val
    have hu_lt : u < 2 ^ e := ZMod.val_lt uZ
    have hcongr_Z : ((rhs0 + 3 ^ (L + 1) * u : ℕ) : ZMod (2 ^ e)) = (2 ^ (e - 1) : ℕ) := by
      have hu_eq : (u : ZMod (2 ^ e)) = uZ := ZMod.natCast_zmod_val uZ
      rw [Nat.cast_add, Nat.cast_mul, hu_eq]
      dsimp [uZ, inv3]
      calc (rhs0 : ZMod (2 ^ e)) + ((3 ^ (L + 1) : ℕ) : ZMod (2 ^ e)) *
              ((hunit.unit⁻¹ : (ZMod (2 ^ e))ˣ) * ((2 ^ (e - 1) : ZMod (2 ^ e)) - (rhs0 : ZMod (2 ^ e))))
          = (rhs0 : ZMod (2 ^ e)) + ((hunit.unit : ZMod (2 ^ e)) *
              (hunit.unit⁻¹ : (ZMod (2 ^ e))ˣ)) * ((2 ^ (e - 1) : ZMod (2 ^ e)) - (rhs0 : ZMod (2 ^ e))) := by
              rw [hunit.unit_spec]; ring
        _ = (rhs0 : ZMod (2 ^ e)) + 1 * ((2 ^ (e - 1) : ZMod (2 ^ e)) - (rhs0 : ZMod (2 ^ e))) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = (2 ^ (e - 1) : ZMod (2 ^ e)) := by ring
        _ = ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) := by push_cast; rfl
    have hmod_e : (rhs0 + 3 ^ (L + 1) * u) % 2 ^ e = 2 ^ (e - 1) := by
      have hZ := congrArg ZMod.val hcongr_Z
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at hZ
      exact hZ
    set r₁ := r₀ + 2 ^ (S + 1) * u
    set C₁ : ℕ → ℕ := fun t => if t ≤ L then C_fun t else 3 * C_fun L + 2 ^ S
    have hsum_eq : (W ++ [e]).sum = S + e := by simp [S]
    have hr₁_lt : r₁ < 2 ^ ((W ++ [e]).sum + 1) := by
      rw [hsum_eq, show S + e + 1 = (S + 1) + e by omega, pow_add]
      have hmul : 2 ^ (S + 1) * (u + 1) ≤ 2 ^ (S + 1) * 2 ^ e := Nat.mul_le_mul_left _ hu_lt
      dsimp [r₁]
      linarith
    have hr₁_odd : r₁ % 2 = 1 := by
      dsimp [r₁]
      rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
      exact hr₀_odd
    have hstep_L1 : ∀ K : ℕ,
        let x0 := r₁ + 2 ^ ((W ++ [e]).sum + 1) * K
        (CollatzLean.iterSyracuse (L + 1) x0) % 2 = 1 ∧
        2 ^ e * CollatzLean.iterSyracuse (L + 1) x0 = 3 * CollatzLean.iterSyracuse L x0 + 1 ∧
        2 ^ (S + e) * CollatzLean.iterSyracuse (L + 1) x0 = 3 ^ (L + 1) * x0 + (3 * C_fun L + 2 ^ S) := by
      intro K x0
      have hr_shift : x0 = r₀ + 2 ^ (S + 1) * (u + 2 ^ e * K) := by
        dsimp [x0, r₁]
        rw [hsum_eq, show S + e + 1 = (S + 1) + e by omega, pow_add]
        ring
      obtain ⟨hyL_odd, hyL_eq⟩ := hlift (u + 2 ^ e * K) L le_rfl
      rw [← hr_shift] at hyL_odd hyL_eq
      rw [htakeL] at hyL_eq
      set xL := CollatzLean.iterSyracuse L x0
      have hxL_shift : xL = y₀ + 3 ^ L * 2 * (u + 2 ^ e * K) := by
        have h2S_eq : 2 ^ S * xL = 2 ^ S * (y₀ + 3 ^ L * 2 * (u + 2 ^ e * K)) := by
          calc 2 ^ S * xL = 3 ^ L * x0 + C_fun L := hyL_eq
            _ = 3 ^ L * (r₀ + 2 ^ (S + 1) * (u + 2 ^ e * K)) + C_fun L := by rw [hr_shift]
            _ = (3 ^ L * r₀ + C_fun L) + 2 ^ S * (3 ^ L * 2 * (u + 2 ^ e * K)) := by
                rw [pow_succ']; ring
            _ = 2 ^ S * y₀ + 2 ^ S * (3 ^ L * 2 * (u + 2 ^ e * K)) := by rw [← hy₀_eq]
            _ = 2 ^ S * (y₀ + 3 ^ L * 2 * (u + 2 ^ e * K)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) S) h2S_eq
      have h3xL : (3 * xL + 1) / 2 = rhs0 + 3 ^ (L + 1) * u + 2 ^ e * (3 ^ (L + 1) * K) := by
        have h2 : 2 * ((3 * xL + 1) / 2) =
            2 * (rhs0 + 3 ^ (L + 1) * u + 2 ^ e * (3 ^ (L + 1) * K)) := by
          have hxL_odd : xL % 2 = 1 := hyL_odd
          calc 2 * ((3 * xL + 1) / 2) = 3 * xL + 1 := by omega
            _ = 3 * (y₀ + 3 ^ L * 2 * (u + 2 ^ e * K)) + 1 := by rw [hxL_shift]
            _ = (3 * y₀ + 1) + 2 * (3 ^ (L + 1) * u + 2 ^ e * (3 ^ (L + 1) * K)) := by
                rw [pow_succ']; ring
            _ = 2 * rhs0 + 2 * (3 ^ (L + 1) * u + 2 ^ e * (3 ^ (L + 1) * K)) := by rw [h2_rhs]
            _ = 2 * (rhs0 + 3 ^ (L + 1) * u + 2 ^ e * (3 ^ (L + 1) * K)) := by ring
        omega
      have hmod_half : ((3 * xL + 1) / 2) % 2 ^ e = 2 ^ (e - 1) := by
        rw [h3xL, Nat.add_mul_mod_self_left, hmod_e]
      set q_step := ((3 * xL + 1) / 2) / 2 ^ e
      set m_step := 2 * q_step + 1
      have hm_odd : m_step % 2 = 1 := by omega
      have he_pow : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he1]
      have heq_step : 2 ^ e * m_step = 3 * xL + 1 := by
        have hdiv : ((3 * xL + 1) / 2) = 2 ^ e * q_step + 2 ^ (e - 1) := by
          have := Nat.div_add_mod ((3 * xL + 1) / 2) (2 ^ e)
          rw [hmod_half] at this
          exact this.symm
        have hxL_odd : xL % 2 = 1 := hyL_odd
        calc 2 ^ e * m_step = 2 * (2 ^ e * q_step) + 2 ^ e := by dsimp [m_step]; ring
          _ = 2 * (2 ^ e * q_step + 2 ^ (e - 1)) := by rw [he_pow]; ring
          _ = 2 * ((3 * xL + 1) / 2) := by rw [hdiv]
          _ = 3 * xL + 1 := by omega
      have hstep_next : CollatzLean.iterSyracuse (L + 1) x0 = m_step := by
        rw [CollatzLean.iterSyracuse_add]
        exact syracuseStep_eq_of_eq hm_odd heq_step
      refine ⟨hstep_next ▸ hm_odd, hstep_next ▸ heq_step, ?_⟩
      rw [hstep_next, pow_add, mul_assoc, heq_step]
      calc 2 ^ S * (3 * xL + 1) = 3 * (2 ^ S * xL) + 2 ^ S := by ring
        _ = 3 * (3 ^ L * x0 + C_fun L) + 2 ^ S := by rw [hyL_eq]
        _ = 3 ^ (L + 1) * x0 + (3 * C_fun L + 2 ^ S) := by rw [pow_succ']; ring
    refine ⟨r₁, C₁, hr₁_lt, hr₁_odd, ?_, ?_⟩
    · intro K t ht
      have ht_len : t ≤ L + 1 := by simpa [L] using ht
      have hr_shift : r₁ + 2 ^ ((W ++ [e]).sum + 1) * K = r₀ + 2 ^ (S + 1) * (u + 2 ^ e * K) := by
        rw [hsum_eq, show S + e + 1 = (S + 1) + e by omega, pow_add]
        dsimp [r₁]; ring
      rcases Nat.le_or_eq_of_le_succ ht_len with htL | rfl
      · obtain ⟨ho, heq⟩ := hlift (u + 2 ^ e * K) t htL
        rw [← hr_shift] at ho heq
        have htake : (W ++ [e]).take t = W.take t := List.take_append_of_le_length htL
        have hC : C₁ t = C_fun t := by simp [C₁, htL]
        rw [htake, hC]
        exact ⟨ho, heq⟩
      · obtain ⟨ho, _, heq⟩ := hstep_L1 K
        have htakeL1 : ((W ++ [e]).take (L + 1)) = W ++ [e] := by
          have : (W ++ [e]).length = L + 1 := by simp [L]
          rw [← this, List.take_length]
        have hC_eq : C₁ (L + 1) = 3 * C_fun L + 2 ^ S := by simp [C₁]
        rw [htakeL1, hC_eq]
        refine ⟨ho, ?_⟩
        simpa only [Nat.succ_eq_add_one, hsum_eq] using heq
    · intro K t ht
      have ht_len : t < L + 1 := by simpa [L] using ht
      have hr_shift : r₁ + 2 ^ ((W ++ [e]).sum + 1) * K = r₀ + 2 ^ (S + 1) * (u + 2 ^ e * K) := by
        rw [hsum_eq, show S + e + 1 = (S + 1) + e by omega, pow_add]
        dsimp [r₁]; ring
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht_len with htL | rfl
      · have hget : (W ++ [e]).get ⟨t, ht⟩ = W.get ⟨t, htL⟩ := List.getElem_append_left htL
        rw [hget, hr_shift]
        exact hstep_W (u + 2 ^ e * K) t htL
      · have hget : (W ++ [e]).get ⟨L, ht⟩ = e := by simp [L]
        rw [hget]
        exact (hstep_L1 K).2.1

/-! ## 4. Middle-Window `2`-adic/`3`-adic Caps & CRT Prime Avoidance (`p ≥ 5`) -/

private lemma multiplicity_le_of_not_dvd {p n k : ℕ} (hp : Nat.Prime p) (hnd : ¬ p ^ (k + 1) ∣ n) :
    multiplicity p n ≤ k := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hgt
  have hle : k + 1 ≤ multiplicity p n := by omega
  exact hnd ((multiplicity_dvd_iff (k + 1) n).mpr (Or.inr hle))

/-- Inside any shrinking block of `N` steps `(3, ..., 3)` (`8 * f (i + 1) = 3 * f i + 1`),
`3^j ∣ (5 * f j - 1)` and `2^(3 * (N - j)) ∣ (5 * f j - 1)` hold uniformly for all `j ≤ N`. -/
private lemma syracuse_block3_congr {f : ℕ → ℕ} {N : ℕ} (hf : ∀ i < N, 8 * f (i + 1) = 3 * f i + 1)
    {j : ℕ} (hj : j ≤ N) :
    (3 : ℤ) ^ j ∣ (5 * (f j : ℤ) - 1) ∧
      (2 : ℤ) ^ (3 * (N - j)) ∣ (5 * (f j : ℤ) - 1) := by
  have hrel : ∀ a b, a ≤ b → b ≤ N →
      (8 : ℤ) ^ (b - a) * (5 * (f b : ℤ) - 1) = (3 : ℤ) ^ (b - a) * (5 * (f a : ℤ) - 1) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hbN
      have hstep : 8 * (f (a + d + 1) : ℤ) = 3 * (f (a + d) : ℤ) + 1 := by
        exact_mod_cast hf (a + d) (by omega)
      have ih' := ih (by omega)
      calc (8 : ℤ) ^ (d + 1) * (5 * (f (a + (d + 1)) : ℤ) - 1)
          = (8 : ℤ) ^ d * (5 * (8 * (f (a + d + 1) : ℤ)) - 8) := by
            rw [Nat.add_assoc]; ring
        _ = (8 : ℤ) ^ d * (5 * (3 * (f (a + d) : ℤ) + 1) - 8) := by rw [hstep]
        _ = 3 * ((8 : ℤ) ^ d * (5 * (f (a + d) : ℤ) - 1)) := by ring
        _ = 3 * ((3 : ℤ) ^ d * (5 * (f a : ℤ) - 1)) := by rw [ih']
        _ = (3 : ℤ) ^ (d + 1) * (5 * (f a : ℤ) - 1) := by ring
  have hL := hrel 0 j (Nat.zero_le j) hj
  rw [Nat.sub_zero] at hL
  have hR := hrel j N hj le_rfl
  have hcop38 : IsCoprime ((3 : ℤ) ^ j) ((8 : ℤ) ^ j) :=
    ((Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := 8)).mpr (by decide)).pow_left.pow_right
  have hcop83 : IsCoprime ((8 : ℤ) ^ (N - j)) ((3 : ℤ) ^ (N - j)) :=
    ((Int.isCoprime_iff_nat_coprime (a := (8 : ℤ)) (b := 3)).mpr (by decide)).pow_left.pow_right
  refine ⟨hcop38.dvd_of_dvd_mul_left ⟨5 * (f 0 : ℤ) - 1, hL⟩, ?_⟩
  have h8dvd : (8 : ℤ) ^ (N - j) ∣ (5 * (f j : ℤ) - 1) :=
    hcop83.dvd_of_dvd_mul_left ⟨5 * (f N : ℤ) - 1, hR.symm⟩
  have h2pow : (2 : ℤ) ^ (3 * (N - j)) = (8 : ℤ) ^ (N - j) := by
    rw [pow_mul]; norm_num
  rwa [h2pow]

/-- Inside any expanding block of `N` stride-3 subblocks `(1, 1, 2)` (`16 * g (i + 1) = 27 * g i + 19`),
`3^(3 * j) ∣ (11 * g j + 19)` and `2^(4 * (N - j)) ∣ (11 * g j + 19)` hold uniformly for `j ≤ N`. -/
private lemma syracuse_block112_congr {g : ℕ → ℕ} {N : ℕ}
    (hg : ∀ i < N, 16 * g (i + 1) = 27 * g i + 19) {j : ℕ} (hj : j ≤ N) :
    (3 : ℤ) ^ (3 * j) ∣ (11 * (g j : ℤ) + 19) ∧
      (2 : ℤ) ^ (4 * (N - j)) ∣ (11 * (g j : ℤ) + 19) := by
  have hrel : ∀ a b, a ≤ b → b ≤ N →
      (16 : ℤ) ^ (b - a) * (11 * (g b : ℤ) + 19) = (27 : ℤ) ^ (b - a) * (11 * (g a : ℤ) + 19) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hbN
      have hstep : 16 * (g (a + d + 1) : ℤ) = 27 * (g (a + d) : ℤ) + 19 := by
        exact_mod_cast hg (a + d) (by omega)
      have ih' := ih (by omega)
      calc (16 : ℤ) ^ (d + 1) * (11 * (g (a + (d + 1)) : ℤ) + 19)
          = (16 : ℤ) ^ d * (11 * (16 * (g (a + d + 1) : ℤ)) + 16 * 19) := by
            rw [Nat.add_assoc]; ring
        _ = (16 : ℤ) ^ d * (11 * (27 * (g (a + d) : ℤ) + 19) + 16 * 19) := by rw [hstep]
        _ = 27 * ((16 : ℤ) ^ d * (11 * (g (a + d) : ℤ) + 19)) := by ring
        _ = 27 * ((27 : ℤ) ^ d * (11 * (g a : ℤ) + 19)) := by rw [ih']
        _ = (27 : ℤ) ^ (d + 1) * (11 * (g a : ℤ) + 19) := by ring
  have hL := hrel 0 j (Nat.zero_le j) hj
  rw [Nat.sub_zero] at hL
  have hR := hrel j N hj le_rfl
  have hcop27 : IsCoprime ((27 : ℤ) ^ j) ((16 : ℤ) ^ j) :=
    ((Int.isCoprime_iff_nat_coprime (a := (27 : ℤ)) (b := 16)).mpr (by decide)).pow_left.pow_right
  have hcop16 : IsCoprime ((16 : ℤ) ^ (N - j)) ((27 : ℤ) ^ (N - j)) :=
    ((Int.isCoprime_iff_nat_coprime (a := (16 : ℤ)) (b := 27)).mpr (by decide)).pow_left.pow_right
  have h27 : (27 : ℤ) ^ j ∣ (11 * (g j : ℤ) + 19) :=
    hcop27.dvd_of_dvd_mul_left ⟨11 * (g 0 : ℤ) + 19, hL⟩
  have h16 : (16 : ℤ) ^ (N - j) ∣ (11 * (g j : ℤ) + 19) :=
    hcop16.dvd_of_dvd_mul_left ⟨11 * (g N : ℤ) + 19, hR.symm⟩
  have h3pow : (3 : ℤ) ^ (3 * j) = (27 : ℤ) ^ j := by rw [pow_mul]; norm_num
  have h2pow : (2 : ℤ) ^ (4 * (N - j)) = (16 : ℤ) ^ (N - j) := by rw [pow_mul]; norm_num
  exact ⟨h3pow ▸ h27, h2pow ▸ h16⟩

/-- Fixed `O(1)` probe bound for primes `p ∈ {2, 3}` (independent of block length `Δ`). -/
noncomputable def smallPrimeCap (probes : List (ℕ × ℤ)) : ℕ :=
  (∑ i : Fin probes.length,
    (multiplicity 2 (Int.natAbs (5 * (probes.get i).2 - 1)) +
     multiplicity 3 (Int.natAbs (5 * (probes.get i).2 - 1)) +
     multiplicity 2 (Int.natAbs (11 * (probes.get i).2 + 19)) +
     multiplicity 3 (Int.natAbs (11 * (probes.get i).2 + 19)))) + 1

private lemma multiplicity_small_shrinking (probes : List (ℕ × ℤ)) (i : Fin probes.length)
    (hp23 : (probes.get i).1 = 2 ∨ (probes.get i).1 = 3)
    {f : ℕ → ℕ} {N j : ℕ} (hf : ∀ u < N, 8 * f (u + 1) = 3 * f u + 1)
    (hlo : smallPrimeCap probes ≤ j) (hhi : j + smallPrimeCap probes ≤ N) :
    multiplicity (probes.get i).1 (Int.natAbs ((f j : ℤ) - (probes.get i).2)) ≤
      smallPrimeCap probes := by
  set M := smallPrimeCap probes
  have hp_prime : Nat.Prime (probes.get i).1 := by
    rcases hp23 with h2 | h3 <;> [exact h2 ▸ Nat.prime_two; exact h3 ▸ Nat.prime_three]
  have ⟨h3_dvd, h2_dvd⟩ := syracuse_block3_congr hf (by omega : j ≤ N)
  have h5c_ne : 5 * (probes.get i).2 - 1 ≠ 0 := by omega
  have hp_not_dvd : ¬ ((probes.get i).1 : ℤ) ^ M ∣ (5 * (probes.get i).2 - 1) := by
    intro hdvd
    have hnat : (probes.get i).1 ^ M ∣ Int.natAbs (5 * (probes.get i).2 - 1) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
      rwa [Int.natAbs_pow, Int.natAbs_natCast] at h1
    have hle : M ≤ multiplicity (probes.get i).1 (Int.natAbs (5 * (probes.get i).2 - 1)) := by
      have : Fact (probes.get i).1.Prime := ⟨hp_prime⟩
      have hmnz : Int.natAbs (5 * (probes.get i).2 - 1) ≠ 0 := Int.natAbs_ne_zero.mpr h5c_ne
      rcases (multiplicity_dvd_iff M _).mp hnat with h0 | hle
      · exact absurd h0 hmnz
      · exact hle
    have hsum : multiplicity (probes.get i).1 (Int.natAbs (5 * (probes.get i).2 - 1)) < M := by
      have hterm_le : ∀ x, x ∈ (Finset.univ : Finset (Fin probes.length)) →
          0 ≤ (fun t : Fin probes.length =>
            multiplicity 2 (Int.natAbs (5 * (probes.get t).2 - 1)) +
            multiplicity 3 (Int.natAbs (5 * (probes.get t).2 - 1)) +
            multiplicity 2 (Int.natAbs (11 * (probes.get t).2 + 19)) +
            multiplicity 3 (Int.natAbs (11 * (probes.get t).2 + 19))) x :=
        fun _ _ => Nat.zero_le _
      have hsingle := Finset.single_le_sum hterm_le (Finset.mem_univ i)
      dsimp only [M, smallPrimeCap]
      rcases hp23 with hp2 | hp3
      · rw [hp2]; omega
      · rw [hp3]; omega
    omega
  have hp_dvd_fx : ((probes.get i).1 : ℤ) ^ M ∣ (5 * (f j : ℤ) - 1) := by
    rcases hp23 with hp2 | hp3
    · rw [hp2]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : M ≤ 3 * (N - j))) h2_dvd
    · rw [hp3]
      exact dvd_trans (pow_dvd_pow (3 : ℤ) (by omega : M ≤ j)) h3_dvd
  have hnot_dvd_diff : ¬ ((probes.get i).1 : ℤ) ^ M ∣ ((f j : ℤ) - (probes.get i).2) := by
    intro hdvd
    have hmul : ((probes.get i).1 : ℤ) ^ M ∣ (5 * ((f j : ℤ) - (probes.get i).2)) :=
      dvd_mul_of_dvd_right hdvd 5
    have hid : 5 * (probes.get i).2 - 1 =
        (5 * (f j : ℤ) - 1) - 5 * ((f j : ℤ) - (probes.get i).2) := by ring
    rw [hid] at hp_not_dvd
    exact hp_not_dvd (dvd_sub hp_dvd_fx hmul)
  have hnat_not_dvd : ¬ (probes.get i).1 ^ (M + 1) ∣ Int.natAbs ((f j : ℤ) - (probes.get i).2) := by
    intro hdiv
    apply hnot_dvd_diff
    have hpow : (probes.get i).1 ^ M ∣ (probes.get i).1 ^ (M + 1) := pow_dvd_pow _ (Nat.le_succ M)
    have hd1 : (probes.get i).1 ^ M ∣ Int.natAbs ((f j : ℤ) - (probes.get i).2) := dvd_trans hpow hdiv
    have hd2 : (((probes.get i).1 ^ M : ℕ) : ℤ) ∣ ((Int.natAbs ((f j : ℤ) - (probes.get i).2) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr hd1
    simpa [Int.natAbs_dvd] using hd2
  exact multiplicity_le_of_not_dvd hp_prime hnat_not_dvd

private lemma multiplicity_small_expanding (probes : List (ℕ × ℤ)) (i : Fin probes.length)
    (hp23 : (probes.get i).1 = 2 ∨ (probes.get i).1 = 3)
    {g : ℕ → ℕ} {N j : ℕ} (hg : ∀ u < N, 16 * g (u + 1) = 27 * g u + 19)
    (hlo : smallPrimeCap probes ≤ j) (hhi : j + smallPrimeCap probes ≤ N) :
    multiplicity (probes.get i).1 (Int.natAbs ((g j : ℤ) - (probes.get i).2)) ≤
      smallPrimeCap probes := by
  set M := smallPrimeCap probes
  have hp_prime : Nat.Prime (probes.get i).1 := by
    rcases hp23 with h2 | h3 <;> [exact h2 ▸ Nat.prime_two; exact h3 ▸ Nat.prime_three]
  have ⟨h3_dvd, h2_dvd⟩ := syracuse_block112_congr hg (by omega : j ≤ N)
  have h11c_ne : 11 * (probes.get i).2 + 19 ≠ 0 := by omega
  have hp_not_dvd : ¬ ((probes.get i).1 : ℤ) ^ M ∣ (11 * (probes.get i).2 + 19) := by
    intro hdvd
    have hnat : (probes.get i).1 ^ M ∣ Int.natAbs (11 * (probes.get i).2 + 19) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
      rwa [Int.natAbs_pow, Int.natAbs_natCast] at h1
    have hle : M ≤ multiplicity (probes.get i).1 (Int.natAbs (11 * (probes.get i).2 + 19)) := by
      have : Fact (probes.get i).1.Prime := ⟨hp_prime⟩
      have hmnz : Int.natAbs (11 * (probes.get i).2 + 19) ≠ 0 := Int.natAbs_ne_zero.mpr h11c_ne
      rcases (multiplicity_dvd_iff M _).mp hnat with h0 | hle
      · exact absurd h0 hmnz
      · exact hle
    have hsum : multiplicity (probes.get i).1 (Int.natAbs (11 * (probes.get i).2 + 19)) < M := by
      have hterm_le : ∀ x, x ∈ (Finset.univ : Finset (Fin probes.length)) →
          0 ≤ (fun t : Fin probes.length =>
            multiplicity 2 (Int.natAbs (5 * (probes.get t).2 - 1)) +
            multiplicity 3 (Int.natAbs (5 * (probes.get t).2 - 1)) +
            multiplicity 2 (Int.natAbs (11 * (probes.get t).2 + 19)) +
            multiplicity 3 (Int.natAbs (11 * (probes.get t).2 + 19))) x :=
        fun _ _ => Nat.zero_le _
      have hsingle := Finset.single_le_sum hterm_le (Finset.mem_univ i)
      dsimp only [M, smallPrimeCap]
      rcases hp23 with hp2 | hp3
      · rw [hp2]; omega
      · rw [hp3]; omega
    omega
  have hp_dvd_gx : ((probes.get i).1 : ℤ) ^ M ∣ (11 * (g j : ℤ) + 19) := by
    rcases hp23 with hp2 | hp3
    · rw [hp2]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : M ≤ 4 * (N - j))) h2_dvd
    · rw [hp3]
      exact dvd_trans (pow_dvd_pow (3 : ℤ) (by omega : M ≤ 3 * j)) h3_dvd
  have hnot_dvd_diff : ¬ ((probes.get i).1 : ℤ) ^ M ∣ ((g j : ℤ) - (probes.get i).2) := by
    intro hdvd
    have hmul : ((probes.get i).1 : ℤ) ^ M ∣ (11 * ((g j : ℤ) - (probes.get i).2)) :=
      dvd_mul_of_dvd_right hdvd 11
    have hid : 11 * (probes.get i).2 + 19 =
        (11 * (g j : ℤ) + 19) - 11 * ((g j : ℤ) - (probes.get i).2) := by ring
    rw [hid] at hp_not_dvd
    exact hp_not_dvd (dvd_sub hp_dvd_gx hmul)
  have hnat_not_dvd : ¬ (probes.get i).1 ^ (M + 1) ∣ Int.natAbs ((g j : ℤ) - (probes.get i).2) := by
    intro hdiv
    apply hnot_dvd_diff
    have hpow : (probes.get i).1 ^ M ∣ (probes.get i).1 ^ (M + 1) := pow_dvd_pow _ (Nat.le_succ M)
    have hd1 : (probes.get i).1 ^ M ∣ Int.natAbs ((g j : ℤ) - (probes.get i).2) := dvd_trans hpow hdiv
    have hd2 : (((probes.get i).1 ^ M : ℕ) : ℤ) ∣ ((Int.natAbs ((g j : ℤ) - (probes.get i).2) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr hd1
    simpa [Int.natAbs_dvd] using hd2
  exact multiplicity_le_of_not_dvd hp_prime hnat_not_dvd

/-- CRT assembly over a nodup list of distinct primes: find `K₀` congruent to `a p` modulo `p ^ V`
for every `p ∈ ps`. -/
private lemma list_chineseRemainder (V : ℕ) (a : ℕ → ℕ) :
    ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
      ∃ K₀ : ℕ, ∀ p ∈ ps, K₀ ≡ a p [MOD p ^ V]
  | [], _, _ => ⟨0, fun _ h => by simp at h⟩
  | p :: ps, hnod, hprimes => by
    rw [List.nodup_cons] at hnod
    have hp_prime : Nat.Prime p := hprimes p (by simp)
    have hps_primes : ∀ u ∈ ps, Nat.Prime u := fun u hu => hprimes u (by simp [hu])
    obtain ⟨K_tail, hK_tail⟩ := list_chineseRemainder V a ps hnod.2 hps_primes
    set M_tail : ℕ := (ps.map (· ^ V)).prod
    have hcop_tail : Nat.Coprime (p ^ V) M_tail := by
      refine Nat.Coprime.pow_left V ?_
      refine Nat.coprime_list_prod_right_iff.mpr ?_
      intro m hm
      rw [List.mem_map] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      refine Nat.Coprime.pow_right V ?_
      have hne : p ≠ u := fun h => hnod.1 (h ▸ hu)
      exact (Nat.coprime_primes hp_prime (hps_primes u hu)).mpr hne
    obtain ⟨K₀, hK_m, hK_p⟩ := Nat.chineseRemainder hcop_tail.symm K_tail (a p)
    refine ⟨K₀, fun u hu => ?_⟩
    rw [List.mem_cons] at hu
    rcases hu with rfl | hu_tail
    · exact hK_p
    · have hdvd : u ^ V ∣ M_tail := by
        dsimp [M_tail]
        exact List.dvd_prod (List.mem_map.mpr ⟨u, hu_tail, rfl⟩)
      exact Nat.ModEq.trans (Nat.ModEq.of_dvd hdvd hK_m) (hK_tail u hu_tail)

/-- Single-prime pigeonhole + global CRT: for `V = Nat.log 2 ((W.length + 1) * probes.length + 1) + 2`,
there exists `K ≥ 2 ^ 28` such that for all `t ≤ W.length` and all `(p, c) ∈ probes` with `5 ≤ p`,
`multiplicity p (Int.natAbs ((iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * K) : ℤ) - c)) ≤ V`. -/
private theorem exists_crt_large_k (W : List ℕ) (r₀ : ℕ) (C_fun : ℕ → ℕ)
    (hlift : ∀ K t, t ≤ W.length →
      (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * K)) % 2 = 1 ∧
      2 ^ ((W.take t).sum) * CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * K) =
        3 ^ t * (r₀ + 2 ^ (W.sum + 1) * K) + C_fun t)
    (probes : List (ℕ × ℤ)) (hprimes : ∀ e ∈ probes, Nat.Prime e.1) :
    let V : ℕ := Nat.log 2 ((W.length + 1) * probes.length + 1) + 2
    ∃ K ≥ 2 ^ 28, ∀ t ≤ W.length, ∀ i : Fin probes.length,
      5 ≤ (probes.get i).1 →
      multiplicity (probes.get i).1
        (Int.natAbs ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * K) : ℤ) - (probes.get i).2)) ≤ V := by
  intro V
  -- For each prime `p ≥ 5`: `2 * ((W.length + 1) * probes.length + 1) < 2 ^ V ≤ p ^ V`!
  have h2V_gt : (W.length + 1) * probes.length < 2 ^ V := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((W.length + 1) * probes.length + 1)
    have h2 : 2 ^ (Nat.log 2 ((W.length + 1) * probes.length + 1) + 1) ≤ 2 ^ V :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h_one_prime : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      ∃ a_p : ℕ, ∀ t ≤ W.length, ∀ i : Fin probes.length,
        ((probes.get i).1 = p) →
        ¬ (p : ℤ) ^ V ∣
          ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * a_p) : ℤ) - (probes.get i).2) := by
    intro p hp hp5
    have hpV_gt : (W.length + 1) * probes.length < p ^ V :=
      lt_of_lt_of_le h2V_gt (Nat.pow_le_pow_left (by omega) V)
    have hbad_le1 : ∀ t ≤ W.length, ∀ i : Fin probes.length,
        ((Finset.range (p ^ V)).filter (fun k =>
          (p : ℤ) ^ V ∣
            ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * k) : ℤ) - (probes.get i).2))).card ≤ 1 := by
      intro t ht i
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have heq1 := (hlift k₁ t ht).2
      have heq2 := (hlift k₂ t ht).2
      set x₁ := CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * k₁)
      set x₂ := CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * k₂)
      have hd1 : (p : ℤ) ^ V ∣ ((2 : ℤ) ^ ((W.take t).sum) * ((x₁ : ℤ) - (probes.get i).2)) :=
        dvd_mul_of_dvd_right hk₁.2 _
      have hd2 : (p : ℤ) ^ V ∣ ((2 : ℤ) ^ ((W.take t).sum) * ((x₂ : ℤ) - (probes.get i).2)) :=
        dvd_mul_of_dvd_right hk₂.2 _
      have hdsub : (p : ℤ) ^ V ∣ ((2 : ℤ) ^ ((W.take t).sum) * (x₁ : ℤ) -
          (2 : ℤ) ^ ((W.take t).sum) * (x₂ : ℤ)) := by
        have hrew : (2 : ℤ) ^ ((W.take t).sum) * (x₁ : ℤ) - (2 : ℤ) ^ ((W.take t).sum) * (x₂ : ℤ) =
            (2 : ℤ) ^ ((W.take t).sum) * ((x₁ : ℤ) - (probes.get i).2) -
            (2 : ℤ) ^ ((W.take t).sum) * ((x₂ : ℤ) - (probes.get i).2) := by ring
        rw [hrew]
        exact dvd_sub hd1 hd2
      have hdiff_eq : (2 : ℤ) ^ ((W.take t).sum) * (x₁ : ℤ) -
          (2 : ℤ) ^ ((W.take t).sum) * (x₂ : ℤ) =
          (3 : ℤ) ^ t * (2 : ℤ) ^ (W.sum + 1) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
        have hx1Z : (2 : ℤ) ^ ((W.take t).sum) * (x₁ : ℤ) =
            (3 : ℤ) ^ t * ((r₀ : ℤ) + (2 : ℤ) ^ (W.sum + 1) * (k₁ : ℤ)) + (C_fun t : ℤ) := by
          exact_mod_cast heq1
        have hx2Z : (2 : ℤ) ^ ((W.take t).sum) * (x₂ : ℤ) =
            (3 : ℤ) ^ t * ((r₀ : ℤ) + (2 : ℤ) ^ (W.sum + 1) * (k₂ : ℤ)) + (C_fun t : ℤ) := by
          exact_mod_cast heq2
        linarith
      rw [hdiff_eq] at hdsub
      have hcop3 : IsCoprime ((p : ℤ) ^ V) ((3 : ℤ) ^ t) := by
        refine IsCoprime.pow ?_
        exact Int.isCoprime_iff_nat_coprime.mpr
          ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
      have hcop2 : IsCoprime ((p : ℤ) ^ V) ((2 : ℤ) ^ (W.sum + 1)) := by
        refine IsCoprime.pow ?_
        exact Int.isCoprime_iff_nat_coprime.mpr
          ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega))
      have hcop32 : IsCoprime ((p : ℤ) ^ V) ((3 : ℤ) ^ t * (2 : ℤ) ^ (W.sum + 1)) :=
        hcop3.mul_right hcop2
      have hdvd_k : (p : ℤ) ^ V ∣ ((k₁ : ℤ) - (k₂ : ℤ)) :=
        hcop32.dvd_of_dvd_mul_left hdsub
      by_cases hk_eq : k₁ = k₂
      · exact hk_eq
      · have hk1_lt : k₁ < p ^ V := hk₁.1
        have hk2_lt : k₂ < p ^ V := hk₂.1
        rcases lt_or_gt_of_ne hk_eq with hlt | hgt
        · have h1 : ((k₂ - k₁ : ℕ) : ℤ) = -((k₁ : ℤ) - (k₂ : ℤ)) := by omega
          have hd : p ^ V ∣ (k₂ - k₁) :=
            Int.ofNat_dvd.mp (by push_cast; rw [h1]; exact dvd_neg.mpr hdvd_k)
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        · have h1 : ((k₁ - k₂ : ℕ) : ℤ) = (k₁ : ℤ) - (k₂ : ℤ) := by omega
          have hd : p ^ V ∣ (k₁ - k₂) :=
            Int.ofNat_dvd.mp (by push_cast; rw [h1]; exact hdvd_k)
          have hle := Nat.le_of_dvd (by omega) hd
          omega
    let bad := (Finset.range (W.length + 1) ×ˢ (Finset.univ : Finset (Fin probes.length))).biUnion
      (fun pti => (Finset.range (p ^ V)).filter (fun k =>
        (p : ℤ) ^ V ∣
          ((CollatzLean.iterSyracuse pti.1 (r₀ + 2 ^ (W.sum + 1) * k) : ℤ) - (probes.get pti.2).2)))
    have hbad_card : bad.card ≤ (W.length + 1) * probes.length := by
      calc bad.card
          ≤ ∑ pti ∈ (Finset.range (W.length + 1) ×ˢ (Finset.univ : Finset (Fin probes.length))),
              ((Finset.range (p ^ V)).filter (fun k =>
                (p : ℤ) ^ V ∣ ((CollatzLean.iterSyracuse pti.1
                  (r₀ + 2 ^ (W.sum + 1) * k) : ℤ) - (probes.get pti.2).2))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _pti ∈ (Finset.range (W.length + 1) ×ˢ (Finset.univ : Finset (Fin probes.length))), 1 := by
            refine Finset.sum_le_sum fun pti hpti => ?_
            rw [Finset.mem_product, Finset.mem_range] at hpti
            exact hbad_le1 pti.1 (by omega) pti.2
        _ = (W.length + 1) * probes.length := by
            simp [Finset.card_product]
    have hsdiff : (Finset.range (p ^ V) \ bad).Nonempty := by
      rw [← Finset.card_pos]
      have hcard := Finset.card_sdiff_add_card_inter (Finset.range (p ^ V)) bad
      have hle_inter : (Finset.range (p ^ V) ∩ bad).card ≤ bad.card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_range] at hcard
      omega
    obtain ⟨a_p, ha_mem⟩ := hsdiff
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion] at ha_mem
    refine ⟨a_p, fun t ht i _ hdvd => ha_mem.2 ⟨(t, i),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_mem.1, hdvd⟩⟩⟩
  classical
  let a_fn : ℕ → ℕ := fun p =>
    if h : Nat.Prime p ∧ 5 ≤ p then Classical.choose (h_one_prime p h.1 h.2) else 0
  let ps : List ℕ := ((probes.map Prod.fst).filter (5 ≤ ·)).dedup
  have hps_nod : ps.Nodup := List.nodup_dedup _
  have hps_primes : ∀ p ∈ ps, Nat.Prime p := by
    intro p hp
    dsimp only [ps] at hp
    rw [List.mem_dedup, List.mem_filter, List.mem_map] at hp
    obtain ⟨⟨e, he, rfl⟩, _⟩ := hp
    exact hprimes e he
  obtain ⟨K₀, hK₀⟩ := list_chineseRemainder V a_fn ps hps_nod hps_primes
  set M_all : ℕ := (ps.map (· ^ V)).prod
  have hone_le_prod : ∀ l : List ℕ, (∀ m ∈ l, 1 ≤ m) → 1 ≤ l.prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons]
      exact Nat.succ_le_of_lt (Nat.mul_pos (hl x (by simp)) (ih (fun m hm => hl m (by simp [hm]))))
  have hM_pos : 1 ≤ M_all := by
    dsimp [M_all]
    refine hone_le_prod _ fun m hm => ?_
    rw [List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact Nat.one_le_pow V p (hps_primes p hp).pos
  refine ⟨K₀ + M_all * 2 ^ 28, by nlinarith, fun t ht i hi5 => ?_⟩
  set p := (probes.get i).1
  set c := (probes.get i).2
  have hp_prime : Nat.Prime p := hprimes (probes.get i) (List.get_mem _ _)
  have hp_mem : p ∈ ps := by
    dsimp only [ps]
    rw [List.mem_dedup, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨probes.get i, List.get_mem _ _, rfl⟩, by simpa [p] using hi5⟩
  have hcongr_K : K₀ + M_all * 2 ^ 28 ≡ a_fn p [MOD p ^ V] := by
    have hdvd : p ^ V ∣ M_all := List.dvd_prod (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)
    rcases hdvd with ⟨q0, hq0⟩
    have hmod : K₀ + M_all * 2 ^ 28 ≡ K₀ [MOD p ^ V] := by
      rw [hq0, show K₀ + p ^ V * q0 * 2 ^ 28 = K₀ + (q0 * 2 ^ 28) * p ^ V by ring]
      exact Nat.add_mul_mod_self_right K₀ (q0 * 2 ^ 28) (p ^ V)
    exact Nat.ModEq.trans hmod (hK₀ p hp_mem)
  have ha_spec := Classical.choose_spec (h_one_prime p hp_prime hi5) t ht i rfl
  have ha_fn_eq : a_fn p = Classical.choose (h_one_prime p hp_prime hi5) := by
    simp only [a_fn, hp_prime, hi5, and_self, ↓reduceDIte]
  rw [← ha_fn_eq] at ha_spec
  -- Since `K ≡ a_fn p [MOD p^V]`, `2^(W.take t).sum * (x_K - x_a) ≡ 0 [MOD p^V]`, hence `¬ p^V ∣ (x_K - c)`!
  have hnot_dvdV : ¬ (p : ℤ) ^ V ∣
      ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) - c) := by
    intro hdvd_K
    apply ha_spec
    have heqK := (hlift (K₀ + M_all * 2 ^ 28) t ht).2
    have heqa := (hlift (a_fn p) t ht).2
    have hK_modZ : (p : ℤ) ^ V ∣ ((K₀ + M_all * 2 ^ 28 : ℤ) - (a_fn p : ℤ)) := by
      exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hcongr_K.symm)
    have h2K : (p : ℤ) ^ V ∣ ((2 : ℤ) ^ ((W.take t).sum) *
        ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) - c)) :=
      dvd_mul_of_dvd_right hdvd_K _
    have h2diff : (p : ℤ) ^ V ∣ ((2 : ℤ) ^ ((W.take t).sum) *
        ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) -
         (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (a_fn p)) : ℤ))) := by
      have h1 : ((2 : ℤ) ^ ((W.take t).sum) *
          (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) -
          (2 : ℤ) ^ ((W.take t).sum) *
          (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (a_fn p)) : ℤ)) =
          (3 : ℤ) ^ t * (2 : ℤ) ^ (W.sum + 1) *
            ((K₀ + M_all * 2 ^ 28 : ℤ) - (a_fn p : ℤ)) := by
        have hK' : (2 : ℤ) ^ ((W.take t).sum) *
            (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) =
            (3 : ℤ) ^ t * ((r₀ : ℤ) + (2 : ℤ) ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28 : ℤ)) +
              (C_fun t : ℤ) := by exact_mod_cast heqK
        have ha' : (2 : ℤ) ^ ((W.take t).sum) *
            (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (a_fn p)) : ℤ) =
            (3 : ℤ) ^ t * ((r₀ : ℤ) + (2 : ℤ) ^ (W.sum + 1) * (a_fn p : ℤ)) +
              (C_fun t : ℤ) := by exact_mod_cast heqa
        linarith
      have hsub_eq : (2 : ℤ) ^ ((W.take t).sum) *
          ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) -
           (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (a_fn p)) : ℤ)) =
          (3 : ℤ) ^ t * (2 : ℤ) ^ (W.sum + 1) *
            ((K₀ + M_all * 2 ^ 28 : ℤ) - (a_fn p : ℤ)) := by
        linarith
      rw [hsub_eq]
      exact dvd_mul_of_dvd_right hK_modZ _
    have h2a : (p : ℤ) ^ V ∣ ((2 : ℤ) ^ ((W.take t).sum) *
        ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (a_fn p)) : ℤ) - c)) := by
      have hid : (2 : ℤ) ^ ((W.take t).sum) *
          ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (a_fn p)) : ℤ) - c) =
          (2 : ℤ) ^ ((W.take t).sum) *
            ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) - c) -
          (2 : ℤ) ^ ((W.take t).sum) *
            ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) -
             (CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (a_fn p)) : ℤ)) := by ring
      rw [hid]
      exact dvd_sub h2K h2diff
    have hcop2 : IsCoprime ((p : ℤ) ^ V) ((2 : ℤ) ^ ((W.take t).sum)) :=
      IsCoprime.pow (Int.isCoprime_iff_nat_coprime.mpr
        ((Nat.coprime_primes hp_prime Nat.prime_two).mpr (by omega)))
    exact hcop2.dvd_of_dvd_mul_left h2a
  have hnat_not : ¬ p ^ (V + 1) ∣ Int.natAbs
      ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) - c) := by
    intro hdvd
    apply hnot_dvdV
    have hd1 : p ^ V ∣ Int.natAbs
        ((CollatzLean.iterSyracuse t (r₀ + 2 ^ (W.sum + 1) * (K₀ + M_all * 2 ^ 28)) : ℤ) - c) :=
      dvd_trans (pow_dvd_pow p (Nat.le_succ V)) hdvd
    have hd2 := Int.ofNat_dvd.mpr hd1
    simpa [Int.natAbs_dvd] using hd2
  exact multiplicity_le_of_not_dvd hp_prime hnat_not

/-! ## 5. The `R`-Pair Spliced Mirror Barrier Theorem (`B-54`) -/

private def shrinkBlock (M Δ : ℕ) : List ℕ := List.replicate (2 * M + Δ) 3
private def expandUnit : List ℕ := [1, 1, 2]
private def expandBlock (M Δ : ℕ) : List ℕ := (List.replicate (2 * M + Δ) expandUnit).flatten
private def pairBlock (M Δ : ℕ) : List ℕ := shrinkBlock M Δ ++ expandBlock M Δ
private def splicedWord (R M Δ : ℕ) : List ℕ := (List.replicate R (pairBlock M Δ)).flatten

private lemma shrinkBlock_length (M Δ : ℕ) : (shrinkBlock M Δ).length = 2 * M + Δ := by
  simp [shrinkBlock]

private lemma expandBlock_length (M Δ : ℕ) : (expandBlock M Δ).length = 3 * (2 * M + Δ) := by
  simp [expandBlock, expandUnit]; ring

private lemma pairBlock_length (M Δ : ℕ) : (pairBlock M Δ).length = 4 * (2 * M + Δ) := by
  simp [pairBlock, shrinkBlock_length, expandBlock_length]; ring

private lemma splicedWord_length (R M Δ : ℕ) :
    (splicedWord R M Δ).length = R * (4 * (2 * M + Δ)) := by
  simp [splicedWord, pairBlock_length]

private lemma splicedWord_ge_one (R M Δ : ℕ) : ∀ e ∈ splicedWord R M Δ, 1 ≤ e := by
  intro e he
  rw [splicedWord, List.mem_flatten] at he
  obtain ⟨blk, hblk, he_blk⟩ := he
  rw [List.mem_replicate] at hblk
  rw [hblk.2, pairBlock, List.mem_append] at he_blk
  rcases he_blk with he_s | he_e
  · rw [shrinkBlock, List.mem_replicate] at he_s
    omega
  · rw [expandBlock, List.mem_flatten] at he_e
    obtain ⟨u, hu, he_u⟩ := he_e
    rw [List.mem_replicate] at hu
    rw [hu.2] at he_u
    simp only [expandUnit, List.mem_cons, List.not_mem_nil, or_false] at he_u
    omega

private lemma antitone_fin_pigeonhole {R : ℕ} (f : ℕ → Fin R)
    (hmono : ∀ t, (f (t + 1)).val ≤ (f t).val) (a step : ℕ) :
    ∃ k < R, f (a + k * step) = f (a + (k + 1) * step) := by
  by_contra hno
  push Not at hno
  have hdec : ∀ m ≤ R, (f (a + m * step)).val + m ≤ (f a).val := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt_step : (f (a + (m + 1) * step)).val ≤ (f (a + m * step)).val := by
        have hge : ∀ d, (f (a + m * step + d)).val ≤ (f (a + m * step)).val := by
          intro d
          induction d with
          | zero => simp
          | succ d ihd => exact le_trans (hmono _) ihd
        have heq : a + (m + 1) * step = a + m * step + step := by ring
        rw [heq]; exact hge step
      have hne : f (a + m * step) ≠ f (a + (m + 1) * step) := fun heq => hno m (by omega) heq
      have hval_ne : (f (a + (m + 1) * step)).val ≠ (f (a + m * step)).val :=
        fun hv => hne (Fin.ext hv.symm)
      have ih' := ih (by omega)
      omega
  have hR_bound := hdec R le_rfl
  have hf_lt : (f a).val < R := (f a).isLt
  omega

private lemma antitone_const_on_interval {R : ℕ} (f : ℕ → Fin R)
    (hmono : ∀ t, (f (t + 1)).val ≤ (f t).val) {a b : ℕ} (_hab : a ≤ b) (heq : f a = f b) :
    ∀ t, a ≤ t → t ≤ b → f t = f a := by
  intro t hat htb
  have hdrop : ∀ u v, u ≤ v → (f v).val ≤ (f u).val := by
    intro u v huv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
    clear huv
    induction d with
    | zero => simp
    | succ d ih => exact le_trans (hmono _) ih
  have h1 : (f t).val ≤ (f a).val := hdrop a t hat
  have h2 : (f b).val ≤ (f t).val := hdrop t b htb
  have heqv : (f a).val = (f b).val := congrArg Fin.val heq
  exact Fin.ext (by omega)

private lemma sum_take_le : ∀ (W : List ℕ) (t : ℕ), (W.take t).sum ≤ W.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, t + 1 => by
    simp only [List.take_succ_cons, List.sum_cons]
    exact Nat.add_le_add_left (sum_take_le xs t) x

private lemma list_getElem_flatten_replicate {α : Type*} (L : List α) {n : ℕ}
    (k j : ℕ) (hk : k < n) (hj : j < L.length)
    (hlt : k * L.length + j < ((List.replicate n L).flatten).length) :
    ((List.replicate n L).flatten)[k * L.length + j]'hlt = L[j]'hj := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_succ, List.flatten_cons]
      exact List.getElem_append_left hj
    | succ k' =>
      have hsub_lt : k' * L.length + j < ((List.replicate n L).flatten).length := by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at hlt ⊢
        nlinarith
      have hsub : ((List.replicate (n + 1) L).flatten)[(k' + 1) * L.length + j]'hlt =
          ((List.replicate n L).flatten)[k' * L.length + j]'hsub_lt := by
        simp only [List.replicate_succ, List.flatten_cons]
        have hidx : (k' + 1) * L.length + j = L.length + (k' * L.length + j) := by ring
        have hlen_le : L.length ≤ (k' + 1) * L.length + j := by nlinarith
        have hr := List.getElem_append_right (as := L) (bs := (List.replicate n L).flatten) hlen_le
          (h₂ := by simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
            smul_eq_mul, List.replicate_succ, List.flatten_cons, List.length_append] at hlt ⊢; exact hlt)
        exact hr.trans (by congr 1; omega)
      rw [hsub]
      exact ih k' (by omega) hsub_lt

private lemma expandBlock_getElem_mod3 (M Δ i : ℕ) (hi : i < 2 * M + Δ) :
    (expandBlock M Δ)[3 * i]'(by rw [expandBlock_length]; omega) = 1 ∧
    (expandBlock M Δ)[3 * i + 1]'(by rw [expandBlock_length]; omega) = 1 ∧
    (expandBlock M Δ)[3 * i + 2]'(by rw [expandBlock_length]; omega) = 2 := by
  have h1 : (expandBlock M Δ)[i * expandUnit.length + 0]'(by
      simp [expandBlock, expandUnit]; omega) = expandUnit[0]'(by decide) :=
    list_getElem_flatten_replicate expandUnit i 0 hi (by decide) _
  have h2 : (expandBlock M Δ)[i * expandUnit.length + 1]'(by
      simp [expandBlock, expandUnit]; omega) = expandUnit[1]'(by decide) :=
    list_getElem_flatten_replicate expandUnit i 1 hi (by decide) _
  have h3 : (expandBlock M Δ)[i * expandUnit.length + 2]'(by
      simp [expandBlock, expandUnit]; omega) = expandUnit[2]'(by decide) :=
    list_getElem_flatten_replicate expandUnit i 2 hi (by decide) _
  exact ⟨by simpa [expandUnit, Nat.mul_comm] using h1,
    by simpa [expandUnit, Nat.mul_comm] using h2,
    by simpa [expandUnit, Nat.mul_comm] using h3⟩

private lemma splicedWord_getElem_shrink (R M Δ k i : ℕ) (hk : k < R) (hi : i < 2 * M + Δ)
    (hlt : k * (4 * (2 * M + Δ)) + i < (splicedWord R M Δ).length) :
    (splicedWord R M Δ)[k * (4 * (2 * M + Δ)) + i]'hlt = 3 := by
  have hlenP : (pairBlock M Δ).length = 4 * (2 * M + Δ) := pairBlock_length M Δ
  have h1 := list_getElem_flatten_replicate (pairBlock M Δ) k i hk (by rw [hlenP]; omega)
    (by simpa [splicedWord, hlenP] using hlt)
  have h2 : (pairBlock M Δ)[i]'(by rw [hlenP]; omega) =
      (shrinkBlock M Δ)[i]'(by rw [shrinkBlock_length]; exact hi) := by
    dsimp [pairBlock]
    exact List.getElem_append_left (by rw [shrinkBlock_length]; exact hi)
  have h3 : (shrinkBlock M Δ)[i]'(by rw [shrinkBlock_length]; exact hi) = 3 := by
    simp [shrinkBlock]
  simpa [splicedWord, hlenP] using h1.trans (h2.trans h3)

private lemma splicedWord_getElem_expand (R M Δ k i : ℕ) (hk : k < R) (hi : i < 2 * M + Δ) :
    let base := k * (4 * (2 * M + Δ)) + (2 * M + Δ) + 3 * i
    (splicedWord R M Δ)[base]'(by
      rw [splicedWord_length]
      have hk1 : k + 1 ≤ R := hk
      have hsucc : (k + 1) * (4 * (2 * M + Δ)) = k * (4 * (2 * M + Δ)) + 4 * (2 * M + Δ) :=
        Nat.succ_mul k _
      have h1 : base < (k + 1) * (4 * (2 * M + Δ)) := by dsimp [base]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hk1)) = 1 ∧
    (splicedWord R M Δ)[base + 1]'(by
      rw [splicedWord_length]
      have hk1 : k + 1 ≤ R := hk
      have hsucc : (k + 1) * (4 * (2 * M + Δ)) = k * (4 * (2 * M + Δ)) + 4 * (2 * M + Δ) :=
        Nat.succ_mul k _
      have h1 : base + 1 < (k + 1) * (4 * (2 * M + Δ)) := by dsimp [base]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hk1)) = 1 ∧
    (splicedWord R M Δ)[base + 2]'(by
      rw [splicedWord_length]
      have hk1 : k + 1 ≤ R := hk
      have hsucc : (k + 1) * (4 * (2 * M + Δ)) = k * (4 * (2 * M + Δ)) + 4 * (2 * M + Δ) :=
        Nat.succ_mul k _
      have h1 : base + 2 < (k + 1) * (4 * (2 * M + Δ)) := by dsimp [base]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hk1)) = 2 := by
  intro base
  have he := expandBlock_getElem_mod3 M Δ i hi
  have hlenP : (pairBlock M Δ).length = 4 * (2 * M + Δ) := pairBlock_length M Δ
  have hk1 : k + 1 ≤ R := hk
  have hsucc : (k + 1) * (4 * (2 * M + Δ)) = k * (4 * (2 * M + Δ)) + 4 * (2 * M + Δ) :=
    Nat.succ_mul k _
  have htot0 : k * (pairBlock M Δ).length + ((2 * M + Δ) + 3 * i) <
      ((List.replicate R (pairBlock M Δ)).flatten).length := by
    change k * (pairBlock M Δ).length + ((2 * M + Δ) + 3 * i) < (splicedWord R M Δ).length
    rw [splicedWord_length, hlenP]
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ hk1)
  have htot1 : k * (pairBlock M Δ).length + ((2 * M + Δ) + (3 * i + 1)) <
      ((List.replicate R (pairBlock M Δ)).flatten).length := by
    change k * (pairBlock M Δ).length + ((2 * M + Δ) + (3 * i + 1)) < (splicedWord R M Δ).length
    rw [splicedWord_length, hlenP]
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ hk1)
  have htot2 : k * (pairBlock M Δ).length + ((2 * M + Δ) + (3 * i + 2)) <
      ((List.replicate R (pairBlock M Δ)).flatten).length := by
    change k * (pairBlock M Δ).length + ((2 * M + Δ) + (3 * i + 2)) < (splicedWord R M Δ).length
    rw [splicedWord_length, hlenP]
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ hk1)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := list_getElem_flatten_replicate (pairBlock M Δ) k ((2 * M + Δ) + 3 * i) hk
      (by rw [hlenP]; omega) htot0
    have h2 : (pairBlock M Δ)[(2 * M + Δ) + 3 * i]'(by rw [hlenP]; omega) =
        (expandBlock M Δ)[3 * i]'(by rw [expandBlock_length]; omega) := by
      dsimp [pairBlock]
      have h1_le : (shrinkBlock M Δ).length ≤ (2 * M + Δ) + 3 * i := by
        rw [shrinkBlock_length]; omega
      have h2_lt : (2 * M + Δ) + 3 * i < (shrinkBlock M Δ ++ expandBlock M Δ).length := by
        rw [List.length_append, shrinkBlock_length, expandBlock_length]; omega
      have hr := List.getElem_append_right (as := shrinkBlock M Δ) (bs := expandBlock M Δ)
        h1_le (h₂ := h2_lt)
      exact hr.trans (by congr 1; simp [shrinkBlock_length])
    simpa [splicedWord, base, hlenP, Nat.add_assoc] using h1.trans (h2.trans he.1)
  · have h1 := list_getElem_flatten_replicate (pairBlock M Δ) k ((2 * M + Δ) + (3 * i + 1)) hk
      (by rw [hlenP]; omega) htot1
    have h2 : (pairBlock M Δ)[(2 * M + Δ) + (3 * i + 1)]'(by rw [hlenP]; omega) =
        (expandBlock M Δ)[3 * i + 1]'(by rw [expandBlock_length]; omega) := by
      dsimp [pairBlock]
      have h1_le : (shrinkBlock M Δ).length ≤ (2 * M + Δ) + (3 * i + 1) := by
        rw [shrinkBlock_length]; omega
      have h2_lt : (2 * M + Δ) + (3 * i + 1) < (shrinkBlock M Δ ++ expandBlock M Δ).length := by
        rw [List.length_append, shrinkBlock_length, expandBlock_length]; omega
      have hr := List.getElem_append_right (as := shrinkBlock M Δ) (bs := expandBlock M Δ)
        h1_le (h₂ := h2_lt)
      exact hr.trans (by congr 1; simp [shrinkBlock_length])
    simpa [splicedWord, base, hlenP, Nat.add_assoc] using h1.trans (h2.trans he.2.1)
  · have h1 := list_getElem_flatten_replicate (pairBlock M Δ) k ((2 * M + Δ) + (3 * i + 2)) hk
      (by rw [hlenP]; omega) htot2
    have h2 : (pairBlock M Δ)[(2 * M + Δ) + (3 * i + 2)]'(by rw [hlenP]; omega) =
        (expandBlock M Δ)[3 * i + 2]'(by rw [expandBlock_length]; omega) := by
      dsimp [pairBlock]
      have h1_le : (shrinkBlock M Δ).length ≤ (2 * M + Δ) + (3 * i + 2) := by
        rw [shrinkBlock_length]; omega
      have h2_lt : (2 * M + Δ) + (3 * i + 2) < (shrinkBlock M Δ ++ expandBlock M Δ).length := by
        rw [List.length_append, shrinkBlock_length, expandBlock_length]; omega
      have hr := List.getElem_append_right (as := shrinkBlock M Δ) (bs := expandBlock M Δ)
        h1_le (h₂ := h2_lt)
      exact hr.trans (by congr 1; simp [shrinkBlock_length])
    simpa [splicedWord, base, hlenP, Nat.add_assoc] using h1.trans (h2.trans he.2.2)

private lemma two_mul_le_two_pow_two_mul : ∀ u : ℕ, 2 ≤ u → (u + 1) * (2 * u) < 2 ^ (2 * u)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | u + 3, _ => by
    have ih := two_mul_le_two_pow_two_mul (u + 2) (by omega)
    have hexp : 2 ^ (2 * (u + 3)) = 4 * 2 ^ (2 * (u + 2)) := by
      rw [show 2 * (u + 3) = 2 * (u + 2) + 2 by omega, pow_add]; ring
    rw [hexp]
    nlinarith

/-- **Barrier `B-54`: Nashida–Merle Staged Valuation "Mirror Barrier" (`[nashida2026]`,
`[merle-mirror2026]`).** Even without assuming any lower bound on negative-slope stages, NO
finite-stage `p`-adic valuation + logarithm ranking certificate can decrease everywhere on odd
integers `n > 2 ^ 28`. -/
theorem staged_valuation_mirror_barrier
    (R : ℕ) (hR : 1 ≤ R)
    (probes : List (ℕ × ℤ)) (hprimes : ∀ e ∈ probes, Nat.Prime e.1)
    (stage : ℕ → Fin R)
    (α : Fin R → ℝ)
    (β : Fin R → Fin probes.length → ℝ)
    (g : Fin R → ℕ → ℝ) (B : ℝ) (hB : ∀ s n, |g s n| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ¬ IsValidStagedCertAbove (2 ^ 28) R probes stage α β g ε := by
  intro hvalid
  set M : ℕ := smallPrimeCap probes
  set W_β : ℝ := ∑ i : Fin probes.length, ∑ s : Fin R, |β s i|
  have hW_nn : 0 ≤ W_β :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => abs_nonneg _
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g ⟨0, hR⟩ 0)) (hB ⟨0, hR⟩ 0)
  set C_lin : ℕ := (4 * R * probes.length + R * (8 * M + 1) * probes.length + 2)
  set A_c : ℕ := Nat.log 2 C_lin + 4
  have hm_exists : ∃ m : ℕ, 1 ≤ m ∧
      2 * (W_β * ((M : ℝ) + (m : ℝ) + (A_c : ℝ)) + 2 * B) < ((2 ^ m : ℕ) : ℝ) * ε := by
    obtain ⟨u, hu⟩ := exists_nat_gt ((2 * (W_β * ((M : ℝ) + (A_c : ℝ)) + 2 * B) + 4 * W_β + 1) / ε + 4)
    have hu2 : 2 ≤ u := by
      have : (0 : ℝ) ≤ (2 * (W_β * ((M : ℝ) + (A_c : ℝ)) + 2 * B) + 4 * W_β + 1) / ε := by positivity
      have : (4 : ℝ) < (u : ℝ) := lt_of_le_of_lt (by linarith) hu
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (u : ℝ))
    refine ⟨2 * u, by omega, ?_⟩
    have hpow := two_mul_le_two_pow_two_mul u hu2
    have hpowR : ((u : ℝ) + 1) * (2 * (u : ℝ)) < ((2 ^ (2 * u) : ℕ) : ℝ) := by exact_mod_cast hpow
    have hpow_exp : ((u : ℝ) + 1) * (2 * (u : ℝ)) = (u : ℝ) * (2 * (u : ℝ)) + 2 * (u : ℝ) := by ring
    have huR : (2 * (W_β * ((M : ℝ) + (A_c : ℝ)) + 2 * B) + 4 * W_β + 1) / ε + 4 < (u : ℝ) := hu
    have hu_eps : 2 * (W_β * ((M : ℝ) + (A_c : ℝ)) + 2 * B) + 4 * W_β + 1 < (u : ℝ) * ε := by
      have h1 : (2 * (W_β * ((M : ℝ) + (A_c : ℝ)) + 2 * B) + 4 * W_β + 1) / ε < (u : ℝ) := by linarith
      exact (div_lt_iff₀ hε).mp h1
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have hWMA_nn : 0 ≤ W_β * ((M : ℝ) + (A_c : ℝ)) := by positivity
    have hu_pow_ge1 : (u : ℝ) * (2 * (u : ℝ)) ≤ ((2 ^ (2 * u) : ℕ) : ℝ) := by linarith
    have hW_step : 2 * W_β * (2 * (u : ℝ)) ≤ (u : ℝ) * (2 * (u : ℝ)) * ε := by
      have hW2 : 2 * W_β ≤ (u : ℝ) * ε := by linarith
      have h2u_nn : 0 ≤ 2 * (u : ℝ) := by linarith
      linarith [mul_le_mul_of_nonneg_right hW2 h2u_nn,
        show (u : ℝ) * ε * (2 * (u : ℝ)) = (u : ℝ) * (2 * (u : ℝ)) * ε by ring]
    have hC_step : 2 * (W_β * ((M : ℝ) + (A_c : ℝ)) + 2 * B) < (u : ℝ) * ε := by linarith
    have hcombined : 2 * (W_β * ((M : ℝ) + ((2 * u : ℕ) : ℝ) + (A_c : ℝ)) + 2 * B) <
        ((u : ℝ) + (u : ℝ) * (2 * (u : ℝ))) * ε := by
      push_cast
      linarith
    have hsum_le : (u : ℝ) + (u : ℝ) * (2 * (u : ℝ)) ≤ ((2 ^ (2 * u) : ℕ) : ℝ) := by
      linarith
    have hle_mul : ((u : ℝ) + (u : ℝ) * (2 * (u : ℝ))) * ε ≤ ((2 ^ (2 * u) : ℕ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hsum_le hε.le
    exact lt_of_lt_of_le hcombined hle_mul
  obtain ⟨m, hm1, hm_ineq⟩ := hm_exists
  set Δ : ℕ := 2 ^ m
  have hΔ1 : 1 ≤ Δ := Nat.one_le_pow m 2 (by decide)
  set W : List ℕ := splicedWord R M Δ
  obtain ⟨r₀, C_fun, _, _, hlift, hstep_W⟩ := exists_syracuse_word_lift W (splicedWord_ge_one R M Δ)
  obtain ⟨K, hK28, hCRT⟩ := exists_crt_large_k W r₀ C_fun hlift probes hprimes
  set x₀ : ℕ := r₀ + 2 ^ (W.sum + 1) * K
  set seq : ℕ → ℕ := fun t => CollatzLean.iterSyracuse t x₀
  have hodd_seq : ∀ t ≤ W.length, (seq t) % 2 = 1 := fun t ht => (hlift K t ht).1
  have hgt_seq : ∀ t ≤ W.length, 2 ^ 28 < seq t := by
    intro t ht
    have heq := (hlift K t ht).2
    have htake_le : (W.take t).sum ≤ W.sum := sum_take_le W t
    have h2le : 2 ^ ((W.take t).sum) * seq t ≥ 2 ^ ((W.take t).sum) * (2 * K) := by
      calc 2 ^ ((W.take t).sum) * seq t = 3 ^ t * x₀ + C_fun t := heq
        _ ≥ 1 * x₀ := by have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide); nlinarith
        _ ≥ 2 ^ (W.sum + 1) * K := by dsimp [x₀]; omega
        _ = 2 ^ W.sum * (2 * K) := by rw [pow_succ']; ring
        _ ≥ 2 ^ ((W.take t).sum) * (2 * K) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htake_le)
    have h2pos : 0 < 2 ^ ((W.take t).sum) := pow_pos (by decide) _
    have hle_seq : 2 * K ≤ seq t := Nat.le_of_mul_le_mul_left h2le h2pos
    omega
  set V : ℕ := Nat.log 2 ((W.length + 1) * probes.length + 1) + 2
  have hV_le : V ≤ m + A_c := by
    have hW_len : W.length = R * (4 * (2 * M + Δ)) := splicedWord_length R M Δ
    have hprod_le : (W.length + 1) * probes.length + 1 ≤ Δ * C_lin := by
      rw [hW_len]
      have hterm1 : 8 * R * M * probes.length * 1 ≤ 8 * R * M * probes.length * Δ :=
        Nat.mul_le_mul_left _ hΔ1
      have hterm2 : probes.length * 1 ≤ probes.length * Δ := Nat.mul_le_mul_left _ hΔ1
      have hterm3 : 1 ≤ Δ := hΔ1
      dsimp [C_lin]
      calc (R * (4 * (2 * M + Δ)) + 1) * probes.length + 1
          = 4 * R * Δ * probes.length + 8 * R * M * probes.length * 1 + probes.length * 1 + 1 := by ring
        _ ≤ 4 * R * Δ * probes.length + 8 * R * M * probes.length * Δ + probes.length * Δ + Δ := by
            linarith [hterm1, hterm2, hterm3]
        _ ≤ Δ * (4 * R * probes.length + R * (8 * M + 1) * probes.length + 2) := by
            have hR_le : R * probes.length ≥ 0 := Nat.zero_le _
            nlinarith [hΔ1]
    have hlog_prod : Nat.log 2 ((W.length + 1) * probes.length + 1) ≤ m + Nat.log 2 C_lin + 1 := by
      have h1 : Nat.log 2 ((W.length + 1) * probes.length + 1) ≤ Nat.log 2 (2 ^ m * C_lin) :=
        Nat.log_mono_right hprod_le
      have hC_pos : 1 ≤ C_lin := by dsimp [C_lin]; omega
      have h2 : Nat.log 2 (2 ^ m * C_lin) ≤ m + Nat.log 2 C_lin + 1 := by
        have hlt_C : C_lin < 2 ^ (Nat.log 2 C_lin + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) C_lin
        have hmul_lt : 2 ^ m * C_lin < 2 ^ (m + Nat.log 2 C_lin + 1) := by
          rw [show m + Nat.log 2 C_lin + 1 = m + (Nat.log 2 C_lin + 1) by omega, pow_add]
          exact Nat.mul_lt_mul_of_pos_left hlt_C (pow_pos (by decide) m)
        exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hmul_lt)
      exact le_trans h1 h2
    dsimp [V, A_c]
    omega
  let f : ℕ → Fin R := fun t => if t ≤ W.length then stage (seq t) else stage (seq W.length)
  have hf_mono : ∀ t, (f (t + 1)).val ≤ (f t).val := by
    intro t
    by_cases ht1 : t + 1 ≤ W.length
    · have ht : t ≤ W.length := by omega
      simp only [f, ht1, ht, ↓reduceIte]
      have hstep_seq : seq (t + 1) = CollatzLean.syracuseStep (seq t) := by
        dsimp [seq]; rw [CollatzLean.iterSyracuse_add]; rfl
      rw [hstep_seq]
      exact (hvalid (seq t) (hgt_seq t ht) (hodd_seq t ht)).1
    · by_cases ht : t ≤ W.length
      · have heq : t = W.length := by omega
        subst heq
        simp [f]
      · simp [f, ht1, ht]
  set P : ℕ := 4 * (2 * M + Δ)
  have hP1 : 1 ≤ P := by omega
  obtain ⟨k, hkR, hk_eq⟩ := antitone_fin_pigeonhole f hf_mono 0 P
  rw [zero_add, zero_add] at hk_eq
  have hk_end_le : (k + 1) * P ≤ W.length := by
    rw [splicedWord_length]; exact Nat.mul_le_mul_right P hkR
  set s : Fin R := f (k * P)
  have hf_const : ∀ t, k * P ≤ t → t ≤ (k + 1) * P → stage (seq t) = s := by
    intro t h1 h2
    have hft := antitone_const_on_interval f hf_mono (by nlinarith) hk_eq t h1 h2
    have htW : t ≤ W.length := le_trans h2 hk_end_le
    have hkW : k * P ≤ W.length := le_trans (by nlinarith) hk_end_le
    simpa [f, htW, hkW, s] using hft
  have hval_bound_of_small : ∀ (t : ℕ), t ≤ W.length →
      (∀ i : Fin probes.length, (probes.get i).1 = 2 ∨ (probes.get i).1 = 3 →
        multiplicity (probes.get i).1 (Int.natAbs ((seq t : ℤ) - (probes.get i).2)) ≤ M) →
      |(∑ i : Fin probes.length, β s i *
          (multiplicity (probes.get i).1 (Int.natAbs ((seq t : ℤ) - (probes.get i).2)) : ℝ))| ≤
        W_β * ((M : ℝ) + (m : ℝ) + (A_c : ℝ)) := by
    intro t ht hsmall
    calc |∑ i : Fin probes.length, β s i *
            (multiplicity (probes.get i).1 (Int.natAbs ((seq t : ℤ) - (probes.get i).2)) : ℝ)|
        ≤ ∑ i : Fin probes.length, |β s i *
            (multiplicity (probes.get i).1 (Int.natAbs ((seq t : ℤ) - (probes.get i).2)) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin probes.length, |β s i| * ((M : ℝ) + (m : ℝ) + (A_c : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((multiplicity _ _ : ℕ) : ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hp := hprimes (probes.get i) (List.get_mem _ _)
          have hcase : (probes.get i).1 = 2 ∨ (probes.get i).1 = 3 ∨ 5 ≤ (probes.get i).1 := by
            have h2 := hp.two_le
            by_cases hp2 : (probes.get i).1 = 2
            · exact Or.inl hp2
            · by_cases hp3 : (probes.get i).1 = 3
              · exact Or.inr (Or.inl hp3)
              · by_cases hp4 : (probes.get i).1 = 4
                · rw [hp4] at hp; exact absurd hp (by decide)
                · exact Or.inr (Or.inr (by omega))
          have hmult_le : multiplicity (probes.get i).1 (Int.natAbs ((seq t : ℤ) - (probes.get i).2)) ≤
              M + m + A_c := by
            rcases hcase with hp2 | hp3 | hp5
            · have := hsmall i (Or.inl hp2); omega
            · have := hsmall i (Or.inr hp3); omega
            · exact le_trans (hCRT t ht i hp5) (by omega)
          have hmultR : (multiplicity (probes.get i).1 (Int.natAbs ((seq t : ℤ) - (probes.get i).2)) : ℝ) ≤
              (M + m + A_c : ℕ) := by exact_mod_cast hmult_le
          push_cast at hmultR
          linarith
      _ = (∑ i : Fin probes.length, |β s i|) * ((M : ℝ) + (m : ℝ) + (A_c : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ W_β * ((M : ℝ) + (m : ℝ) + (A_c : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.single_le_sum (fun s' _ => abs_nonneg (β s' i)) (Finset.mem_univ s)
  have htelescope : ∀ a b : ℕ, k * P ≤ a → a ≤ b → b ≤ (k + 1) * P →
      stagedValPotential probes α β g s (seq b) ≤
        stagedValPotential probes α β g s (seq a) - ((b - a : ℕ) : ℝ) * ε := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have had : a + d ≤ W.length := le_trans (by omega) hk_end_le
      have hst_cur : stage (seq (a + d)) = s := hf_const (a + d) (by omega) (by omega)
      have hst_next : stage (seq (a + d + 1)) = s := hf_const (a + d + 1) (by omega) (by omega)
      have hstep_seq : seq (a + d + 1) = CollatzLean.syracuseStep (seq (a + d)) := by
        dsimp [seq]; rw [CollatzLean.iterSyracuse_add]; rfl
      have hdrop := (hvalid (seq (a + d)) (hgt_seq (a + d) had) (hodd_seq (a + d) had)).2
      rw [← hstep_seq, hst_cur, hst_next] at hdrop
      have ih' := ih (by omega)
      have hring : ((d + 1 : ℕ) : ℝ) * ε = (d : ℝ) * ε + ε := by push_cast; ring
      rw [show a + (d + 1) = a + d + 1 by omega, hring]
      linarith [hdrop rfl]
  have hkp_succ : (k + 1) * P = k * P + 4 * (2 * M + Δ) := by
    dsimp [P]; exact Nat.succ_mul k _
  rcases le_or_gt (α s) 0 with hα_neg | hα_pos
  · -- Branch 1 (`α s ≤ 0`): shrinking middle window `[k*P + M, k*P + M + Δ]` inside `shrinkBlock`:
    have hidx_shrink : ∀ u < 2 * M + Δ, k * P + u < W.length := by
      intro u hu
      have hle1 : k * P + u < (k + 1) * P := by rw [hkp_succ]; omega
      exact lt_of_lt_of_le hle1 hk_end_le
    set sh : ℕ → ℕ := fun j => seq (k * P + j)
    have hsh_step : ∀ u < 2 * M + Δ, 8 * sh (u + 1) = 3 * sh u + 1 := by
      intro u hu
      have hidx := hidx_shrink u hu
      have hs := hstep_W K (k * P + u) hidx
      have hw : W[k * P + u]'hidx = 3 := splicedWord_getElem_shrink R M Δ k u hkR hu (by simpa [P] using hidx)
      change 2 ^ (W[k * P + u]'hidx) * seq (k * P + u + 1) = 3 * seq (k * P + u) + 1 at hs
      rw [hw] at hs
      simpa [sh, seq, Nat.add_assoc] using hs
    have hsh_dec : sh (M + Δ) ≤ sh M := by
      have hstep_le : ∀ u < 2 * M + Δ, sh (u + 1) ≤ sh u := by
        intro u hu
        have h1 : 8 * sh (u + 1) = 3 * sh u + 1 := hsh_step u hu
        have hpos : 1 ≤ sh u := le_trans (by decide) (lt_of_lt_of_le (by decide : 1 < 2 ^ 28)
          (hgt_seq (k * P + u) (hidx_shrink u hu).le).le)
        omega
      have hchain : ∀ d, M + d ≤ 2 * M + Δ → sh (M + d) ≤ sh M := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show M + (d + 1) = (M + d) + 1 by omega]
          exact le_trans (hstep_le (M + d) (by omega)) (ih (by omega))
      exact hchain Δ (by omega)
    have hM_leW : k * P + M ≤ W.length := le_trans (by rw [hkp_succ]; omega) hk_end_le
    have hMD_leW : k * P + (M + Δ) ≤ W.length := le_trans (by rw [hkp_succ]; omega) hk_end_le
    have hlog_drop : 0 ≤ α s * (Real.log (sh (M + Δ) : ℝ) - Real.log (sh M : ℝ)) := by
      have hpos_end : (0 : ℝ) < (sh (M + Δ) : ℝ) := by
        exact_mod_cast lt_trans (by positivity : 0 < 2 ^ 28) (hgt_seq (k * P + (M + Δ)) hMD_leW)
      have hleR : (sh (M + Δ) : ℝ) ≤ (sh M : ℝ) := by exact_mod_cast hsh_dec
      have hlog_le : Real.log (sh (M + Δ) : ℝ) - Real.log (sh M : ℝ) ≤ 0 :=
        sub_nonpos.mpr (Real.log_le_log hpos_end hleR)
      exact mul_nonneg_of_nonpos_of_nonpos hα_neg hlog_le
    have hm_lo := hval_bound_of_small (k * P + M) hM_leW (fun i hp23 => by
      change multiplicity (probes.get i).1 (Int.natAbs ((sh M : ℤ) - (probes.get i).2)) ≤ M
      exact multiplicity_small_shrinking probes i hp23 hsh_step (j := M) le_rfl (by omega))
    have hm_hi := hval_bound_of_small (k * P + (M + Δ)) hMD_leW (fun i hp23 => by
      change multiplicity (probes.get i).1 (Int.natAbs ((sh (M + Δ) : ℤ) - (probes.get i).2)) ≤ M
      exact multiplicity_small_shrinking probes i hp23 hsh_step (j := M + Δ) (by omega) (by omega))
    have htele := htelescope (k * P + M) (k * P + (M + Δ)) (by omega) (by omega) (by rw [hkp_succ]; omega)
    rw [show k * P + (M + Δ) - (k * P + M) = Δ by omega] at htele
    have h1 := (abs_le.mp hm_lo).2
    have h2 := (abs_le.mp hm_hi).1
    have hg1 := (abs_le.mp (hB s (seq (k * P + M)))).2
    have hg2 := (abs_le.mp (hB s (seq (k * P + (M + Δ))))).1
    dsimp [sh] at hlog_drop
    dsimp only [stagedValPotential] at htele
    linarith [hm_ineq]
  · -- Branch 2 (`0 < α s`): expanding middle window `[k*P + (2*M + Δ) + 3*M, ... + 3*(M + Δ)]`:
    set base0 : ℕ := k * P + (2 * M + Δ)
    have hidx_expand : ∀ u < 2 * M + Δ, base0 + 3 * u + 2 < W.length := by
      intro u hu
      have hle1 : base0 + 3 * u + 2 < (k + 1) * P := by dsimp [base0]; rw [hkp_succ]; omega
      exact lt_of_lt_of_le hle1 hk_end_le
    have hM3_leW : base0 + 3 * M ≤ W.length := by
      have : base0 + 3 * M ≤ (k + 1) * P := by dsimp [base0]; rw [hkp_succ]; omega
      exact le_trans this hk_end_le
    have hMD3_leW : base0 + 3 * (M + Δ) ≤ W.length := by
      have : base0 + 3 * (M + Δ) ≤ (k + 1) * P := by dsimp [base0]; rw [hkp_succ]; omega
      exact le_trans this hk_end_le
    set ex : ℕ → ℕ := fun j => seq (base0 + 3 * j)
    have hex_step : ∀ u < 2 * M + Δ, 16 * ex (u + 1) = 27 * ex u + 19 := by
      intro u hu
      have hidx2 := hidx_expand u hu
      have hidx0 : base0 + 3 * u < W.length := by omega
      have hidx1 : base0 + 3 * u + 1 < W.length := by omega
      have hw := splicedWord_getElem_expand R M Δ k u hkR hu
      have hs0 := hstep_W K (base0 + 3 * u) hidx0
      have hs1 := hstep_W K (base0 + 3 * u + 1) hidx1
      have hs2 := hstep_W K (base0 + 3 * u + 2) hidx2
      change 2 ^ (W[base0 + 3 * u]'hidx0) * seq (base0 + 3 * u + 1) =
        3 * seq (base0 + 3 * u) + 1 at hs0
      change 2 ^ (W[base0 + 3 * u + 1]'hidx1) * seq (base0 + 3 * u + 1 + 1) =
        3 * seq (base0 + 3 * u + 1) + 1 at hs1
      change 2 ^ (W[base0 + 3 * u + 2]'hidx2) * seq (base0 + 3 * u + 2 + 1) =
        3 * seq (base0 + 3 * u + 2) + 1 at hs2
      have hb_eq : k * (4 * (2 * M + Δ)) + (2 * M + Δ) + 3 * u = base0 + 3 * u := rfl
      have hw0 : W[base0 + 3 * u]'hidx0 = 1 := by simpa [hb_eq] using hw.1
      have hw1 : W[base0 + 3 * u + 1]'hidx1 = 1 := by simpa [hb_eq] using hw.2.1
      have hw2 : W[base0 + 3 * u + 2]'hidx2 = 2 := by simpa [hb_eq] using hw.2.2
      rw [hw0] at hs0
      rw [hw1] at hs1
      rw [hw2] at hs2
      simp only [pow_one, Nat.reducePow] at hs0 hs1 hs2
      have hs1' : 2 * seq (base0 + 3 * u + 2) = 3 * seq (base0 + 3 * u + 1) + 1 := by
        simpa only [show base0 + 3 * u + 1 + 1 = base0 + 3 * u + 2 by omega] using hs1
      have hs2' : 4 * seq (base0 + 3 * (u + 1)) = 3 * seq (base0 + 3 * u + 2) + 1 := by
        simpa only [show base0 + 3 * u + 2 + 1 = base0 + 3 * (u + 1) by omega] using hs2
      dsimp [ex]
      omega
    have hex_inc : ex M ≤ ex (M + Δ) := by
      have hstep_le : ∀ u < 2 * M + Δ, ex u ≤ ex (u + 1) := by
        intro u hu
        have h1 : 16 * ex (u + 1) = 27 * ex u + 19 := hex_step u hu
        omega
      have hchain : ∀ d, M + d ≤ 2 * M + Δ → ex M ≤ ex (M + d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show M + (d + 1) = (M + d) + 1 by omega]
          exact le_trans (ih (by omega)) (hstep_le (M + d) (by omega))
      exact hchain Δ (by omega)
    have hlog_gain : 0 ≤ α s * (Real.log (ex (M + Δ) : ℝ) - Real.log (ex M : ℝ)) := by
      have hpos_st : (0 : ℝ) < (ex M : ℝ) := by
        exact_mod_cast lt_trans (by positivity : 0 < 2 ^ 28) (hgt_seq (base0 + 3 * M) hM3_leW)
      have hleR : (ex M : ℝ) ≤ (ex (M + Δ) : ℝ) := by exact_mod_cast hex_inc
      have hlog_ge : 0 ≤ Real.log (ex (M + Δ) : ℝ) - Real.log (ex M : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hpos_st hleR)
      exact mul_nonneg hα_pos.le hlog_ge
    have hm_lo := hval_bound_of_small (base0 + 3 * M) hM3_leW (fun i hp23 => by
      change multiplicity (probes.get i).1 (Int.natAbs ((ex M : ℤ) - (probes.get i).2)) ≤ M
      exact multiplicity_small_expanding probes i hp23 hex_step (j := M) le_rfl (by omega))
    have hm_hi := hval_bound_of_small (base0 + 3 * (M + Δ)) hMD3_leW (fun i hp23 => by
      change multiplicity (probes.get i).1 (Int.natAbs ((ex (M + Δ) : ℤ) - (probes.get i).2)) ≤ M
      exact multiplicity_small_expanding probes i hp23 hex_step (j := M + Δ) (by omega) (by omega))
    have htele := htelescope (base0 + 3 * M) (base0 + 3 * (M + Δ))
      (by dsimp [base0]; omega) (by omega) (by dsimp [base0]; rw [hkp_succ]; omega)
    rw [show base0 + 3 * (M + Δ) - (base0 + 3 * M) = 3 * Δ by omega] at htele
    have h3Δ_ge : (Δ : ℝ) * ε ≤ ((3 * Δ : ℕ) : ℝ) * ε := by
      push_cast; nlinarith [hε]
    have h1 := (abs_le.mp hm_lo).2
    have h2 := (abs_le.mp hm_hi).1
    have hg1 := (abs_le.mp (hB s (seq (base0 + 3 * M)))).2
    have hg2 := (abs_le.mp (hB s (seq (base0 + 3 * (M + Δ))))).1
    dsimp [ex] at hlog_gain
    dsimp only [stagedValPotential] at htele
    linarith [hm_ineq, h3Δ_ge]

/-- Witness-form corollary of `B-54`: for every finite-stage valuation + logarithm certificate
`(R, probes, stage, α, β, g, B, ε)` (with no lower bound required), there exists an odd integer
`n > 2 ^ 28` where stage monotonicity or `ε`-decrease fails. -/
theorem exists_odd_gt_two_pow_28_violating_staged_cert
    (R : ℕ) (hR : 1 ≤ R)
    (probes : List (ℕ × ℤ)) (hprimes : ∀ e ∈ probes, Nat.Prime e.1)
    (stage : ℕ → Fin R)
    (α : Fin R → ℝ)
    (β : Fin R → Fin probes.length → ℝ)
    (g : Fin R → ℕ → ℝ) (B : ℝ) (hB : ∀ s n, |g s n| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n > 2 ^ 28, n % 2 = 1 ∧
      ¬ ((stage (CollatzLean.syracuseStep n)).val ≤ (stage n).val ∧
          (stage (CollatzLean.syracuseStep n) = stage n →
            stagedValPotential probes α β g (stage n) (CollatzLean.syracuseStep n) ≤
              stagedValPotential probes α β g (stage n) n - ε)) := by
  by_contra hno
  push Not at hno
  exact staged_valuation_mirror_barrier R hR probes hprimes stage α β g B hB ε hε
    (fun n hn hodd => hno n hn hodd)

/-- Non-vacuity witness above `2 ^ 28` (`> 2 ^ 27`): the 2-stage mixed-sign `(1/5, -19/11)` mirror
certificate with primes `[(2, -1), (3, 1), (5, 0)]`, `α = ![1, -1]`, and `B = 1` satisfies all
hypotheses of `staged_valuation_mirror_barrier` and breaks at some odd `n > 2 ^ 28`. -/
example : 134217728 = 2 ^ 27 ∧ 2 ^ 27 < 2 ^ 28 ∧
    ¬ IsValidStagedCertAbove (2 ^ 28) 2 [(2, -1), (3, 1), (5, 0)]
        (fun n => if n % 8 = 5 then 0 else 1)
        (fun s => if s = 0 then 1 else -1)
        (fun _ _ => 1)
        (fun _ _ => 0)
        (1 / 10) := by
  refine ⟨rfl, by decide, staged_valuation_mirror_barrier 2 (by decide)
    [(2, -1), (3, 1), (5, 0)] ?_ _ _ _ _ 0 (fun _ _ => by simp) (1 / 10) (by norm_num)⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

end CollatzSynthesis.StagedValuationMirrorBarrier

