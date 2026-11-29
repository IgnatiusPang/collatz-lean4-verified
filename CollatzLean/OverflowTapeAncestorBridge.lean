import CollatzLean.OverflowCarryTransducer
import CollatzLean.PreMersenneWhip

namespace CollatzLean

/-!
# Phase 64 Cross-Fiber Bridge 3: Overflow Carry Transducer ⇒ `ClusterTape.iterExact` × 3-Adic Ancestor Shield

Couples Object #1 (`OverflowCarryTransducer`) with Object #6 (`ClusterCollisionCalculus`) and the
backward mod-`3` ancestor filter:

1. **`overflow_transducer_commutes_iterExact`:** on any tape evaluating to `2^W * u + r0`, running
   `ClusterTape.iterExact` up to the first overflow step `t` lands exactly on the carry transfer
   `oddPart (3^t * u + q_{r0})`, and the register count never grows across the block handoff.
2. **`syracuse_ancestor_mod_three`:** every Syracuse step satisfies `2^v * S(m) ≡ 1 (mod 3)`.
3. **`mersenne_ancestor_filter`:** a Mersenne state `2^B - 1` has a Syracuse ancestor only if `B`
   is odd, and then only through an **even** valuation `v` (never a rising step `v = 1`), which is
   exactly how the Pre-Mersenne Whip (`B-29`, `v = 2`) regenerates a full trailing streak.
-/

/-- **Overflow block handoff commutes with exact tape evolution.** -/
theorem overflow_transducer_commutes_iterExact (tape : ClusterTape) (W t r0 u : Nat) (ht : 1 ≤ t)
    (hprev : sumSyracuseVal (t - 1) r0 < W) (hover : W ≤ sumSyracuseVal t r0)
    (heval : tape.eval = 2 ^ W * u + r0) :
    (ClusterTape.iterExact t tape).eval =
      oddPart (3 ^ t * u +
        2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) ∧
    (ClusterTape.iterExact t tape).cells.length ≤ tape.cells.length := by
  obtain ⟨hev, hlen⟩ := clusterTape_iterExact_sound t tape
  rw [hev, heval]
  exact ⟨overflow_carry_transfer W t r0 u ht hprev hover, hlen⟩

/-- **Total two-register form:** for every odd `r0`, window `W ≥ 1` and upper block `u`, the tape
    `⟨r0, [(W, u)]⟩` reaches the carry transfer within `t ≤ W` exact steps with at most one
    surviving upper register. -/
theorem overflow_two_register_tape_handoff (W r0 u : Nat) (hW : 1 ≤ W) (hr : r0 % 2 = 1) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ W ∧
      (ClusterTape.iterExact t (ClusterTape.mk r0 [(W, u)])).eval =
        oddPart (3 ^ t * u +
          2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) ∧
      (ClusterTape.iterExact t (ClusterTape.mk r0 [(W, u)])).cells.length ≤ 1 := by
  obtain ⟨t, ht1, htW, hprev, hover⟩ := exists_first_overflow r0 W hW hr
  have heval : (ClusterTape.mk r0 [(W, u)]).eval = 2 ^ W * u + r0 := by
    simp [ClusterTape.eval, evalCells]
    omega
  obtain ⟨h1, h2⟩ :=
    overflow_transducer_commutes_iterExact (ClusterTape.mk r0 [(W, u)]) W t r0 u ht1 hprev hover heval
  exact ⟨t, ht1, htW, h1, h2⟩

/-- **Backward mod-3 ancestor congruence:** `2^v * syracuseStep m = 3 * m + 1 ≡ 1 (mod 3)`. -/
theorem syracuse_ancestor_mod_three (m : Nat) :
    (2 ^ syracuseVal m * syracuseStep m) % 3 = 1 := by
  have hfact : 2 ^ syracuseVal m * syracuseStep m = 3 * m + 1 :=
    two_pow_val2_mul_oddPart (3 * m + 1) (by omega)
  rw [hfact]
  omega

theorem two_pow_mod_three_parity (B : Nat) :
    (B % 2 = 0 → 2 ^ B % 3 = 1) ∧ (B % 2 = 1 → 2 ^ B % 3 = 2) := by
  induction B with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ B ih =>
    rw [Nat.pow_succ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ih.2 (by omega); omega
    · have := ih.1 (by omega); omega

/-- **3-Adic Mersenne Ancestor Filter (`mersenne_ancestor_filter`):** if a Syracuse step lands on
    the Mersenne state `2^B - 1`, then `B` is odd and the step's valuation is even. In particular
    even-exponent Mersenne states `2^(2k) - 1` have no Syracuse ancestor at all, and no rising
    step (`v = 1`) ever produces a Mersenne state. -/
theorem mersenne_ancestor_filter (m B : Nat) (hstep : syracuseStep m = 2 ^ B - 1) :
    B % 2 = 1 ∧ syracuseVal m % 2 = 0 := by
  have hmod := syracuse_ancestor_mod_three m
  rw [hstep, Nat.mul_mod] at hmod
  have hpos : 1 ≤ 2 ^ B := one_le_pow_pos 2 B (by decide)
  have hv := two_pow_mod_three_parity (syracuseVal m)
  have hB := two_pow_mod_three_parity B
  rcases Nat.mod_two_eq_zero_or_one B with hB0 | hB1
  · have h2 : (2 ^ B - 1) % 3 = 0 := by have := hB.1 hB0; omega
    rw [h2] at hmod
    simp at hmod
  · have h2 : (2 ^ B - 1) % 3 = 1 := by have := hB.2 hB1; omega
    rcases Nat.mod_two_eq_zero_or_one (syracuseVal m) with hv0 | hv1
    · exact ⟨hB1, hv0⟩
    · rw [hv.2 hv1, h2] at hmod
      exact absurd hmod (by decide)

/-- Even-exponent Mersenne states are Syracuse orphans. -/
theorem even_mersenne_has_no_syracuse_ancestor (m k : Nat) :
    syracuseStep m ≠ 2 ^ (2 * k) - 1 := by
  intro h
  have := (mersenne_ancestor_filter m (2 * k) h).1
  omega

/-- **Bridge 3B (`syracuseDrift`):** exact affine drift term for `t`-step iterated Syracuse:
    `2 ^ sumSyracuseVal t m * iterSyracuse t m = 3 ^ t * m + syracuseDrift t m`. -/
def syracuseDrift : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, m => 3 * syracuseDrift t m + 2 ^ sumSyracuseVal t m

/-- **Iterated Syracuse Affine Identity (`iterSyracuse_affine_eq`):** for every `t m : Nat`,
    `2 ^ sumSyracuseVal t m * iterSyracuse t m = 3 ^ t * m + syracuseDrift t m`. -/
theorem iterSyracuse_affine_eq (t m : Nat) :
    2 ^ sumSyracuseVal t m * iterSyracuse t m = 3 ^ t * m + syracuseDrift t m := by
  induction t with
  | zero =>
    simp [sumSyracuseVal, sumBelow, iterSyracuse, syracuseDrift]
  | succ t ih =>
    have hsucc := sumSyracuseVal_succ t m
    have hcomm : iterSyracuse (t + 1) m = syracuseStep (iterSyracuse t m) := by
      rw [iterSyracuse_add t 1 m]; rfl
    have hfact : 2 ^ syracuseVal (iterSyracuse t m) * syracuseStep (iterSyracuse t m) =
        3 * iterSyracuse t m + 1 := two_pow_val2_mul_oddPart _ (by omega)
    rw [hsucc, hcomm, Nat.pow_add, Nat.mul_assoc, hfact, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_assoc (2 ^ sumSyracuseVal t m) 3 _,
      Nat.mul_comm (2 ^ sumSyracuseVal t m) 3, Nat.mul_assoc 3 _ _, ih]
    rw [Nat.pow_succ, syracuseDrift, Nat.mul_comm (3 ^ t) 3, Nat.mul_assoc 3 (3 ^ t) m]
    omega

/-- **General `3^t`-adic Ancestor Congruence (`iterSyracuse_ancestor_mod_three_pow`):**
    `(2 ^ sumSyracuseVal t m * iterSyracuse t m) % 3 ^ t = syracuseDrift t m % 3 ^ t`. -/
theorem iterSyracuse_ancestor_mod_three_pow (t m : Nat) :
    (2 ^ sumSyracuseVal t m * iterSyracuse t m) % 3 ^ t = syracuseDrift t m % 3 ^ t := by
  rw [iterSyracuse_affine_eq t m]
  have hp : 3 ^ t * m + syracuseDrift t m = syracuseDrift t m + 3 ^ t * m := Nat.add_comm _ _
  rw [hp, Nat.add_mul_mod_self_left]

/-- **General `3^t`-adic Mersenne Ancestor Congruence (`mersenne_ancestor_mod_three_pow`):**
    reaching `2 ^ B - 1` after `t` Syracuse steps forces
    `(2 ^ sumSyracuseVal t m * (2 ^ B - 1)) % 3 ^ t = syracuseDrift t m % 3 ^ t`. -/
theorem mersenne_ancestor_mod_three_pow {t m B : Nat} (h : iterSyracuse t m = 2 ^ B - 1) :
    (2 ^ sumSyracuseVal t m * (2 ^ B - 1)) % 3 ^ t = syracuseDrift t m % 3 ^ t := by
  rw [← h]
  exact iterSyracuse_ancestor_mod_three_pow t m

/-- **Two-Step Mod-`9` Pre-Mersenne Congruence (`mersenne_two_step_ancestor_mod_nine`):**
    if `syracuseStep (syracuseStep m) = 2 ^ B - 1`, then
    `(2 ^ (syracuseVal m + syracuseVal (syracuseStep m)) * (2 ^ B - 1)) % 9 = (3 + 2 ^ syracuseVal m) % 9`. -/
theorem mersenne_two_step_ancestor_mod_nine {m B : Nat}
    (h : syracuseStep (syracuseStep m) = 2 ^ B - 1) :
    (2 ^ (syracuseVal m + syracuseVal (syracuseStep m)) * (2 ^ B - 1)) % 9 =
      (3 + 2 ^ syracuseVal m) % 9 := by
  have h2 : iterSyracuse 2 m = 2 ^ B - 1 := by
    simpa [iterSyracuse] using h
  have hmod := mersenne_ancestor_mod_three_pow h2
  have hsum : sumSyracuseVal 2 m = syracuseVal m + syracuseVal (syracuseStep m) := by
    simp [sumSyracuseVal, sumBelow, iterSyracuse]
  have hdrift : syracuseDrift 2 m = 3 + 2 ^ syracuseVal m := by
    simp [syracuseDrift, sumSyracuseVal, sumBelow, iterSyracuse]
  rw [hsum, hdrift] at hmod
  simpa using hmod

theorem pow_two_mod_nine_periodic (k : Nat) : 2 ^ k % 9 = 2 ^ (k % 6) % 9 := by
  refine Nat.strongRecOn (motive := fun x => 2 ^ x % 9 = 2 ^ (x % 6) % 9) k ?_
  intro x ih
  by_cases hx : x < 6
  · have hm : x % 6 = x := Nat.mod_eq_of_lt hx
    rw [hm]
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 6 := ⟨x - 6, by omega⟩
    have hy : y < y + 6 := by omega
    have hmod : (y + 6) % 6 = y % 6 := by omega
    rw [hmod, Nat.pow_add]
    have h6 : 2 ^ 6 = 64 := rfl
    rw [h6, Nat.mul_mod, ih y hy]
    omega

private theorem mod_nine_case_b3 (k : Nat) (hk : k < 6) :
    (4 * 2 ^ k * 7) % 9 ≠ (3 + 2 ^ k) % 9 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide

private theorem mod_nine_case_b1 (k : Nat) (hk : k < 6)
    (heq : (4 * 2 ^ k * 1) % 9 = (3 + 2 ^ k) % 9) : k % 2 = 0 := by
  match k with
  | 0 => rfl
  | 1 => simp at heq
  | 2 => rfl
  | 3 => simp at heq
  | 4 => rfl
  | 5 => simp at heq

private theorem mod_nine_case_b5 (k : Nat) (hk : k < 6)
    (heq : (4 * 2 ^ k * 4) % 9 = (3 + 2 ^ k) % 9) : k % 2 = 1 := by
  match k with
  | 0 => simp at heq
  | 1 => rfl
  | 2 => simp at heq
  | 3 => rfl
  | 4 => simp at heq
  | 5 => rfl

/-- **Mod-6 Orphan Rule for `v₂ = 2` Pre-Mersenne Seeds (`mersenne_v2_two_orphan_mod_six`):**
    no integer reaches `2 ^ B - 1` via a `v₂ = 2` pre-Mersenne step when `B ≡ 3 (mod 6)`, so
    every `v₂ = 2` two-step Mersenne ancestor forces `B % 6 = 1 ∨ B % 6 = 5`. -/
theorem mersenne_v2_two_orphan_mod_six {m B : Nat}
    (h : syracuseStep (syracuseStep m) = 2 ^ B - 1)
    (hv2 : syracuseVal (syracuseStep m) = 2) :
    B % 6 ≠ 3 ∧ (B % 6 = 1 ∨ B % 6 = 5) := by
  have hB1 : B % 2 = 1 := (mersenne_ancestor_filter (syracuseStep m) B h).1
  have hmod9 := mersenne_two_step_ancestor_mod_nine h
  rw [hv2, Nat.pow_add] at hmod9
  have h4 : (2 ^ 2 : Nat) = 4 := rfl
  rw [h4, Nat.mul_comm (2 ^ syracuseVal m) 4] at hmod9
  have hpowB : 2 ^ B % 9 = 2 ^ (B % 6) % 9 := pow_two_mod_nine_periodic B
  have hpowV : 2 ^ syracuseVal m % 9 = 2 ^ (syracuseVal m % 6) % 9 :=
    pow_two_mod_nine_periodic (syracuseVal m)
  have h2Bpos : 1 ≤ 2 ^ B := one_le_pow_pos 2 B (by decide)
  have hnot3 : B % 6 ≠ 3 := by
    intro h3
    rw [h3] at hpowB
    have hmB : (2 ^ B - 1) % 9 = 7 := by omega
    rw [Nat.mul_mod (4 * 2 ^ syracuseVal m) (2 ^ B - 1) 9,
      Nat.mul_mod 4 (2 ^ syracuseVal m) 9, hpowV, hmB] at hmod9
    have hrhs : (3 + 2 ^ syracuseVal m) % 9 = (3 + 2 ^ (syracuseVal m % 6)) % 9 := by
      omega
    rw [hrhs] at hmod9
    have hk : syracuseVal m % 6 < 6 := Nat.mod_lt _ (by decide)
    have hnorm : (4 % 9 * (2 ^ (syracuseVal m % 6) % 9) % 9 * (7 % 9)) % 9 =
        (4 * 2 ^ (syracuseVal m % 6) * 7) % 9 := by
      omega
    rw [hnorm] at hmod9
    exact mod_nine_case_b3 (syracuseVal m % 6) hk hmod9
  refine ⟨hnot3, by omega⟩

/-- **First-Step Valuation Parity for `v₂ = 2` Pre-Mersenne Seeds (`mersenne_v2_two_v1_parity`):**
    for `syracuseStep (syracuseStep m) = 2 ^ B - 1` with `v₂ = 2`,
    `B ≡ 1 (mod 6)` forces `v₁` even and `B ≡ 5 (mod 6)` forces `v₁` odd. -/
theorem mersenne_v2_two_v1_parity {m B : Nat}
    (h : syracuseStep (syracuseStep m) = 2 ^ B - 1)
    (hv2 : syracuseVal (syracuseStep m) = 2) :
    (B % 6 = 1 → syracuseVal m % 2 = 0) ∧ (B % 6 = 5 → syracuseVal m % 2 = 1) := by
  have hmod9 := mersenne_two_step_ancestor_mod_nine h
  rw [hv2, Nat.pow_add] at hmod9
  have h4 : (2 ^ 2 : Nat) = 4 := rfl
  rw [h4, Nat.mul_comm (2 ^ syracuseVal m) 4] at hmod9
  have hpowB : 2 ^ B % 9 = 2 ^ (B % 6) % 9 := pow_two_mod_nine_periodic B
  have hpowV : 2 ^ syracuseVal m % 9 = 2 ^ (syracuseVal m % 6) % 9 :=
    pow_two_mod_nine_periodic (syracuseVal m)
  have h2Bpos : 1 ≤ 2 ^ B := one_le_pow_pos 2 B (by decide)
  have hk : syracuseVal m % 6 < 6 := Nat.mod_lt _ (by decide)
  have hv_par : syracuseVal m % 2 = (syracuseVal m % 6) % 2 := by omega
  refine ⟨fun hb1 => ?_, fun hb5 => ?_⟩
  · rw [hb1] at hpowB
    have hmB : (2 ^ B - 1) % 9 = 1 := by omega
    rw [Nat.mul_mod (4 * 2 ^ syracuseVal m) (2 ^ B - 1) 9,
      Nat.mul_mod 4 (2 ^ syracuseVal m) 9, hpowV, hmB] at hmod9
    have hnorm : (4 % 9 * (2 ^ (syracuseVal m % 6) % 9) % 9 * (1 % 9)) % 9 =
        (4 * 2 ^ (syracuseVal m % 6) * 1) % 9 := by
      omega
    have hrhs : (3 + 2 ^ syracuseVal m) % 9 = (3 + 2 ^ (syracuseVal m % 6)) % 9 := by
      omega
    rw [hnorm, hrhs] at hmod9
    rw [hv_par]
    exact mod_nine_case_b1 (syracuseVal m % 6) hk hmod9
  · rw [hb5] at hpowB
    have hmB : (2 ^ B - 1) % 9 = 4 := by omega
    rw [Nat.mul_mod (4 * 2 ^ syracuseVal m) (2 ^ B - 1) 9,
      Nat.mul_mod 4 (2 ^ syracuseVal m) 9, hpowV, hmB] at hmod9
    have hnorm : (4 % 9 * (2 ^ (syracuseVal m % 6) % 9) % 9 * (4 % 9)) % 9 =
        (4 * 2 ^ (syracuseVal m % 6) * 4) % 9 := by
      omega
    have hrhs : (3 + 2 ^ syracuseVal m) % 9 = (3 + 2 ^ (syracuseVal m % 6)) % 9 := by
      omega
    rw [hnorm, hrhs] at hmod9
    rw [hv_par]
    exact mod_nine_case_b5 (syracuseVal m % 6) hk hmod9

private theorem val2_two_pow_mul_odd_bridge (v t : Nat) (ht : t % 2 = 1) :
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

/-- **Bridge 3 non-vacuity above `2^27`:** the Pre-Mersenne Whip seed `715,827,881 > 2^27` (`B = 29`,
    `B % 6 = 5`) descends from `477,218,587` with `v₁ = 1` (odd) and `v₂ = 2`; `3,817,748,705 > 2^27`
    descends through `2,863,311,529` to `2^31 - 1` (`B % 6 = 1`) with `v₁ = 2` (even) and `v₂ = 2`;
    and `2^27 - 1` (`27 % 6 = 3`) has no `v₂ = 2` two-step ancestor. Foil note: for `3n - 1` the
    mod-3 congruence flips to `2^v * S(m) ≡ 2 (mod 3)` (e.g. `5 ↦ 7`, `2 * 7 = 14`). -/
example :
    134217728 < 477218587 ∧
    syracuseStep 477218587 = 715827881 ∧ syracuseStep 715827881 = 2 ^ 29 - 1 ∧
    syracuseVal 477218587 = 1 ∧ syracuseVal 715827881 = 2 ∧
    134217728 < 3817748705 ∧
    syracuseStep 3817748705 = 2863311529 ∧ syracuseStep 2863311529 = 2 ^ 31 - 1 ∧
    syracuseVal 3817748705 = 2 ∧ syracuseVal 2863311529 = 2 ∧
    (∀ m : Nat, syracuseStep (syracuseStep m) = 2 ^ 27 - 1 → syracuseVal (syracuseStep m) ≠ 2) ∧
    134217728 < (ClusterTape.mk 27 [(16, 4096)]).eval ∧
    (∃ t : Nat, 1 ≤ t ∧ t ≤ 16 ∧
      (ClusterTape.iterExact t (ClusterTape.mk 27 [(16, 4096)])).cells.length ≤ 1) ∧
    (2 * 7) % 3 = 2 := by
  obtain ⟨_, _, _, hw⟩ := preMersenne_whip_14
  have hstep29 : syracuseStep 715827881 = 2 ^ 29 - 1 := by
    rw [hw.step_seed]
  have h29_1 : syracuseStep 477218587 = 715827881 := by
    unfold syracuseStep
    rw [show 3 * 477218587 + 1 = 2 ^ 1 * 715827881 by decide,
      oddPart_two_pow_mul_odd_62 1 715827881 (by decide)]
  have hv29_1 : syracuseVal 477218587 = 1 := by
    unfold syracuseVal
    rw [show 3 * 477218587 + 1 = 2 ^ 1 * 715827881 by decide,
      val2_two_pow_mul_odd_bridge 1 715827881 (by decide)]
  have hv29_2 : syracuseVal 715827881 = 2 := by
    unfold syracuseVal
    rw [show 3 * 715827881 + 1 = 2 ^ 2 * 536870911 by decide,
      val2_two_pow_mul_odd_bridge 2 536870911 (by decide)]
  have h31_1 : syracuseStep 3817748705 = 2863311529 := by
    unfold syracuseStep
    rw [show 3 * 3817748705 + 1 = 2 ^ 2 * 2863311529 by decide,
      oddPart_two_pow_mul_odd_62 2 2863311529 (by decide)]
  have h31_2 : syracuseStep 2863311529 = 2 ^ 31 - 1 := by
    unfold syracuseStep
    rw [show 3 * 2863311529 + 1 = 2 ^ 2 * (2 ^ 31 - 1) by decide,
      oddPart_two_pow_mul_odd_62 2 (2 ^ 31 - 1) (by decide)]
  have hv31_1 : syracuseVal 3817748705 = 2 := by
    unfold syracuseVal
    rw [show 3 * 3817748705 + 1 = 2 ^ 2 * 2863311529 by decide,
      val2_two_pow_mul_odd_bridge 2 2863311529 (by decide)]
  have hv31_2 : syracuseVal 2863311529 = 2 := by
    unfold syracuseVal
    rw [show 3 * 2863311529 + 1 = 2 ^ 2 * 2147483647 by decide,
      val2_two_pow_mul_odd_bridge 2 2147483647 (by decide)]
  have h27 : ∀ m : Nat, syracuseStep (syracuseStep m) = 2 ^ 27 - 1 →
      syracuseVal (syracuseStep m) ≠ 2 := fun m hm hv =>
    (mersenne_v2_two_orphan_mod_six hm hv).1 (by decide)
  obtain ⟨t, ht1, htW, _, hlen⟩ := overflow_two_register_tape_handoff 16 27 4096 (by decide) (by decide)
  exact ⟨by decide, h29_1, hstep29, hv29_1, hv29_2, by decide, h31_1, h31_2, hv31_1, hv31_2,
    h27, by decide, ⟨t, ht1, htW, hlen⟩, by decide⟩

/-! ## Phase 65 Wall 3: forward `3^t`-adic output lock of the overflow carry transducer -/

/-- **Mod-`3^t` Overflow Output Lock (`overflow_output_mod_three_pow_lock`):** at the first
    overflow step `t` of `r0` in the window `W`, with carry
    `q = 2^(S_t - W) * syracuseStep (iterSyracuse (t - 1) r0)` and `e = val2 (3^t * u + q)` the
    extra power of two stripped by `oddPart`, the post-overflow state satisfies
    `2^e * iterSyracuse t (2^W * u + r0) ≡ q (mod 3^t)` for **every** upper block `u`: the unknown
    upper bits vanish modulo `3^t`. The lock constrains the pair `(e, output)`, not the output
    alone (see barrier `B-31`, `CollatzSynthesis.overflow_output_surjective`). -/
theorem overflow_output_mod_three_pow_lock (W t r0 u : Nat) (ht : 1 ≤ t)
    (hprev : sumSyracuseVal (t - 1) r0 < W) (hover : W ≤ sumSyracuseVal t r0) :
    (2 ^ val2 (3 ^ t * u +
          2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) *
        iterSyracuse t (2 ^ W * u + r0)) % 3 ^ t =
      (2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) % 3 ^ t := by
  rw [overflow_carry_transfer W t r0 u ht hprev hover]
  have hstep : 1 ≤ syracuseStep (iterSyracuse (t - 1) r0) :=
    oddPart_pos (3 * iterSyracuse (t - 1) r0 + 1) (by omega)
  have hq : 1 ≤ 2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0) :=
    Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) hstep
  rw [two_pow_val2_mul_oddPart _ (by omega)]
  exact Nat.mul_add_mod _ _ _

/-- Lock non-vacuity above `2^27`: `r0 = 27`, `W = 16`, `u = 4096` (`n = 2^28 + 27`). -/
example : 134217728 < 2 ^ 16 * 4096 + 27 ∧
    ∃ t : Nat, 1 ≤ t ∧ t ≤ 16 ∧
      (2 ^ val2 (3 ^ t * 4096 + 2 ^ (sumSyracuseVal t 27 - 16) * syracuseStep (iterSyracuse (t - 1) 27)) *
          iterSyracuse t (2 ^ 16 * 4096 + 27)) % 3 ^ t =
        (2 ^ (sumSyracuseVal t 27 - 16) * syracuseStep (iterSyracuse (t - 1) 27)) % 3 ^ t := by
  obtain ⟨t, ht1, htW, hprev, hover⟩ := exists_first_overflow 27 16 (by decide) (by decide)
  exact ⟨by decide, t, ht1, htW, overflow_output_mod_three_pow_lock 16 t 27 4096 ht1 hprev hover⟩

end CollatzLean
