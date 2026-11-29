import CollatzLean.WindowLocalizedDrop

namespace CollatzLean

/-!
# Phase 64 Milestone 1 (Attack A1): Overflow Carry-Transfer Operator

`WindowLocalizedDrop` controls `iterSyracuse j (2^W * u + r)` only while the LSB window has not
overflowed (`sumSyracuseVal j r < W`). This module handles the first overflow step exactly.

1. **Uniform overflow (`exists_first_overflow`):** for **every** odd `r` and every window `W ≥ 1`
   there is a first overflow step `1 ≤ t ≤ W` (`sumSyracuseVal (t - 1) r < W ≤ sumSyracuseVal t r`),
   because `t ≤ sumSyracuseVal t r` (`le_sumSyracuseVal`). In particular all `2,904` residues left
   unshielded by `WindowShieldedSieve16` overflow by `t ≤ 16` with zero exceptions.
2. **Overflow carry-transfer operator (`overflow_carry_transfer`):** at the first overflow step,
   for **every** upper block `u`,
   `iterSyracuse t (2^W * u + r0) = oddPart (3^t * u + 2^(S_t - W) * syracuseStep (iterSyracuse (t - 1) r0))`.
-/

theorem one_le_syracuseVal_of_odd (x : Nat) (hx : x % 2 = 1) : 1 ≤ syracuseVal x := by
  unfold syracuseVal
  rw [val2]
  have hpos : 0 < 3 * x + 1 := by omega
  have hev : (3 * x + 1) % 2 = 0 := by omega
  simp only [hpos, hev, and_self, ↓reduceDIte]
  omega

/-- Every odd Syracuse step halves at least once, so `t` steps consume at least `t` window bits. -/
theorem le_sumSyracuseVal (t r : Nat) (hr : r % 2 = 1) : t ≤ sumSyracuseVal t r := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hv1 := one_le_syracuseVal_of_odd (iterSyracuse t r) (iterSyracuse_odd t r hr)
    rw [sumSyracuseVal_succ]
    omega

theorem first_overflow_of_le (r W k : Nat) (hW : 1 ≤ W) (hle : W ≤ sumSyracuseVal k r) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ sumSyracuseVal (t - 1) r < W ∧ W ≤ sumSyracuseVal t r := by
  induction k with
  | zero =>
    have hz : sumSyracuseVal 0 r = 0 := by simp [sumSyracuseVal, sumBelow]
    omega
  | succ k ih =>
    rcases Nat.lt_or_ge (sumSyracuseVal k r) W with hprev | hprev
    · exact ⟨k + 1, by omega, Nat.le_refl _, hprev, hle⟩
    · obtain ⟨t, ht1, htk, hlt, hge⟩ := ih hprev
      exact ⟨t, ht1, by omega, hlt, hge⟩

/-- **Uniform Window Overflow (`exists_first_overflow`):** every odd residue overflows any window
    `W ≥ 1` at a first step `1 ≤ t ≤ W` (no table check needed). -/
theorem exists_first_overflow (r W : Nat) (hW : 1 ≤ W) (hr : r % 2 = 1) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ W ∧ sumSyracuseVal (t - 1) r < W ∧ W ≤ sumSyracuseVal t r :=
  first_overflow_of_le r W W hW (le_sumSyracuseVal W r hr)

/-- **Overflow Carry-Transfer Operator (`overflow_carry_transfer`):** if `r0` first overflows the
    window `W` at step `t` (`sumSyracuseVal (t - 1) r0 < W ≤ sumSyracuseVal t r0`), then for
    **every** upper block `u : Nat` the `t`-step Syracuse image of `2^W * u + r0` is the odd part of
    the affine carry-transfer `3^t * u + 2^(S_t - W) * syracuseStep (iterSyracuse (t - 1) r0)`. -/
theorem overflow_carry_transfer (W t r0 u : Nat) (ht : 1 ≤ t)
    (hprev : sumSyracuseVal (t - 1) r0 < W) (hover : W ≤ sumSyracuseVal t r0) :
    iterSyracuse t (2 ^ W * u + r0) =
      oddPart (3 ^ t * u +
        2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev ⊢
  have hsucc := sumSyracuseVal_succ j r0
  have hev := iterSyracuse_two_pow_add_of_sumVal_lt j W u r0 hprev
  have hcomm : iterSyracuse (j + 1) (2 ^ W * u + r0) =
      syracuseStep (iterSyracuse j (2 ^ W * u + r0)) := by
    rw [iterSyracuse_add j 1 _]; rfl
  have hfact : 2 ^ syracuseVal (iterSyracuse j r0) * syracuseStep (iterSyracuse j r0) =
      3 * iterSyracuse j r0 + 1 := two_pow_val2_mul_oddPart _ (by omega)
  rw [hcomm, hev, hsucc]
  rw [hsucc] at hover
  generalize iterSyracuse j r0 = y at *
  generalize sumSyracuseVal j r0 = s at *
  generalize hv : syracuseVal y = v at *
  have hpv : 2 ^ v = 2 ^ (W - s) * 2 ^ (s + v - W) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hkey : 3 * (2 ^ (W - s) * (3 ^ j * u) + y) + 1 =
      2 ^ (W - s) * (3 ^ (j + 1) * u + 2 ^ (s + v - W) * syracuseStep y) := by
    calc 3 * (2 ^ (W - s) * (3 ^ j * u) + y) + 1
        = 2 ^ (W - s) * (3 ^ (j + 1) * u) + (3 * y + 1) := by rw [Nat.pow_succ]; grind
      _ = 2 ^ (W - s) * (3 ^ (j + 1) * u) + 2 ^ (W - s) * 2 ^ (s + v - W) * syracuseStep y := by
          rw [← hfact, hpv]
      _ = 2 ^ (W - s) * (3 ^ (j + 1) * u + 2 ^ (s + v - W) * syracuseStep y) := by
          rw [Nat.mul_add, Nat.mul_assoc]
  show oddPart (3 * (2 ^ (W - s) * (3 ^ j * u) + y) + 1) = _
  rw [hkey, oddPart_two_pow_mul_any_62]

/-- **Total Overflow Carry Transducer (`overflow_carry_transducer_total`):** every odd residue `r0`
    and window `W ≥ 1` determine a first-overflow time `1 ≤ t ≤ W` at which the dynamics of
    `2^W * u + r0` is the affine carry transfer `u ↦ oddPart (3^t * u + q)` for all `u`. -/
theorem overflow_carry_transducer_total (W r0 : Nat) (hW : 1 ≤ W) (hr : r0 % 2 = 1) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ W ∧ sumSyracuseVal (t - 1) r0 < W ∧ W ≤ sumSyracuseVal t r0 ∧
      ∀ u : Nat, iterSyracuse t (2 ^ W * u + r0) =
        oddPart (3 ^ t * u +
          2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) := by
  obtain ⟨t, ht1, htW, hprev, hover⟩ := exists_first_overflow r0 W hW hr
  exact ⟨t, ht1, htW, hprev, hover, fun u => overflow_carry_transfer W t r0 u ht1 hprev hover⟩

/-- **Non-vacuity above `2^27`:** the residue `r0 = 27` and window `W = 16` with upper block
    `u = 4096` (`n = 2^28 + 27 > 2^27`) admit an overflow carry transfer. -/
example : 134217728 < 2 ^ 16 * 4096 + 27 ∧
    ∃ t : Nat, 1 ≤ t ∧ t ≤ 16 ∧
      iterSyracuse t (2 ^ 16 * 4096 + 27) =
        oddPart (3 ^ t * 4096 +
          2 ^ (sumSyracuseVal t 27 - 16) * syracuseStep (iterSyracuse (t - 1) 27)) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨t, ht1, htW, _, _, hall⟩ := overflow_carry_transducer_total 16 27 (by decide) (by decide)
  exact ⟨t, ht1, htW, hall 4096⟩

end CollatzLean
