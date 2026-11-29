import CollatzLean.AdaptiveCarrySieve20

namespace CollatzLean

/-!
# Phase 65 (Track A3): the minimum of a Syracuse cycle lies in the `6.05%` survivor set mod `2^20`

Every odd `n ≥ 2^20` that is minimal along its own Syracuse orbit (`∀ k, n ≤ iterSyracuse k n`, in
particular the minimum of any cycle through `n`) has an unshielded residue modulo `2^20`: its
`mod 2^16` parent is not shielded by `WindowShieldedSieve16`, and `n % 2^20` is not one of the
`14,733` shielded children of `AdaptiveCarrySieve20`. This rules out `492,557 / 524,288` of the odd
residue classes as cycle minima.

**Scope:** the filter restricts the *residue* of the minimum, not its *size*, so it does not lower
the sieve floor needed by the `m`-circuit cascades; the stream sieve's prefix tree already prunes
the same classes.
-/

theorem cycle_min_mod_two_pow_20_unshielded (n : Nat) (hodd : n % 2 = 1) (hbig : 2 ^ 20 ≤ n)
    (hmin : ∀ k : Nat, n ≤ iterSyracuse k n) :
    w16Witness ((n % 65536) / 2) = 0 ∧ ∀ e ∈ w20Children, e / 32 ≠ n % 2 ^ 20 := by
  have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
  have h16 : (2 : Nat) ^ 16 = 65536 := by decide
  rw [h20] at hbig ⊢
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (w16Witness ((n % 65536) / 2)) with h0 | hpos
    · exact h0
    · exfalso
      have hj : (n % 65536) / 2 < 32768 := by omega
      have hu : 1 ≤ n / 65536 := by omega
      have hdrop := window_shielded_sieve16_universal_sound ((n % 65536) / 2) hj hpos
        (n / 65536) hu
      have hrec : 2 ^ 16 * (n / 65536) + (2 * ((n % 65536) / 2) + 1) = n := by
        rw [h16]; omega
      rw [hrec] at hdrop
      have := hmin (w16Witness ((n % 65536) / 2))
      omega
  · intro e he heq
    have hsound := (adaptive_sieve20_child_sound e he).2.2.2.2 (n / 1048576) (by omega)
    have hrec : 2 ^ 20 * (n / 1048576) + e / 32 = n := by
      rw [h20, heq]; omega
    rw [hrec] at hsound
    have := hmin (e % 32)
    omega

/-- **Non-vacuity above `2^27`:** `n = 2^20 * 129 + 359 = 135,266,663` has a shielded residue
    (child `11498 = 32 * 359 + 10`), so it drops in `10` steps and cannot be a cycle minimum. -/
example : 134217728 < 2 ^ 20 * 129 + 359 ∧
    ¬ (∀ k : Nat, 2 ^ 20 * 129 + 359 ≤ iterSyracuse k (2 ^ 20 * 129 + 359)) := by
  refine ⟨by decide, fun hmin => ?_⟩
  have hmem : (11498 : Nat) ∈ w20Children := by
    unfold w20Children
    iterate 28 apply List.mem_append_left
    unfold w20Shard0
    exact List.mem_cons_self
  have h := (cycle_min_mod_two_pow_20_unshielded (2 ^ 20 * 129 + 359) (by decide) (by decide) hmin).2
    11498 hmem
  exact h (by decide)

end CollatzLean
