#!/usr/bin/env python3
"""
Loop-free verification and synthesis suite for Phase 64: CarryWangSystem v6
(Round-3 upgrades across all 6 objects + core-wall attacks A1, A2, B1, B2 + barrier B-29).

Strict compliance:
  * zero ast.For / ast.AsyncFor / ast.While / comprehensions (map / filter / reduce only),
  * exact int / Fraction / sympy arithmetic for every asserted claim,
  * `--emit-lean` regenerates `CollatzLean/AdaptiveCarrySieve20Cert.lean` and
    `CollatzLean/AdaptiveCarrySieve20.lean`.

Run from the repository root:
  python3 simulations/discovery/six_objects_v6_lab.py [--emit-lean]
"""

import ast
from decimal import Decimal
from fractions import Fraction
from functools import reduce
import importlib.util
import pathlib
import sys

import sympy as sp

sys.setrecursionlimit(20000)

HERE = pathlib.Path(__file__).resolve().parent


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


v5 = load_module("six_objects_v5_lab", HERE / "six_objects_v5_lab.py")
ccm = load_module("check_cascade_m", HERE.parent / "certificates" / "check_cascade_m.py")

X = v5.X
THRESH = 1 << 27


def syr_orbit(k, n):
    """[(x_0, S_0), ..., (x_k, S_k)] with S_j = sumSyracuseVal j n."""
    return reduce(
        lambda acc, _: acc + [(v5.syracuse_step(acc[-1][0]), acc[-1][1] + v5.syracuse_val(acc[-1][0]))],
        range(k),
        [(n, 0)],
    )


# ---------------------------------------------------------------------------
# Object #1 v6 / Attack A1: overflow carry-transfer operator + adaptive W = 20 sieve
# ---------------------------------------------------------------------------

def first_overflow(r0, W):
    """Least t >= 1 with sumSyracuseVal t r0 >= W (exists with t <= W for odd r0)."""
    orb = syr_orbit(W, r0)
    return next(filter(lambda t: orb[t][1] >= W, range(1, W + 1)))


def check_overflow_transfer(r0, W, u):
    t = first_overflow(r0, W)
    orb = syr_orbit(t, r0)
    assert orb[t - 1][1] < W <= orb[t][1]
    lhs = v5.iter_syracuse(t, (1 << W) * u + r0)
    rhs = v5.odd_part(3 ** t * u + (1 << (orb[t][1] - W)) * v5.syracuse_step(orb[t - 1][0]))
    assert lhs == rhs, (r0, W, u)
    return t


def w_min_witness(W, r):
    """Least k >= 1 with S_k < W, 3^k < 2^S_k, x_k < r + (2^W - 2^(W - S_k) 3^k); else 0."""
    orb = syr_orbit(W, r)

    def ok(k):
        xk, sk = orb[k]
        return sk < W and 3 ** k < (1 << sk) and xk < r + ((1 << W) - (1 << (W - sk)) * 3 ** k)

    return next(filter(ok, range(1, W + 1)), 0)


def verify_object1_overflow_and_sieve20():
    ks16 = list(map(v5.w16_min_witness, range(1, 65536, 2)))
    survivors = list(filter(lambda r: ks16[r // 2] == 0, range(1, 65536, 2)))
    assert len(survivors) == 2904 and len(ks16) - len(survivors) == 29864

    # Uniform overflow: every odd residue (not only survivors) overflows by t <= W.
    us = [0, 1, 2, 3, 2047, 2048, (1 << 20) - 1, (1 << 40) + 12345]
    ts = list(map(lambda r: max(map(lambda u: check_overflow_transfer(r, 16, u), us)), survivors))
    assert max(ts) <= 16 and min(ts) >= 1
    list(map(lambda r: check_overflow_transfer(r, 16, 7), range(1, 4096, 2)))
    list(map(lambda W: list(map(lambda r: check_overflow_transfer(r, W, 5), range(1, 512, 2))), range(1, 12)))

    children = reduce(
        lambda acc, r0: acc + list(map(lambda a: (a << 16) + r0, range(16))), survivors, []
    )
    assert len(children) == 46464
    hits = sorted(filter(lambda e: e[1] > 0, map(lambda r: (r, w_min_witness(20, r)), children)))
    assert len(hits) == 14733, len(hits)
    assert 16 * 29864 + len(hits) == 492557 and 2 * 492557 < 2 * 524288
    # 492557 / 524288 = 0.939478..., i.e. 93.95% after rounding to two decimals.
    assert Fraction(93945, 100000) < Fraction(492557, 524288) < Fraction(93955, 100000)
    assert max(map(lambda e: e[1], hits)) < 32

    # Soundness spot check on dense upper blocks.
    def spot(e):
        r, k = e
        n = (1 << 20) * ((1 << 30) - 1) + r
        assert v5.iter_syracuse(k, n) < n
        return True

    assert all(map(spot, hits[::97]))

    # Lifted base hits: n = 2^20 u + 2^16 a + r0 = 2^16 (16 u + a) + r0 with 16 u + a >= 1.
    def lift(r0):
        k = ks16[r0 // 2]
        n = (1 << 20) * 129 + (5 << 16) + r0
        return k == 0 or v5.iter_syracuse(k, n) < n

    assert all(map(lift, range(1, 65536, 64)))

    # Foils: 3n - 1 loops at 5, 5n + 1 loops at 13 (the +1 / slope-3 arithmetic is used pointwise).
    assert v5.odd_part(3 * 5 - 1) == 7 and v5.odd_part(3 * 7 - 1) == 5
    assert v5.odd_part(5 * 13 + 1) == 33
    return hits


def emit_sieve20_cert(hits, out_path, shard=512):
    shards = list(map(lambda i: hits[i:i + shard], range(0, len(hits), shard)))

    def shard_txt(pair):
        i, es = pair
        body = ", ".join(map(lambda e: str(e[0] * 32 + e[1]), es))
        return f"def w20Shard{i} : List Nat :=\n  [{body}]\n"

    header = (
        "namespace CollatzLean\n\n"
        "/-!\n# Phase 64 Milestone 1: `W = 20` adaptive carry-transfer sieve certificate data\n\n"
        "Generated by `simulations/discovery/six_objects_v6_lab.py --emit-lean`.\n"
        f"`{len(hits)}` entries `e = 32 * r + k` in `{len(shards)}` shards, sorted by the odd residue\n"
        "`r < 2^20` whose `mod 2^16` parent is not shielded by `WindowShieldedSieve16`; `k` is the\n"
        "valuation-shielded contraction step count at window `W = 20`.\n-/\n\n"
    )
    body = "\n".join(map(shard_txt, enumerate(shards)))
    pathlib.Path(out_path).write_text(header + body + "\nend CollatzLean\n", encoding="utf-8")
    return list(map(lambda es: (es[0][0], es[-1][0], len(es)), shards))


SIEVE20_ENGINE_PREFIX = """import CollatzLean.WindowShieldedSieve16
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

"""


def emit_sieve20_lean(meta, total_hits, first_hit, out_path):
    """Deterministically generate `CollatzLean/AdaptiveCarrySieve20.lean` from cert metadata."""
    n_shards = len(meta)
    los = [0] + list(map(lambda m: m[1], meta[:-1]))
    final_hi = meta[-1][1]
    first_r, first_k = first_hit
    first_e = 32 * first_r + first_k
    witness_u = 129
    witness_n = (1 << 20) * witness_u + first_r

    def shard_block(idx):
        lo = los[idx]
        hi = meta[idx][1]
        cnt = meta[idx][2]
        return (
            f"set_option maxHeartbeats 8000000 in\n"
            f"set_option maxRecDepth 65536 in\n"
            f"private theorem w20Shard{idx}_ok :\n"
            f"    verifyW20List {lo} w20Shard{idx} = some {hi} := by\n"
            f"  rfl\n\n"
            f"set_option maxRecDepth 65536 in\n"
            f"private theorem w20Shard{idx}_length : w20Shard{idx}.length = {cnt} := by\n"
            f"  rfl\n"
        )

    shards_txt = "\n".join(map(shard_block, range(n_shards)))
    shard_names = list(map(lambda i: f"w20Shard{i}", range(n_shards)))
    shard_groups = list(map(lambda i: " ++ ".join(shard_names[i:i + 7]), range(0, n_shards, 7)))
    children_expr = " ++\n  ".join(shard_groups)

    good_lines = ["  have h0 := verifyW20List_sound _ _ _ w20Shard0_ok"] + list(
        map(lambda i: f"  have h{i} := W20Good_append h{i - 1} (verifyW20List_sound _ _ _ w20Shard{i}_ok)",
            range(1, n_shards))
    )
    len_names = list(map(lambda i: f"w20Shard{i}_length", range(n_shards)))
    len_groups = list(map(lambda i: ", ".join(len_names[i:i + 5]), range(0, n_shards, 5)))
    len_txt = ",\n    ".join(len_groups)

    density_val = 16 * 29864 + total_hits
    suffix = (
        f"\n/-- All `{total_hits:,}` stage-2 certificate entries, in increasing residue order. -/\n"
        f"def w20Children : List Nat :=\n"
        f"  {children_expr}\n\n"
        f"private theorem w20Children_good : W20Good 0 {final_hi} w20Children := by\n"
        + "\n".join(good_lines)
        + f"\n  exact h{n_shards - 1}\n\n"
        f"/-- Every stage-2 entry `e = 32 * r + k` names an odd residue `r < 2^20` whose `mod 2^16` parent\n"
        f"is unshielded at `W = 16`, and which contracts after `k ≥ 1` Syracuse steps for all `u ≥ 1`. -/\n"
        f"theorem adaptive_sieve20_child_sound :\n"
        f"    ∀ e ∈ w20Children,\n"
        f"      (e / 32) % 2 = 1 ∧ e / 32 < 2 ^ 20 ∧ w16Witness ((e / 32 % 65536) / 2) = 0 ∧\n"
        f"      1 ≤ e % 32 ∧\n"
        f"      ∀ u : Nat, 1 ≤ u →\n"
        f"        iterSyracuse (e % 32) (2 ^ 20 * u + e / 32) < 2 ^ 20 * u + e / 32 :=\n"
        f"  fun e he => (w20Children_good.2.1 e he).2.2\n\n"
        f"theorem adaptive_sieve20_children_length : w20Children.length = {total_hits} := by\n"
        f"  simp only [w20Children, List.length_append,\n"
        f"    {len_txt}]\n\n"
        f"/-- The stage-2 residues are strictly increasing, hence pairwise distinct. -/\n"
        f"theorem adaptive_sieve20_children_sorted :\n"
        f"    w20Children.Pairwise (fun a b => a / 32 < b / 32) :=\n"
        f"  w20Children_good.2.2\n\n"
        f"/-- Stage-1 lift: a residue shielded at `W = 16` stays shielded on all `16` of its lifts\n"
        f"modulo `2^20` (the extra `4` bits `a` are absorbed into the upper part). -/\n"
        f"theorem adaptive_sieve20_base_lift (j : Nat) (hj : j < 32768) (hk : 0 < w16Witness j)\n"
        f"    (a u : Nat) (hau : 1 ≤ 16 * u + a) :\n"
        f"    iterSyracuse (w16Witness j) (2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1))) <\n"
        f"      2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1)) := by\n"
        f"  have h := window_shielded_sieve16_universal_sound j hj hk (16 * u + a) hau\n"
        f"  have he : 2 ^ 20 * u + (2 ^ 16 * a + (2 * j + 1)) = 2 ^ 16 * (16 * u + a) + (2 * j + 1) := by\n"
        f"    omega\n"
        f"  rw [he]\n"
        f"  exact h\n\n"
        f"/-- Adaptive density: `16 * 29,864 + {total_hits:,} = {density_val:,}` of the `524,288` odd residues modulo\n"
        f"`2^20` (about `93.95%`) are shielded. The two families are disjoint because every stage-2\n"
        f"residue has an unshielded parent (`adaptive_sieve20_child_sound`). -/\n"
        f"theorem adaptive_sieve20_density :\n"
        f"    16 * sumBelow (fun j => if 0 < w16Witness j then 1 else 0) 32768 + w20Children.length =\n"
        f"      {density_val} := by\n"
        f"  rw [window_shielded_sieve16_density, adaptive_sieve20_children_length]\n\n"
        f"private theorem w20Shard0_subset {{e : Nat}} (he : e ∈ w20Shard0) : e ∈ w20Children := by\n"
        f"  simp only [w20Children, List.mem_append, he, true_or]\n\n"
        f"/-- Non-vacuity witness: the first stage-2 child `r = {first_r}` (`k = {first_k}`) at\n"
        f"`n = 2^20 * {witness_u} + {first_r} = {witness_n:,} > 2^27`. -/\n"
        f"example : 134217728 < 2 ^ 20 * {witness_u} + {first_r} ∧\n"
        f"    iterSyracuse {first_k} (2 ^ 20 * {witness_u} + {first_r}) < 2 ^ 20 * {witness_u} + {first_r} :=\n"
        f"  ⟨by decide,\n"
        f"    (adaptive_sieve20_child_sound {first_e}\n"
        f"      (w20Shard0_subset (by rw [w20Shard0]; exact List.mem_cons_self))).2.2.2.2 {witness_u} (by decide)⟩\n\n"
        f"end CollatzLean\n"
    )
    pathlib.Path(out_path).write_text(SIEVE20_ENGINE_PREFIX + shards_txt + suffix, encoding="utf-8")


# ---------------------------------------------------------------------------
# Object #2 v4 / Attack B1 (part 1): second Hasse derivative + all-roots Galois equation
# ---------------------------------------------------------------------------

def bit_spread(n):
    """sum_i i (i - 1) b_i = P_n''(1)."""
    return 0 if n == 0 else bit_spread(n // 2) + 2 * v5.bit_moment(n // 2)


def word_polys(xs, ws):
    H = len(ws)

    def ones_after(t):
        return sum(map(lambda b: 1 if b else 0, ws[t + 1:H]))

    wd = reduce(lambda acc, t: acc + ((X + 1) ** ones_after(t) * X ** t if ws[t] else 0), range(H), sp.Integer(0))
    cm = reduce(
        lambda acc, t: acc + ((X + 1) ** ones_after(t) * X ** t * v5.bk_carry_poly(xs[t]).as_expr() if ws[t] else 0),
        range(H),
        sp.Integer(0),
    )
    return sp.expand(wd), sp.expand(cm)


def check_second_derivative(x0, H):
    xs, ws = v5.gen_mixed_traj(H, x0)
    A = sum(map(lambda b: 1 if b else 0, ws))
    wd, cm = word_polys(xs, ws)
    assert bit_spread(xs[0]) == int(sp.diff(v5.bin_poly(xs[0]).as_expr(), X, 2).subs(X, 1))
    pw1 = 2 ** (A - 1) if A >= 1 else 1
    pw2 = 2 ** (A - 2) if A >= 2 else 1
    lhs = (
        A * (A - 1) * pw2 * v5.popcount(xs[0])
        + 2 * A * pw1 * v5.bit_moment(xs[0])
        + 2 ** A * bit_spread(xs[0])
        + int(sp.diff(wd, X, 2).subs(X, 1))
        - (H * (H - 1) * v5.popcount(xs[H]) + 2 * H * v5.bit_moment(xs[H]) + bit_spread(xs[H]))
    )
    rhs = int(sp.diff(cm, X, 2).subs(X, 1)) - 2 * int(sp.diff(cm, X).subs(X, 1))
    assert lhs == rhs, (x0, H)
    return True


def check_galois_root_identity(reps):
    """Closed cycle 1 -> 2 -> 1 repeated: (2 - X) C == Wd modulo (X + 1)^A - X^S."""
    S = 2 * reps
    xs, ws = v5.gen_mixed_traj(S, 1)
    assert xs[S] == xs[0] == 1
    A = sum(map(lambda b: 1 if b else 0, ws))
    wd, cm = word_polys(xs, ws)
    modulus = sp.expand((X + 1) ** A - X ** S)
    assert sp.rem(sp.expand((2 - X) * cm - wd), modulus, X, domain="ZZ") == 0
    # Full polynomial closed-cycle identity (before specialising at a root).
    assert sp.expand(modulus * v5.bin_poly(1).as_expr() + wd - (2 - X) * cm) == 0
    return True


def verify_object2_second_moment_and_galois():
    assert all(map(lambda x0: check_second_derivative(x0, 12), [134217755, 201334303, 715827881, 27]))
    assert all(map(lambda H: check_second_derivative(134217729, H), range(0, 9)))
    assert all(map(check_galois_root_identity, range(1, 5)))
    # Foil: 3n - 1 at 5 breaks the single-step BK quotient (X + 1) P_5 - 1 - X P_7 = (2 - X) C with C = 0.
    assert sp.expand((X + 1) * v5.bin_poly(5).as_expr() - 1 - X * v5.bin_poly(7).as_expr()) == 0


# ---------------------------------------------------------------------------
# Object #3 v4 / Attack B1 (part 2): Phi_3 unit-circle classification + {0,1} height bound
# ---------------------------------------------------------------------------

def eis_mul(p, q):
    """(a + b w)(c + d w) with w^2 = -1 - w."""
    a, b = p
    c, d = q
    return (a * c - b * d, a * d + b * c - b * d)


def eis_pow(p, n):
    return reduce(lambda acc, _: eis_mul(acc, p), range(n), (1, 0))


def phi3_divides(A, S):
    return eis_pow((1, 1), A) == eis_pow((0, 1), S)


def verify_object3_phi3_and_height():
    def pair_ok(idx):
        A, S = idx // 61, idx % 61
        return phi3_divides(A, S) == (A % 2 == 0 and (2 * A) % 3 == S % 3)

    assert all(map(pair_ok, range(61 * 61)))
    # Cross-check a few against sympy polynomial remainders.
    def rem_ok(pr):
        A, S = pr
        return (sp.rem(sp.expand((X + 1) ** A - X ** S), X ** 2 + X + 1, X) == 0) == phi3_divides(A, S)

    assert all(map(rem_ok, [(2, 1), (4, 2), (6, 3), (5, 8), (2, 4), (3, 5), (12, 9), (11, 17)]))
    # Classical cycle shape 3^A < 2^S with A odd is always off-circle; e.g. (A, S) = (5, 8).
    assert not phi3_divides(5, 8)

    # Nonnegative-coefficient height bound |P(z)| <= P(1) max(1, |z|)^deg, squared exact check
    # at Gaussian rational points for carry polynomials.
    def height_ok(n):
        P = v5.bk_carry_poly(n)
        coeffs = list(map(int, P.all_coeffs()))[::-1]
        assert min(coeffs + [0]) >= 0
        re, im = Fraction(3, 5), Fraction(7, 5)
        val = reduce(
            lambda acc, c: (acc[0] + c * acc[2][0], acc[1] + c * acc[2][1],
                            (acc[2][0] * re - acc[2][1] * im, acc[2][0] * im + acc[2][1] * re)),
            coeffs,
            (Fraction(0), Fraction(0), (Fraction(1), Fraction(0))),
        )
        mod2 = re * re + im * im
        deg = len(coeffs) - 1
        return val[0] ** 2 + val[1] ** 2 <= sum(coeffs) ** 2 * max(Fraction(1), mod2) ** deg

    assert all(map(height_ok, [27, 255, 134217755, 715827881]))


# ---------------------------------------------------------------------------
# Object #4 v3 / Attack B2 (part 1): foil-complete joint (2, 3) cycle rigidity
# ---------------------------------------------------------------------------

def base3_count2(n):
    return 0 if n == 0 else (1 if n % 3 == 2 else 0) + base3_count2(n // 3)


def syr_carries(n):
    """syracuseCarries n = 2 popcount n + 1 - popcount (3 n + 1)."""
    return 2 * v5.popcount(n) + 1 - v5.popcount(3 * n + 1)


def cycle_stats(xs):
    S = len(xs)
    odd = list(filter(lambda x: x % 2 == 1, xs))
    A = len(odd)
    nxt = list(map(lambda t: xs[(t + 1) % S], range(S)))
    return {
        "A": A,
        "b3sum": sum(map(v5.base3_sum, xs)),
        "b3rhs": A + 2 * sum(map(v5.base3_double_carries, nxt)),
        "carry": sum(map(syr_carries, odd)),
        "carry_rhs": A + sum(map(v5.popcount, odd)),
    }


def verify_object4_joint_rigidity():
    triv = cycle_stats([1, 2])
    assert triv["b3sum"] == triv["b3rhs"] and triv["carry"] == triv["carry_rhs"]
    assert base3_count2(3 * 1 + 1) == base3_count2(1)
    assert all(map(lambda x: base3_count2(3 * x + 1) == base3_count2(x), range(0, 5000)))

    minus = cycle_stats([5, 7, 10])       # 3n - 1 shortcut cycle
    assert (minus["A"], minus["b3sum"], minus["b3rhs"]) == (2, 8, 8)      # ternary law ALONE survives
    assert (minus["carry"], minus["carry_rhs"]) == (8, 7)                 # binary carry law breaks it
    assert base3_count2(3 * 7 - 1) == 2 and base3_count2(7) == 1          # count2 invariance breaks it

    five = cycle_stats([13, 33, 83, 208, 104, 52, 26])                     # 5n + 1 shortcut cycle
    assert (five["A"], five["b3sum"], five["b3rhs"]) == (3, 33, 31), five  # ternary law breaks
    assert (five["carry"], five["carry_rhs"]) == (10, 12)                  # binary law breaks
    assert base3_count2(5 * 13 + 1) != base3_count2(13)
    # Parity corollary: sum base3Sum = A (mod 2) on genuine cycles, violated by 5n + 1? (33 vs 3: equal
    # parity, so parity alone does NOT break 5n + 1; only the exact laws do.)
    assert five["b3sum"] % 2 == five["A"] % 2


# ---------------------------------------------------------------------------
# Object #5 v3 / Attack B2 (part 2): bi-radix ScalePeel + cascade at SieveFloor (2^28)
# ---------------------------------------------------------------------------

def word_c(ws):
    """wordC S w = sum_{w_k} 3^(ones after k) 2^k."""
    S = len(ws)
    return sum(map(lambda k: 3 ** sum(ws[k + 1:S]) * 2 ** k if ws[k] else 0, range(S)))


def peel_search(D, r, depth):
    """Reachable residues via r + c D = 2^g 3^a r' (c in -2..2), returning shortest chain to |r'| < D."""
    def moves(cur):
        def one(c):
            v = cur + c * D
            if v == 0:
                return None
            g = (abs(v) & -abs(v)).bit_length() - 1
            w = v >> g
            a = reduce(lambda acc, _: acc + 1 if w % (3 ** (acc + 1)) == 0 else acc, range(40), 0)
            return (c, g, a, w // 3 ** a) if (g + a) >= 1 else None
        return list(filter(None, map(one, [-2, -1, 0, 1, 2])))

    def go(frontier, d):
        done = list(filter(lambda ch: abs(ch[-1][3]) < D if ch else False, frontier))
        if done or d == 0:
            return done
        nxt = reduce(lambda acc, ch: acc + list(map(lambda mv: ch + [mv], moves(ch[-1][3] if ch else r))), frontier, [])
        return go(nxt, d - 1)

    return go([[]], depth)


def cascade_ratio(bits, m):
    ccm.X0 = 1 << bits
    convs = ccm.continued_fraction_convergents(ccm.GAMMA, 26)

    def cand(idx):
        _, _an, S, A, lam = convs[idx]
        next_a = convs[idx + 1][1]
        r1 = list(map(lambda k: (k * A, k * lam), range(1, min(next_a + 2, 10)))) if (lam > 0 and A >= 306) else []
        lam_prev, S_prev, A_prev = convs[idx - 1][4], convs[idx - 1][2], convs[idx - 1][3]

        def semi(j):
            lj = Decimal(j * S + S_prev) * ccm.LN2 - Decimal(j * A + A_prev) * ccm.LN3
            return (j * A + A_prev, lj) if lj > 0 else None

        r2 = list(filter(None, map(semi, range(1, next_a)))) if (lam < 0 and lam_prev > 0 and A >= 306) else []
        return r1 + r2

    cands = reduce(lambda a, b: a + b, map(cand, range(1, len(convs) - 1)), [])
    tabs = list(map(ccm.int_staircase_from_K, range(bits + 1, bits + 19)))
    return max(map(lambda c: min(map(lambda ke: ccm.eval_single_K(m, c[0], ke) / c[1], tabs)), cands))


def verify_object5_scale_peel_and_cascade():
    # Bi-radix peel: r + c D = 2^g 3^a r' splits as peel2 then peel3 with c = 0.
    ws = [True, True, False, True, False, True, False, True, False, False, True]
    A, S = sum(ws), len(ws)
    D = 2 ** S - 3 ** A
    assert D > 0 and D % 2 != 0 and D % 3 != 0
    chains = peel_search(D, word_c(ws), 3)
    r_ok = list(filter(lambda ch: ch[-1][3] != 0 and (word_c(ws) % D != 0), chains))
    print(f"  ScalePeel sample: S={S}, A={A}, D={D}, wordC={word_c(ws)}, chains<=3: {len(chains)}")
    assert (word_c(ws) % D != 0) and (not chains or r_ok)

    r27 = list(map(lambda m: float(cascade_ratio(27, m)), range(24, 31)))
    r28 = list(map(lambda m: float(cascade_ratio(28, m)), range(24, 31)))
    print("  cascade single-K ratios (m = 24..30) at 2^27:", list(map(lambda v: round(v, 4), r27)))
    print("  cascade single-K ratios (m = 24..30) at 2^28:", list(map(lambda v: round(v, 4), r28)))
    assert all(map(lambda m: cascade_ratio(28, m) < 1, range(24, 29)))
    # The single-threshold model above is pessimistic at m = 29 (ratio > 1); the kernel-checked
    # proof in CollatzLean/ExcursionCascade28Cond.lean closes m <= 29 at SieveFloor (2^28) with a
    # sharper K = 38 low-circuit count. Python is guidance only; Lean is the authority.
    assert cascade_ratio(28, 29) > 1 and cascade_ratio(27, 26) > 1
    ccm.X0 = 1 << 27


# ---------------------------------------------------------------------------
# Object #6 v3 / Attack A2 / Barrier B-29: streak burnout + pre-Mersenne whip
# ---------------------------------------------------------------------------

def lsb_ones_run(n):
    return v5.val2(n + 1)


def pre_mersenne_seed(m):
    return (2 ** (2 * m + 3) - 5) // 3


def whip_pot(g, alpha, beta, n):
    return g(n) + alpha * v5.popcount(n) + beta * lsb_ones_run(n)


def whip_blocked(g, alpha, beta, m):
    s, M, T = pre_mersenne_seed(m), 2 ** (2 * m + 1) - 1, 3 * 2 ** (2 * m) - 1
    V = lambda n: whip_pot(g, alpha, beta, n)
    return not (V(T) < V(M) and (V(M) < V(s) or V(T) < V(s)))


def verify_object6_burnout_and_whip():
    def burnout(n):
        L = lsb_ones_run(n)
        return L < 2 or (v5.syracuse_val(n) == 1 and lsb_ones_run(v5.syracuse_step(n)) == L - 1)

    assert all(map(burnout, range(1, 20001, 2)))
    assert all(map(lambda i: (3 * (i // 40) + 1) != 2 * (2 ** (i % 40 + 1) - 1), range(40 * 400)))

    def family(m):
        s, M, T = pre_mersenne_seed(m), 2 ** (2 * m + 1) - 1, 3 * 2 ** (2 * m) - 1
        return (
            (2 ** (2 * m + 3) - 5) % 3 == 0 and s % 2 == 1
            and v5.syracuse_step(s) == M and v5.syracuse_step(M) == T
            and M < s < T
            and (v5.popcount(s), v5.popcount(M), v5.popcount(T)) == (m + 1, 2 * m + 1, 2 * m + 1)
            and (lsb_ones_run(s), lsb_ones_run(M), lsb_ones_run(T)) == (1, 2 * m + 1, 2 * m)
        )

    assert all(map(family, range(1, 41)))
    assert pre_mersenne_seed(14) == 715827881 > THRESH and pre_mersenne_seed(13) > THRESH > pre_mersenne_seed(12)
    # The middle state M_m = 2^(2m+1) - 1 exceeds 2^27 only from m = 14 (M_13 = 2^27 - 1).
    assert 2 ** (2 * 13 + 1) - 1 < THRESH < 2 ** (2 * 14 + 1) - 1
    assert v5.syracuse_step(715827881) == 536870911 == 2 ** 29 - 1 and v5.syracuse_step(536870911) == 805306367

    gs = [lambda n: Fraction(0), lambda n: Fraction(n), lambda n: Fraction(n.bit_length()),
          lambda n: Fraction(16 * n.bit_length()), lambda n: Fraction(n, 1 << 20)]
    alphas = list(map(lambda i: Fraction(i, 3), range(0, 40)))
    betas = list(map(lambda i: Fraction(i, 2), range(-40, 400)))

    def grid_ok(idx):
        g = gs[idx % len(gs)]
        alpha = alphas[(idx // len(gs)) % len(alphas)]
        beta = betas[idx // (len(gs) * len(alphas))]
        return whip_blocked(g, alpha, beta, 14) and whip_blocked(g, alpha, beta, 15)

    assert all(map(grid_ok, range(len(gs) * len(alphas) * len(betas))))
    # Escape direction (alpha < 0): g = 0, alpha = -10, beta = 1 decreases on both whip states.
    assert not whip_blocked(gs[0], Fraction(-10), Fraction(1), 14)
    assert whip_pot(gs[0], -10, 1, 2 ** 29 - 1) == -261 and whip_pot(gs[0], -10, 1, 805306367) == -262
    assert whip_pot(gs[0], -10, 1, 715827881) == -149

    # Cross-fiber Bridge 3: backward mod-3 ancestor filter. 2^v * S(m) = 1 (mod 3) for every m, and a
    # step landing on 2^B - 1 forces B odd and v even; the 3n - 1 foil flips the congruence to 2.
    def ancestor_ok(m):
        v, nx = v5.syracuse_val(m), v5.syracuse_step(m)
        mers = (nx & (nx + 1)) == 0
        return ((1 << v) * nx) % 3 == 1 and ((not mers) or ((nx + 1).bit_length() - 1) % 2 == 1 and v % 2 == 0)

    assert all(map(ancestor_ok, range(1, 200001, 2)))
    assert (2 * v5.odd_part(3 * 5 - 1)) % 3 == 2

    # ClusterTape.iterExact: iterate v5 step_exact and compare against iterSyracuse.
    def iter_exact(k, tape):
        return reduce(lambda acc, _: v5.step_exact(acc[0], acc[1]), range(k), tape)

    tape = (15, [(4, 1), (10, 3), (20, 5)])
    n0 = v5.tape_eval(*tape)

    def tape_ok(k):
        c0, cells = iter_exact(k, tape)
        return v5.tape_eval(c0, cells) == v5.iter_syracuse(k, n0) and len(cells) <= len(tape[1])

    assert n0 > THRESH and all(map(tape_ok, range(0, 30)))


KILL_SWITCH_TABLE = """
Kill-switch check (Phase 64 constructs; all are exact identities / barriers, none is a global Lyapunov claim)
| Construct                          | 3n-1 (5, 17)                    | Z[1/6] ghost (-5/7)              | 5n+1 (13, 17)                   | Density-1          |
| Overflow carry transfer + W=20     | uses +1 valuations pointwise    | residues r < 2^20 are in N       | 3^t slope enters hratio 3^k<2^S | pointwise, all u>=1|
| 2nd Hasse moment / Galois roots    | BK quotient is 0 at 5 (X+1)P-1  | binPoly needs n in N             | (X+1) -> (X+4) changes identity | exact identity     |
| Phi_3 classification / height      | n/a (root geometry of cycle eq) | {0,1} coefficients force N       | (z+4)^A = z^S has other roots   | exact              |
| Joint (2,3) rigidity               | carry law 8 != 7, count2 2 != 1 | base-3 digits need N             | 33 != 31, 10 != 12              | exact on each cycle|
| ScalePeel bi-radix + m<=28 cascade | D = 2^S-3^A sign/size specific  | divisibility D | wordC is N-test | log2 5 > 2 kills 3^A < 2^S      | every cycle        |
| Streak burnout / B-29 whip         | +1 gives val2(n+1) burnout      | lsbOnesRun finite only on N      | 5n+1 burnout law differs        | pointwise barrier  |
"""


def verify_ast_clean(path_str):
    tree = ast.parse(pathlib.Path(path_str).read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    hits = list(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert not hits, f"AST loop/comprehension violation: {hits}"
    print("AST_CLEAN")


def verify_bridges_gap_checks():
    """Exact checks for the 3 closed Phase 64 gaps: Bridge 1 (dX dY & orbit tiling), Bridge 3 (mod 9)."""
    SX, SY = sp.symbols("X Y")

    def srow(stile, r, top):
        def step(acc, d):
            out, cur = acc
            s, e = stile(cur, d)
            return out + [s], e
        return reduce(step, top, ([], r))

    def sgrid(stile, left, top):
        def step(acc, l):
            cur_top, rights = acc
            bot, r_out = srow(stile, l, cur_top)
            return bot, rights + [r_out]
        return reduce(step, left, (top, []))

    def poly_x(xs):
        return sum(map(lambda pr: pr[1] * SX ** pr[0], enumerate(xs)), sp.Integer(0))

    def poly_y(ys):
        return sum(map(lambda pr: pr[1] * SY ** pr[0], enumerate(ys)), sp.Integer(0))

    def flux_r(stile, left, top):
        def row_r(r, ds):
            return reduce(
                lambda acc, pr: (acc[0] + pr[1] * SY ** pr[0], stile(acc[1], pr[1])[1]),
                enumerate(ds),
                (sp.Integer(0), r),
            )[0] if False else reduce(
                lambda acc, jd: (acc[0] + acc[1] * SY ** jd[0], stile(acc[1], jd[1])[1]),
                enumerate(ds),
                (sp.Integer(0), r),
            )[0]
        return reduce(
            lambda acc, il: (acc[0] + SX ** il[0] * row_r(il[1], acc[1]), srow(stile, il[1], acc[1])[0]),
            enumerate(left),
            (sp.Integer(0), top),
        )[0]

    def flux_d(stile, left, top):
        return reduce(
            lambda acc, il: (acc[0] + SX ** il[0] * poly_y(acc[1]), srow(stile, il[1], acc[1])[0]),
            enumerate(left),
            (sp.Integer(0), top),
        )[0]

    def bal23(r, d):
        s = (3 * r + d + 1) // 2
        return (s, 3 * r + d - 2 * s)

    def unsign23(r, d):
        return ((3 * r + d) // 2, (3 * r + d) % 2)

    def check_mixed_partial(p, q, stile, left, top):
        R = flux_r(stile, left, top)
        D = flux_d(stile, left, top)
        bot, right = sgrid(stile, left, top)
        PR, PL, PB, PT = poly_x(right), poly_x(left), poly_y(bot), poly_y(top)
        stokes = sp.expand((q * SY - 1) * SX * R - (p - SX) * SY * D -
                           (SX * (SY ** len(top) * PR - PL) + p * SY * (SX ** len(left) * PB - PT)))
        assert stokes == 0
        ev = lambda P: int(P.subs({SX: 1, SY: 1}))
        evX = lambda P: int(sp.diff(P, SX).subs({SX: 1, SY: 1}))
        evY = lambda P: int(sp.diff(P, SY).subs({SX: 1, SY: 1}))
        evXY = lambda P: int(sp.diff(sp.diff(P, SY), SX).subs({SX: 1, SY: 1}))
        lhs = (
            (q - 1) * evXY(R) - (p - 1) * evXY(D)
            + q * evX(R) - (p - 1) * evX(D)
            + (q - 1) * evY(R) + evY(D)
            + q * ev(R) + ev(D)
        )
        rhs = len(top) * (ev(PR) + evX(PR)) + p * len(left) * (ev(PB) + evY(PB))
        assert lhs == rhs

    check_mixed_partial(2, 3, bal23, [1, -1, 0, 1], [-1, 1, 0, -1, 1])
    check_mixed_partial(2, 3, unsign23, [1, 0, 1, 1, 0], [1, 0, 2])
    check_mixed_partial(2, 3, bal23, [0, 0], [1, -2, -2, -2])

    # 1-column odd step base-2 carry conservation from signed_stokes_unit_projection
    def col_base2_ok(n):
        H = max(1, (3 * n + 1).bit_length())
        left = list(map(lambda i: (n >> i) & 1, range(H)))
        bot, right = sgrid(unsign23, left, [1])
        assert bot == [0] and sum(right) == v5.popcount(3 * n + 1)
        D_11 = int(flux_d(unsign23, left, [1]).subs({SX: 1, SY: 1}))
        R_11 = int(flux_r(unsign23, left, [1]).subs({SX: 1, SY: 1}))
        return (R_11 == sum(left) and
                (D_11 - 1 - sum(left)) == syr_carries(n) and
                2 * R_11 - D_11 == sum(right) - sum(left) + 2 * (sum(bot) - 1))

    assert all(map(col_base2_ok, [1, 3, 27, 134217743]))

    # 1-row halving base-3 Kummer conservation from signed_stokes_unit_projection
    def msb_base3(m):
        ds = [] if m == 0 else list(
            reduce(lambda acc, _: (acc[0] // 3, [acc[0] % 3] + acc[1]) if acc[0] > 0 else acc,
                   range(m.bit_length() + 1), (m, []))[1]
        )
        return ds

    def row_base3_ok(k):
        top = msb_base3(2 * k)
        bot, right = sgrid(unsign23, [0], top)
        assert right == [0] and sum(bot) == v5.base3_sum(k)
        R_11 = int(flux_r(unsign23, [0], top).subs({SX: 1, SY: 1}))
        return R_11 == v5.base3_double_carries(k) and 2 * sum(bot) - sum(top) - 2 * R_11 == 0

    assert all(map(row_base3_ok, [1, 14, 27, 134217743]))

    # Bridge 3 mod-9 two-step pre-Mersenne ancestor filter
    # 2^(v1+v2) * (2^B - 1) = (3 + 2^v1) (mod 9); for v2 = 2: B%6 = 3 impossible; B%6 = 1 -> v1 even; B%6 = 5 -> v1 odd
    assert v5.syracuse_step(477218587) == 715827881 and v5.syracuse_step(715827881) == (1 << 29) - 1
    assert v5.syracuse_val(477218587) == 1 and v5.syracuse_val(715827881) == 2
    assert v5.syracuse_step(3817748705) == 2863311529 and v5.syracuse_step(2863311529) == (1 << 31) - 1
    assert v5.syracuse_val(3817748705) == 2 and v5.syracuse_val(2863311529) == 2
    assert all(map(
        lambda v1: (4 * (1 << v1) * ((1 << 27) - 1)) % 9 != (3 + (1 << v1)) % 9,
        range(0, 60),
    ))


def main():
    hits = verify_object1_overflow_and_sieve20()
    print("OBJECT1_OK (2904 survivors, 14733 child hits, 492557 / 524288)")
    verify_object2_second_moment_and_galois()
    print("OBJECT2_OK")
    verify_object3_phi3_and_height()
    print("OBJECT3_OK")
    verify_object4_joint_rigidity()
    print("OBJECT4_OK")
    verify_object5_scale_peel_and_cascade()
    print("OBJECT5_OK")
    verify_object6_burnout_and_whip()
    print("OBJECT6_OK")
    verify_bridges_gap_checks()
    print("BRIDGES_GAPS_OK")
    print(KILL_SWITCH_TABLE)
    verify_ast_clean(__file__)
    if "--emit-lean" in sys.argv[1:]:
        meta = emit_sieve20_cert(hits, "CollatzLean/AdaptiveCarrySieve20Cert.lean")
        emit_sieve20_lean(meta, len(hits), hits[0], "CollatzLean/AdaptiveCarrySieve20.lean")
        print("EMIT_LEAN_DONE", len(meta), "shards")
        print("\n".join(map(lambda t: f"  shard {t[0]}: first r={t[1][0]}, last r={t[1][1]}, len={t[1][2]}", enumerate(meta))))
    print("SIX_OBJECTS_V6_LAB_ALL_PASSED")


if __name__ == "__main__":
    main()
