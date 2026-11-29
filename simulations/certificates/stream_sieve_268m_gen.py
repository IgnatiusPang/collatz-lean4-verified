"""Generator for the kernel-checked 2^28 streaming DropTree sieve (`StreamSieve268M*.lean`).

Exact `int` arithmetic only; loop-free and comprehension-free (recursion / map / reduce).

Python mirrors of the Lean checkers in `CollatzLean/StreamSieve16M.lean` and
`CollatzLean/StreamSieve33M.lean`:

  * `node_drops`        <->  `fastNodeDrops22b`
  * `ge2_need`          <->  `fastDropsFromGe2` (returns the least fuel making it `true`)
  * `leaf_need`         <->  `fastLeafQ8`       (least fuel over quotients 8..15)
  * `analyze`           <->  `fastStreamQ8_15`  (leaf count, least fuel, shard plan)

Usage:
  python stream_sieve_268m_gen.py selfcheck          # reproduce the 2^27 level (depth 23)
  python stream_sieve_268m_gen.py stats              # depth-24 leaf count / least fuel / shards
  python stream_sieve_268m_gen.py probe  OUT.lean    # one max-size rfl shard (timing probe)
  python stream_sieve_268m_gen.py emit   OUT_DIR     # write StreamSieve268M{A,B,...}.lean
"""
import sys
from functools import reduce

sys.setrecursionlimit(100000)

FUEL_CAP = 100000
SHARD_CAP = 5040
FILE_BUDGET = 60000
ROOT_DEPTH = 24
FUEL_MARGIN = 14
HEARTBEATS = 128000000
ROOT = (1, 0, 1, 0)


def node_drops(a0, b0, a, b):
    return (a0 == 2 and b0 == 0) or (a0 == 4 and b0 == 1) or (a < a0 and b < b0 and 1 <= b)


def ge2_need(m, x, used):
    """Least fuel for `fastDropsFromGe2 f m x = true` (None above FUEL_CAP)."""
    if used >= FUEL_CAP:
        return None
    k, r = divmod(x, 4)
    if r == 0:
        return used + 1 if k < m else ge2_need(m, k, used + 1)
    if r == 1:
        nx = 3 * k + 1
        return used + 1 if nx < m else ge2_need(m, nx, used + 1)
    if r == 2:
        return used + 1 if 2 * k + 1 < m else ge2_need(m, 3 * k + 2, used + 1)
    return ge2_need(m, 9 * k + 8, used + 1)


def drops_leaf_need(m, x):
    """Least fuel for `fastDropsLeaf f m x = true`; None when no fuel works."""
    if x < m:
        return 0 if 1 <= x else None
    return ge2_need(m, x, 0)


def leaf_need(a0, b0, a, b):
    needs = tuple(map(lambda q: drops_leaf_need(a0 * q + b0, a * q + b), range(8, 16)))
    return None if None in needs else max(needs)


def children(state):
    a0, b0, a, b = state
    ev_l = b % 2 == 0
    b_r0 = b + a
    ev_r = b_r0 % 2 == 0
    left = (2 * a0, b0, a if ev_l else 3 * a, b // 2 if ev_l else (3 * b + 1) // 2)
    right = (2 * a0, b0 + a0, a if ev_r else 3 * a,
             b_r0 // 2 if ev_r else (3 * b_r0 + 1) // 2)
    return left, right


def analyze(d, state):
    """Mirror of `fastStreamQ8_15 d _ state`.

    Returns a record `(kind, d, state, leaves, need, kids)` where `need` is the least fuel
    making the subtree `true` (None if some leaf never drops), and `kind` is 'rfl' for a
    shard of at most SHARD_CAP leaves or 'glue' for a split node."""
    if node_drops(*state):
        return ('rfl', d, state, 0, 0, ())
    if d == 0:
        return ('rfl', d, state, 1, leaf_need(*state), ())
    left, right = children(state)
    rl = analyze(d - 1, left)
    rr = analyze(d - 1, right)
    leaves = rl[3] + rr[3]
    need = None if (rl[4] is None or rr[4] is None) else max(rl[4], rr[4])
    if leaves <= SHARD_CAP:
        return ('rfl', d, state, leaves, need, ())
    return ('glue', d, state, leaves, need, (rl, rr))


def state_at(a0_target, b0_target, state):
    """State reached at node `(a0_target, b0_target)` by descending from `state`."""
    if state[0] == a0_target:
        return state
    left, right = children(state)
    return state_at(a0_target, b0_target, right if (b0_target // state[0]) % 2 else left)


def count_kind(rec, kind):
    return (1 if rec[0] == kind else 0) + sum(map(lambda r: count_kind(r, kind), rec[5]))


def max_shard(rec):
    if rec[0] == 'rfl':
        return rec
    return max(map(max_shard, rec[5]), key=lambda r: r[3])


def name_of(rec):
    return 'q268m_%d_%d' % (rec[2][0], rec[2][1])


def stmt_of(rec, fuel):
    return 'fastStreamQ8_15 %d %d %d %d %d %d = true' % ((rec[1], fuel) + rec[2])


def rfl_text(rec, fuel, vis):
    return ('set_option maxRecDepth 100000 in\n'
            'set_option maxHeartbeats %d in\n'
            '%stheorem %s : %s := rfl\n' % (HEARTBEATS, vis, name_of(rec), stmt_of(rec, fuel)))


def glue_text(rec, fuel, vis):
    rl, rr = rec[5]
    args = (rec[1] - 1, fuel) + rec[2] + (rl[2][0], rr[2][1], rl[2][2], rl[2][3], rr[2][2], rr[2][3])
    return ('%stheorem %s : %s := by\n'
            '  have s := fastStreamQ8_15_false_step_33a %d %d %d %d %d %d %d %d %d %d %d %d\n'
            '    (by decide) rfl rfl rfl rfl rfl rfl\n'
            '  rw [s]\n'
            '  simp only [%s, %s, Bool.and_self]\n'
            % ((vis, name_of(rec), stmt_of(rec, fuel)) + args + (name_of(rl), name_of(rr))))


def lemma_text(rec, fuel, vis):
    return rfl_text(rec, fuel, vis) if rec[0] == 'rfl' else glue_text(rec, fuel, vis)


def unit_texts(rec, fuel, is_root):
    """Post-order lemma texts for a whole file unit (root public, the rest private)."""
    below = reduce(lambda acc, r: acc + unit_texts(r, fuel, False), rec[5], ())
    return below + (lemma_text(rec, fuel, '' if is_root else 'private '),)


def split_units(rec):
    """`(units, top)`: maximal subtrees within FILE_BUDGET, and the glue nodes above them."""
    if rec[3] <= FILE_BUDGET:
        return (rec,), ()
    parts = tuple(map(split_units, rec[5]))
    units = reduce(lambda acc, p: acc + p[0], parts, ())
    top = reduce(lambda acc, p: acc + p[1], parts, ())
    return units, top + (rec,)


def pack_units(units):
    """Greedy DFS-order packing of units into files of at most FILE_BUDGET leaves."""
    def step(acc, unit):
        files, cur, load = acc
        if cur and load + unit[3] > FILE_BUDGET:
            return files + (cur,), (unit,), unit[3]
        return files, cur + (unit,), load + unit[3]
    files, cur, _ = reduce(step, units, ((), (), 0))
    return files + ((cur,) if cur else ())


def module_name(i):
    return 'StreamSieve268M' + 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'[i]


def file_header(i, n_files, group, fuel, total_leaves):
    prev = 'CollatzLean.StreamSieve134MB' if i == 0 else 'CollatzLean.' + module_name(i - 1)
    leaves = sum(map(lambda u: u[3], group))
    shards = sum(map(lambda u: count_kind(u, 'rfl'), group))
    roots = ', '.join(map(lambda u: '`(%d, %d)`' % (u[2][0], u[2][1]), group))
    return ('import %s\n\nnamespace CollatzLean\n\n'
            '/-!\n# Phase 65 (%s of %d): Streaming `2^28 = 268,435,456` Verification\n\n'
            'Part of the single-pass streaming binary `DropTree` verification across\n'
            '`[134,217,729, 268,435,456]` (`q ∈ {8..15}` mod `2^24`, root depth `24`, `sFuel = %d`,\n'
            '`%d` leaves in total). This part certifies the subtrees rooted at\n%s\n'
            '(`%d` leaves, `%d` kernel `rfl` shards of at most `%d` leaves each).\n\n'
            'Generated by `simulations/certificates/stream_sieve_268m_gen.py`; do not edit by hand.\n-/\n\n'
            % (prev, 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'[i], n_files, fuel, total_leaves, roots,
               leaves, shards, SHARD_CAP))


FINAL_THEOREMS = '''
/-- Every integer `m ∈ [134,217,729, 268,435,456]` strictly drops below `m` in finite Collatz steps. -/
theorem drops_verified_134m_to_268m (m : Nat) (hlo : 134217729 ≤ m) (hhi : m ≤ 268435456) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
  · exact ⟨1, iterCollatz_pos 1 268435456 (by decide), even_drops_in_one 268435456 (by decide) (by decide)⟩
  · have h224 : (2 : Nat) ^ 24 = 16777216 := rfl
    have hq_lo : 8 ≤ m / 2 ^ 24 := by rw [h224]; omega
    have hq_hi : m / 2 ^ 24 < 16 := by rw [h224]; omega
    exact fastStreamQ8_15_sound 24 @FUEL@ 1 0 1 0 m 0 m
      (by decide) (by decide) (by omega) (by omega) (by simp [iterShortcut])
      hq_lo hq_hi root_268m_q8_15

/-- Full Kernel-Verified Collatz Convergence up to **`2^28 = 268,435,456`**:
    every integer `1 ≤ n ≤ 268,435,456` reaches `1`. -/
theorem collatz_verified_up_to_268435456 :
    ∀ n, 1 ≤ n → n ≤ 268435456 → CollatzReachesOne n := by
  intro n hn1 hn_le
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m ≤ 268435456 → CollatzReachesOne m) n ?_ hn1 hn_le
  intro m ih hm1 hm_le
  rcases Nat.lt_or_ge m 134217729 with hle134 | hgt134
  · exact collatz_verified_up_to_134217728 m hm1 (by omega)
  · obtain ⟨k, hk1, hkd⟩ := drops_verified_134m_to_268m m hgt134 hm_le
    obtain ⟨k', hk'⟩ := ih (iterCollatz k m) hkd hk1 (by omega)
    exact ⟨k + k', by rw [iterCollatz_add]; exact hk'⟩

/-- No integer `n ∈ [1, 268,435,456]` can belong to a nontrivial Collatz cycle. -/
theorem no_nontrivial_cycle_up_to_268435456 :
    ∀ n p, 1 ≤ n → n ≤ 268435456 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn_le hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_268435456 n hn1 hn_le)

/-- Every element visited along any nontrivial Collatz cycle satisfies `268,435,457 ≤ iterCollatz j n`. -/
theorem nontrivial_cycle_all_ge_268435457 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, 268435457 ≤ iterCollatz j n := by
  intro j
  rcases Nat.lt_or_ge (iterCollatz j n) 268435457 with hj_lt | hj_ge
  · exfalso
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    obtain ⟨k, hk⟩ := collatz_verified_up_to_268435456 (iterCollatz j n) hj_pos (by omega)
    have hreach_n : CollatzReachesOne n := ⟨j + k, by rw [iterCollatz_add]; exact hk⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  · exact hj_ge

/-- Non-vacuity: the new range `(2^27, 2^28]` is inhabited and covered, e.g. `n = 200,000,001`. -/
example : ∃ n, 134217728 < n ∧ n ≤ 268435456 ∧ CollatzReachesOne n :=
  ⟨200000001, by decide, by decide,
    collatz_verified_up_to_268435456 200000001 (by decide) (by decide)⟩
'''


def top_text(top, fuel):
    """Glue above the file units, ending with the (renamed) root lemma."""
    def one(rec):
        text = glue_text(rec, fuel, 'private ')
        return text.replace('theorem %s :' % name_of(rec), 'theorem root_268m_q8_15 :') \
            if rec[2] == ROOT else text
    return '\n'.join(map(one, top))


def file_text(i, n_files, group, top, fuel, total_leaves):
    body = '\n'.join(reduce(lambda acc, u: acc + unit_texts(u, fuel, True), group, ()))
    tail = ('\n' + top_text(top, fuel) + FINAL_THEOREMS.replace('@FUEL@', str(fuel))) \
        if i == n_files - 1 else ''
    return file_header(i, n_files, group, fuel, total_leaves) + body + tail + '\nend CollatzLean\n'


def write_file(path, text):
    with open(path, 'w') as handle:
        handle.write(text)
    return path


def selfcheck():
    rec = analyze(23, ROOT)
    expected = (((512, 27), (512, 27, 2187, 121)),
                ((2048, 283), (2048, 283, 6561, 911)),
                ((512, 511), (512, 511, 19683, 19682)),
                ((8192, 8191), (8192, 8191, 1594323, 1594322)),
                ((128, 63), (128, 63, 729, 364)))
    states_ok = all(map(lambda e: state_at(e[0][0], e[0][1], ROOT) == e[1], expected))
    print('depth 23: leaves=%d least_fuel=%s states_ok=%s' % (rec[3], rec[4], states_ok))
    ok = rec[3] == 168807 and rec[4] is not None and rec[4] <= 190 and states_ok
    print('SELFCHECK', 'PASS' if ok else 'FAIL')
    return ok


def report(rec):
    units, top = split_units(rec)
    files = pack_units(units)
    print('depth %d: leaves=%d least_fuel=%s rfl_shards=%d glue=%d max_shard_leaves=%d'
          % (rec[1], rec[3], rec[4], count_kind(rec, 'rfl'), count_kind(rec, 'glue'),
             max_shard(rec)[3]))
    print('files=%d leaves_per_file=%s top_glue=%d'
          % (len(files), tuple(map(lambda g: sum(map(lambda u: u[3], g)), files)), len(top)))
    return files, top


def main(argv):
    mode = argv[1] if len(argv) > 1 else 'stats'
    if mode == 'selfcheck':
        return 0 if selfcheck() else 1
    rec = analyze(ROOT_DEPTH, ROOT)
    if rec[4] is None:
        print('FAILURE: some residue class does not drop within FUEL_CAP=%d' % FUEL_CAP)
        return 1
    fuel = rec[4] + FUEL_MARGIN
    files, top = report(rec)
    print('fuel chosen = %d (least %d + margin %d)' % (fuel, rec[4], FUEL_MARGIN))
    if mode == 'probe':
        shard = max_shard(rec)
        text = ('import CollatzLean.StreamSieve134MB\n\nnamespace CollatzLean\n\n'
                + rfl_text(shard, fuel, '') + '\nend CollatzLean\n')
        print('probe shard leaves=%d ->' % shard[3], write_file(argv[2], text))
    if mode == 'emit':
        paths = tuple(map(
            lambda ig: write_file('%s/%s.lean' % (argv[2], module_name(ig[0])),
                                  file_text(ig[0], len(files), ig[1], top, fuel, rec[3])),
            enumerate(files)))
        print('\n'.join(paths))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
