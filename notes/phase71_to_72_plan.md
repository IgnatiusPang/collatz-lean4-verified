# Phase 71–72 `/plan`: Mahler `(3/2)^W` Density Bound, `Φ_5` Deficit Triage & Tight-Constant Propagation

## Hard Guardrails
- Keep repository **private**; do not tag/release or touch `CollatzLean/WideTightGapPartition.lean`.
- Lean 4 `v4.36.0`: zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, zero custom axioms; never run `lake clean` or `-j`; build `CollatzAnalytic` and `CollatzSynthesis` with `lake build --offline`.
- All new `simulations/` scripts must pass the loop-free AST check (`map`/`filter`/`reduce`, zero `for`/`while`/comprehensions).
- Preserve all existing theorem signatures unchanged (add sharpened companions beside old ones).
- Follow the double-sided protocol (`notes/WALLS_RESEARCH_GUIDE.md` Section 5) and verify `python3 simulations/barriers/ledger_sync_check.py` after any `BARRIER_LEDGER.md` / `BarrierRegistry.lean` edit.

---

## Track 1 (Recommended, Parallel with Track 2) — Mahler `(3/2)^W` Survivor Bound & `X^{log₂(3/2)}` Density Theorem

### Mathematical Proof Blueprint (100% Elementary, Pure `ℚ` / `ℝ`, Zero Measure Theory)
Building directly on `CollatzSynthesis/CollatzSynthesis/MahlerTwoAdicItinerary.lean` (`mahler_step_core`, `mahlerStep`, `mahlerIter`):

1. **Interval partition on `[0, 1/2)`:** Under `mahler_step_core`, the fractional part $\theta_k = \mathrm{fract}((3/2)^k \xi) \in [0, 1/2)$ evolves by the piecewise-linear expanding map
   $$f(\theta) = \begin{cases} \frac{3}{2}\theta & \theta \in [0, 1/3), \\ \frac{3}{2}\theta - \frac{1}{2} & \theta \in [1/3, 1/2). \end{cases}$$
   Each surviving parity word $\epsilon \in \{0, 1\}^W$ (equivalently each surviving residue class $r \bmod 2^W$ at horizon $W + 1$, via the bijection `r mod 2^W ↔ parity word of length W`) corresponds to a **non-empty half-open interval** $J(\epsilon) \subseteq [0, 1/2)$, and these intervals are **pairwise disjoint** with $f^W(J(\epsilon)) = [0, c_\epsilon)$ for some $c_\epsilon \in (0, 1/2]$.
2. **Call $J(\epsilon)$ *full* if $f^W(J(\epsilon)) = [0, 1/2)$**, and let $F_W$ be the number of full intervals and $N_W$ the total number of intervals at step $W$.
3. **Key splitting inequality (`N_W - N_{W-1} ≤ F_W`, exact equality in practice):**
   At step $W - 1 \to W$, a step-$(W-1)$ interval $J$ with image $[0, c_J)$ splits into **2** pieces if and only if $c_J > 1/3$ (otherwise it stays 1 piece). Whenever $c_J > 1/3$, its left child $J_0$ has $f^{W-1}(J_0) = [0, 1/3)$, hence $f^W(J_0) = [0, 1/2)$ — a **distinct full interval at step $W$**. Therefore every extra interval created at step $W$ maps injectively to a full interval at step $W$:
   $$N_W - N_{W-1} \le F_W.$$
4. **Full-interval length bound (`F_W ≤ (3/2)^W`):**
   Every full interval $J$ at step $W$ has exact length $|J| = \frac{1}{2}(2/3)^W$ (since $f$ has slope $3/2$ on every piece). Because full intervals are pairwise disjoint subsets of $[0, 1/2)$:
   $$F_W \cdot \frac{1}{2}\left(\frac{2}{3}\right)^W \le \frac{1}{2} \implies F_W \le \left(\frac{3}{2}\right)^W.$$
5. **Telescoping (`N_W ≤ 3 · (3/2)^W - 2`):**
   With $N_0 = 1$, summing $N_k - N_{k-1} \le (3/2)^k$ over $k = 1 \dots W$ gives:
   $$N_W \le \sum_{k=0}^W \left(\frac{3}{2}\right)^k = 3 \cdot \left(\frac{3}{2}\right)^W - 2 < 3 \cdot \left(\frac{3}{2}\right)^W \qquad (\forall W \ge 0).$$
   *(Verified numerically up to $W = 20$: $N_W = \sum_{k=0}^W F_k$ holds with **exact equality** at every $W \le 20$; e.g., $W = 20: F_{20} = 1719,\; N_{20} = 5157 \approx 1.551 \cdot (3/2)^{20} < 3 \cdot (3/2)^{20} = 9975$.)*
6. **Mahler's `X^{log₂(3/2)}` density theorem (`< 4.5 · X^{0.585}`):**
   - **Integer-part density:** For any $X \ge 1$, pick $W = \lceil \log_2 X \rceil$ (so $X \le 2^W < 2X$). Distinct integer parts $g_0 \in [0, X)$ of horizon-$(W + 1)$ survivors occupy distinct residue classes mod $2^W$, so there are at most $N_W < 3 \cdot (3/2)^W < \frac{9}{2} \cdot X^{\log_2(3/2)}$ of them.
   - **Uniqueness per integer part (real `Z`-numbers):** A real `Z`-number $\xi$ has its entire infinite parity itinerary determined by $g_0 = \lfloor \xi \rfloor$ (`mahlerIter`); since each step shrinks the valid $\theta_0$-interval to length $\le \frac{1}{2}(2/3)^W \to 0$, **at most one** real `Z`-number can share any integer part $g_0 \in \mathbb{N}$. Hence `Set.ncard {ξ : ℝ | 0 ≤ ξ ∧ ξ < X ∧ IsZNumber ξ} ≤ 3 * (3/2)^W < (9/2) * X^(log 3 / log 2 - 1)`.

### Step-by-Step Tasks (Track 1)
1. **Lab (`simulations/discovery/mahler_32_count_lab.py`, loop-free):**
   - Verify $N_W = \sum_{k=0}^W F_k$ and $F_W \le (3/2)^W$ in exact `Fraction` arithmetic up to $W = 22$, confirm the exact bijection between interval partition pieces and surviving residues mod $2^W$, and check the `5/2` foil (where `N_W = 2^W` violates $3 \cdot (3/2)^W$ starting at $W = 4$: $16 > 13.1875$).
   - Check whether a tighter base shift (e.g., starting the telescope from $W_0 = 4, N_4 = 8$ or using $F_W \le c \cdot (3/2)^W$) improves the leading constant cleanly without extra proof cost (keep `3 · (3/2)^W - 2` if cleanest).
2. **Lean (`CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean`):**
   - Define the exact rational interval list `mahlerIntervals (W : ℕ) : List (ℚ × ℚ × Bool)` (tracking `(a, b, isFull)`), proving:
     - `mahlerIntervals_disjoint_sub`: pairwise disjoint subsets of `[0, 1/2)`.
     - `mahlerIntervals_full_len`: every `isFull = true` interval has `b - a = (1/2) * (2/3)^W`, giving `fullCount_le_three_halves_pow`.
     - `mahlerIntervals_step_card_le`: `N (W + 1) ≤ N W + F (W + 1)` → `mahler_survivor_card_le_three_mul_pow : N W ≤ 3 * (3/2)^W - 2` (in `ℕ` form: `2^W * N W ≤ 3 * 3^W - 2 * 2^W`!).
     - Bridge from `ZHorizon (W + 1) ξ` to `mahlerIntervals W` (each surviving residue mod `2^W` maps injectively into `mahlerIntervals W`).
     - Real `Z`-number uniqueness per `⌊ξ⌋` (`zNumber_unique_of_floor_eq`) + density corollary `zNumbers_below_card_le` (`≤ 3 * (3/2)^(Nat.clog 2 X)` and real `rpow` form `< (9/2) * X^(log (3/2) / log 2)`).
     - **Foil & non-vacuity:** Explicit `5/2` break at `W = 4` (`fiveHalves_breaks_three_halves_count`, reusing `fiveHalves_classes_card`) and non-vacuity witness at `W = 28` (`2^28 > 2^27` surviving horizon `28`).
3. **Wire into `CollatzSynthesis/CollatzSynthesis.lean` (`#print axioms`) & `BiRadixCarrySystemV8.lean` (or `v8` notes).**

---

## Track 2 (Cheap & Independent, Parallel with Track 1) — The `Φ_5` Deficit

### Question
Why did the complete `S ≤ 60` search (`simulations/discovery/cyclotomic_phi5_deep_search_lab.py`) find only **2 primitive orbits** (at `S = 55`) where `C(S, A) / (S · Φ_5)` predicts `~12`?

### Step-by-Step Tasks (Track 2)
1. **Lab (`simulations/discovery/phi5_deficit_distribution_lab.py`, loop-free):**
   - Tabulate `wordC S w mod Φ_5` (and `wordC mod p` for every prime factor `p ∣ Φ_5`) across small/medium `d = 5` shapes (`S = 10, 15, 20, 25, 30, 35, 40`) comparing:
     - Residue uniformity (`χ²` / min & max bucket counts mod `p` and mod `Φ_5`).
     - Whether `0 mod p` is systematically underrepresented or overrepresented (remember `u^5` 5-fold repeats ALWAYS hit `0 mod Φ_5` — check whether the remaining primitive words are slightly repelled or just Poisson variance: $P(\mathrm{Pois}(12) \le 2) \approx 5 \times 10^{-4}$, or check if the true `S ≤ 60` expected primitive orbit count across *all* `(S, A)` shapes is actually smaller once `3^A < 2^S` and `gcd(S', A') = 1` are filtered!).
     - Specifically check `wordC` modulo small primes `p ∈ {11, 31, 41, 61, 71, 101}` that divide `Φ_5(2^{S'}, 3^{A'})`, and check `wordC` parity/mod-3/mod-5 constraints (`gcd(Φ_5, 6) = 1`, `Φ_5 ≡ 1 (mod 5)` whenever `5 ∤ X - Y`, or `5 ∣ Φ_5` when `X ≡ Y (mod 5)`!).
   - Extract the exact bitmasks of the two primitive `S = 55` orbits (verify exact `wordC % Φ_5 == 0`, `wordC % D ≠ 0`, primitivity, and `Φ_5 > 2^27`).
2. **Double-Sided Lean Closure (`CollatzAnalytic/CollatzAnalytic/CyclotomicWordCDivisibility.lean`):**
   - **Branch A (if the lab finds a real congruence/algebraic obstruction thinning `Φ_5 ∣ wordC`):** Formalize that thinning/obstruction lemma in `CyclotomicWordCDivisibility.lean` (plus a foil check showing it separates `d = 5` from `d = 2`).
   - **Branch B (if no congruence obstruction — just variance or `5 ∣ Φ_5` special case):** Formalize the two explicit `S = 55` primitive hits via pure-kernel `decide` (`phi5_primitive_witness_55_a`, `phi5_primitive_witness_55_b`: `Φ_5 ∣ wordC`, primitive, `D ∤ wordC`, `Φ_5 > 2^27`), extending **`B-36`** from `d = 2` to `d = 2, 5` (update `BARRIER_LEDGER.md`, `BarrierRegistry.lean`, and re-run `ledger_sync_check.py`).
   - *(Note: Even under Branch A, still record the two `S = 55` primitive `decide` witnesses so nobody claims `Φ_5 ∣ wordC` is empty!)*

---

## Track 3 (After or Alongside Tracks 1–2) — Audit & Propagate the Tight `15 · 10^55` Constant

### Exact Scope Already Identified by Repo Audit
The old `11801 ^ 22890` constant still lives in **5 remaining non-Pillai/non-Senge–Straus files**:

1. **`CollatzAnalytic/CollatzAnalytic/EffectiveMultiTermSUnit.lean` (lines 528, 966, 1075, 1164):**
   - Add tight companions using `scaledRhinForm23_kappa14_tight_small` (`15 * 10^55`) for:
     - Split-scale multi-cluster exclusion,
     - Perron cycle-root repulsion `3^A / (15 * 10^55 * S^15 * 2^(S-1)) < 2 - ρ`,
     - `ScalePeel` exclusion `|R| * (15 * 10^55 * S^14) < 3^A`.
   - **Real gain check:** The minimum `A` where `ScalePeel` / split-scale exclusion fires drops from `A ≈ 195,000` down to **`A ≈ 180`**. Check in a quick Python audit whether any previously open finite-`A` range (e.g., `1-swap`/`2-swap` or small-residual `ScalePeel` cases) now closes directly!
2. **`CollatzAnalytic/CollatzAnalytic/QuasiBalancedRhinGap.lean`:**
   - Audit `unconditionalKSwapCutoff` / `unconditionalKSwapCutoff20`: check whether upgrading from Phase 40's `(11801^28, κ = 85)` or `11801^22890` to `(15 * 10^55, κ = 14)` drastically shrinks the unconditional circular `k`-swap threshold (e.g., for `k = 2, 3`). If `unconditionalKSwapCutoff` drops small enough to close **circular `3`-swaps** unconditionally for all periods (or shrinks the gap dramatically), formalize that tight companion!
3. **`CollatzAnalytic/CollatzAnalytic/InhomogeneousCycleElimination.lean`:**
   - Audit whether the inhomogeneous 3-mode elimination cutoff drops into a kernel-checkable range under `15 * 10^55`.
4. **`CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean` & `CollatzSynthesis/CollatzSynthesis/CarryWangSystemV6.lean`:**
   - Confirm `m ≤ 34` is unaffected (`B-40` shows it is floor/AllPairs-bound, not `K`-bound); expose the tight `ScalePeel` / Perron bounds cleanly in `BiRadixCarrySystemV8.lean` without changing `CarryWangSystemV6.lean` statements.

### Step-by-Step Tasks (Track 3)
1. **Audit Lab (`simulations/discovery/tight_constant_audit_lab.py`, loop-free):**
   - Compute exact before/after numerical thresholds across all 5 files (`EffectiveMultiTermSUnit`, `QuasiBalancedRhinGap`, `InhomogeneousCycleElimination`, `UnconditionalCycles`, `KappaScalingMetaBarrier`) comparing `11801^22890` vs `15 * 10^55`.
   - Flag **only** the thresholds that produce a genuine qualitative gain (e.g., bringing an open small-range check into kernel-decidable range like `SengeStrausTwoTwo` did, or dramatically lowering `unconditionalKSwapCutoff`).
2. **Lean Propagation:**
   - Add tight companion theorems in `EffectiveMultiTermSUnit.lean` and `QuasiBalancedRhinGap.lean` (plus `InhomogeneousCycleElimination.lean` if the audit shows a real gain), leaving all existing signatures intact.
   - Add `#print axioms` entries in `CollatzAnalytic/CollatzAnalytic.lean`.

---

## Final Verification & Docs Gate (After Tracks 1–3)
1. Run all 3 builds (`lake build`, `CollatzAnalytic && lake build --offline`, `CollatzSynthesis && lake build --offline`) and all 3 standalone `lake env lean` axiom audits → zero `sorryAx`, zero `ofReduceBool`, zero errors.
2. Run `python3 simulations/barriers/ledger_sync_check.py` (confirm `B-01 .. B-41` or `B-42`) + loop-free AST gate on all new labs + `python3 -m compileall -q simulations`.
3. Run hygiene checks (`NO_LOCAL_PATHS`, zero home-directory tilde paths, zero raw URLs outside `references.md`/`*lake-manifest.json`/`LICENSE`/`CITATION.cff`/`NOTICE`, zero broken `.md` links).
4. Update `README.md`, `notes/WALLS_RESEARCH_GUIDE.md`, `notes/COLLATZ_PLAN.md`, `notes/Objects_List.md`, and `simulations/README.md` with exact module counts and results.
5. Commit and push to private `origin/main` (keep repo **private**, no tag/release).

---

### Recommended Order / Parallelization
- **Run Tracks 1 & 2 in parallel first** (completely independent: Track 1 in `CollatzSynthesis`, Track 2 in `CollatzAnalytic`).
- **Run Track 3's quick Python audit right alongside** so you only spend Lean time on the 1–2 files where `15 · 10^55` unlocks a genuine threshold drop (especially `EffectiveMultiTermSUnit` and `QuasiBalancedRhinGap`).

---

## Outcome (2026-11-29)

| Track | Result | Where |
|---|---|---|
| 1 Mahler count | **Done.** Classes of `⌊ξ⌋ mod 2^W` met at horizon `W + 1` number at most `3·(3/2)^W − 2` for every `W`; a real `Z`-number is determined by its integer part; fewer than `(9/2)·X^{log₂(3/2)}` `Z`-numbers lie below `X ≥ 1`. Slope `5/2` breaks the count at `W = 4` | `CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean`, `simulations/discovery/mahler_32_count_lab.py` |
| 2 `Φ_5` deficit | **Branch B, with a finding.** No congruence obstruction, so the two `S = 55` hits are kernel-checked witnesses and `B-36` now records `d = 5` (existence only). The deficit is real, not variance: 121 orbits against 448 predicted for `S = 65..90`, and `d = 2` shows a milder shortfall. The mechanism is not identified | `CyclotomicWordCDivisibility.lean` (`phi5_primitive_witness_55_a`, `_b`, `cyclotomic_phi5_wordC_barrier_witnesses`), `simulations/discovery/phi5_deficit_distribution_lab.py` |
| 3 Tight constant | **Done; no new case closed.** Floor-free `3^A ≤ (2^S − 3^A)·(15·10^55·S^14)` for all `A`; tight companions for split-scale, `ScalePeel`, bi-radix peel, Perron repulsion, Mode C and the `k`-swap cutoff (`20k(k + D₀ + 31)`). `m ≤ 34` does not depend on the constant | `CollatzAnalytic/CollatzAnalytic/TightConstantCompanions.lean`, `simulations/discovery/tight_constant_audit_lab.py` |

Differences from the plan above:

- **Track 1** was proved without interval lists. The proof tracks one number per parity word (the cap `c` of the reachable fractional parts) and uses the linear potential `1 + 6c((3/2)^W − 1)`; it is written once over any ordered field with a floor and instantiated at `ℚ` and `ℝ`. The exact identity `N_W = F_0 + … + F_W` and the true constant (about `1.55`) are lab-only. The count was not added as a field of the v8 system, to keep that structure's statement unchanged.
- **Track 3** claims that did not hold: circular 3-swaps do not close for all periods (the binding term is `3^(2D₀+2)`, not the constant); `InhomogeneousCycleElimination` has no cutoff to shrink; `KappaScalingMetaBarrier` and the `m ≤ 34` record do not use the constant. The non-vacuity onset of the residual-scale statements falls from `A = 195513` to `A = 191`.
- **Rename (owner request, same session):** `CarryWangCone` → `BiRadixCarrySystem` (V7 and V8 files, structures and theorems). `CarryWangSystem` (V3–V6) and `CarryWangState` keep their names.
- **Open after this phase:** the mechanism behind the thinning of `Φ_d ∣ wordC` for primitive words.

<!-- APAF Bioinformatics | phase71_to_72_plan.md | Approved | 2026-11-29 -->
