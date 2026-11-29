# Phase 67 — four-track probe of the `m = ∞` cycle gap

## Context

Phase 66 (committed, `c42c195`) reached unconditional `m ≤ 34`. Floor + Rhin + envelope cascades give only `m = O(log X₀)`, and every word with `3^A < 2^S` has a positive rational ghost passing all size laws, so pushing `m` further with larger `AllPairs` certificates is off the table. The brief in `notes/phase67_m_infinity_probe_plan.md` asks for four double-sided probes of the gap between finite `m` and all `m`. This plan executes that brief, with three amendments found while checking it against the library:

1. **Track 1's target is not provable as written.** "No cycle with `x_max / x_min ≤ R`" for arbitrary `R` is equivalent to excluding every bounded-discrepancy parity word, which is open; the `κ = 14` measure bounds `x_min` from above but gives no lower bound on the ratio. What is provable, uniformly in `m`, is the threshold case `R < 3` and a bridge from spread to the existing discrepancy hypothesis. Track 1 is re-scoped to those.
2. **Wall 4's `c = 1` classification already exists** (`two_pow_sub_three_pow_eq_one`, `three_pow_sub_two_pow_eq_one` in `CollatzLean/ChristoffelCycles.lean`). It is re-exported, not re-proved.
3. **Tracks 2 and 3 barriers need a uniform construction** to be `∀`-quantified ledger rows. If the labs find only isolated witnesses, the row is stated over an explicit infinite family, or not added.

## Step 0 — gates

`git status`; build the three packages (`lake build`; `--offline` for Analytic and Synthesis; no `lake clean`, no `-j`); three axiom audits. Re-read the four skills and `BARRIER_LEDGER.md`. Do not touch `CollatzLean/WideTightGapPartition.lean`. Do not change repo visibility. No commit unless asked.

## Step 1 — four labs first (`simulations/discovery/`, loop-free, exact, self-AST-gated)

Each lab prints prediction, outcome, and the four-foil table (`3n − 1` at 5 and 17, `5n + 1` at 13, ghosts `5/7` and `c[19]`, density-1 blindness).

| Lab | Question | My prediction |
|---|---|---|
| `pillai_stewart_kappa14_lab.py` | Closed form `B(c)` from the `κ = 14` constant; gap bound for `2^a + 2^b = 3^c + d`; `(2, 4)` foil | Both bounds hold; `B(c) ≈ log₂ c + 3.1·10^5`; the `(2, 4)` family has unbounded gap at fixed `d` |
| `uniform_m_spread_lab.py` | Exact integer threshold below which spread forces a mechanical word; does any `R(S) → ∞` follow from `κ = 14` | Threshold is `x_max < 3·x_min` up to an additive constant; no growing `R(S)`; `3n − 1` cycle `{5, 7, 10}` has ratio 2, so the theorem must use `+1` |
| `poly_cone_ghost_pole_lab.py` | Is the `[0, 1]^L` relaxation with `C_w ≥ 0` feasible on ghost words and foils; does any multi-point inequality (`X = ρ`, `X = −1`) reject `5/7` | Relaxation feasible on every ghost word; no multi-point inequality separates → barrier `B-35` |
| `cyclotomic_wordC_divisibility_lab.py` | For `d ∈ {2, 3, 4, 5}`: primitive words with `Φ_d ∣ wordC` and `2^{S'} > 3^{A'}`; full `D ∣ wordC` | `Φ_d ∣ wordC` has primitive solutions (count ≈ `C(S', A')² / 2^{S'}` for `d = 2`); full `D` never → barrier `B-36` plus an exact block-twist reduction |

A favourable surprise in the Track 2 or Track 3 lab (a cone inequality or a cyclotomic factor that excludes ghosts) pauses the phase for your decision.

## Step 2 — Track 4 (`CollatzAnalytic`)

- **`EffectivePillai23.lean`:** `pillai_effective_bound (c) (hc : 1 ≤ c) : ∀ x y, |(2:ℤ)^x − 3^y| = c → max x y ≤ B c` with explicit `B`, from `linear_form_kappa14_unconditional` (`TwoLogMeasureSharp.lean:391`; needs `A ≤ S`, so the side case `y > x` is closed directly by `3^y − 2^x ≥ 3^x − 2^x`). `c = 1` classification re-exported from `ChristoffelCycles.lean:1268, 1301`.
- **`SparseBase23DigitGap.lean`:** for `2^a + 2^b = 3^c + d`, `b ≤ a`: `2^(a − b) ≤ K · a^14 · (d + 1)`-type bound via `|2^a − 3^c| ≤ 2^b + d`. Variant with `3^c + 3^e`. `(2, 4)` foil theorem: `∀ n, 2^(2n) + 2^b = 4^n + 2^b` gives unbounded gap at fixed `d`. Vanishing-subsum guard stated against `HasVanishingSubsum` (`EffectiveMultiTermSUnit.lean:635`).
- Witnesses above `2^27` in each file.

## Step 3 — Track 1, re-scoped (`CollatzAnalytic/UniformSpreadCycleExclusion.lean`)

- **Threshold lemma:** if every element of a shortcut cycle lies in `[x_min, x_max]` with `x_max < 3·x_min` (exact constant from the lab), then parity is decided by a threshold (odd below `2·x_min`, even above).
- **Rank-rotation lemma:** a threshold-parity cycle is order-preserving on both branches, so rank advances by a fixed offset mod `S` and the parity word is mechanical. Bridge to `isMechOne` via `isMechOne_iff_mod` (`NoChristoffelCycles.lean:201`).
- **Main theorem, all `m`:** every nontrivial cycle has `x_max ≥ 3·x_min` (lab constant), by `no_nontrivial_balanced_cycle` (`NoChristoffelCycles.lean:438`).
- **Spread-to-discrepancy bridge:** spread `≤ 3^D₀` implies `HasWordDiscrepancy D₀` / `HasUpperDiscrepancy`, so the existing `k`-swap exclusions (`UnconditionalCycles.lean:93`, `QuasiBalancedKSwap.lean:428`) become spread-conditional corollaries.
- Foil record: false on `3n − 1` (`{5, 7, 10}`), so `+1` is used; ghosts with mechanical words exist, so integrality is used.
- Risk: the rank-rotation lemma is the heavy part. If it does not close, deliver the threshold lemma and the bridge and report the gap.
- Optional: export the main theorem as a field of a `BiRadixCarrySystem` v8 wrapper; v7 file untouched.

## Step 4 — Track 2 (`CollatzSynthesis/PolyConePositivityBarrier.lean`)

Formalise the lab outcome. Expected: `B-35`, "for every word with `3^A < 2^S` (or an explicit infinite family) there is `B₀` with rational coefficients in `[0, 1]` and `C_w ≥ 0` solving the cone equation", reusing `mixedBkCarryPoly` (`MixedWordRenormalization.lean:45`) and `wordCPolyX1` (`EffectiveMultiTermSUnit.lean:47`). Barrier-clearance check against `B-30` so the row is not a restatement.

## Step 5 — Track 3 (`CollatzAnalytic/CyclotomicWordCDivisibility.lean`)

- **Positive, exact:** for `w = u₁ … u_d`, `wordC(w) = Σ 3^{A'(d−1−i)} 2^{S' i} wordC(u_i)`; hence `(2^{S'} + 3^{A'}) ∣ wordC(uv) ↔ (2^{S'} + 3^{A'}) ∣ wordC(u) − wordC(v)`, and the `Φ₁` part is `(2^{S'} − 3^{A'}) ∣ Σ wordC(u_i)`.
- **Barrier `B-36`** if the lab confirms primitive solutions of `Φ_d ∣ wordC` with `2^{S'} > 3^{A'}`: `decide`-checked witnesses plus the widest uniform family the lab supports. Foil 1 guard: every statement carries the sign hypothesis; `(2, 5)` checked.
- Reuse `cycle_repeatWord_collapse` (`ChristoffelCycles.lean:312`) for the non-primitive case.

## Step 6 — wire and verify

- Imports and `#print axioms` lines in the three root files; one `BarrierRegistry.lean` line and one `BARRIER_LEDGER.md` row (plus folklore table row) per new barrier, same turn.
- `simulations/barriers/ledger_sync_check.py` passes.
- Three builds; audits show zero `sorryAx`, zero `ofReduceBool`; finite checks by `rfl` / `decide`.
- Hygiene: no home-directory paths, no raw URLs outside `references.md`, no broken relative links in files touched.
- Docs: `notes/WALLS_RESEARCH_GUIDE.md`, `notes/COLLATZ_PLAN.md`, `README.md`, `simulations/README.md`; amendments 1–3 appended to `notes/phase67_m_infinity_probe_plan.md`.
- Final report: result against prediction per track.

## Outcome (2026-11-29)

Executed and extended to eight tracks plus walls research; per-track results are in [`phase67_m_infinity_probe_plan.md`](phase67_m_infinity_probe_plan.md) (Results) and [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) §2a. Differences from this plan:

- **Track 1** used a lighter proof than the rank-rotation lemma (adjacent-pair argument ending in `D ∣ 2^t`), with threshold `x_max ≤ 3·x_min`. The linear discrepancy bridge was not reached, so no `k`-swap corollary; no `BiRadixCarrySystem` v8 wrapper was made.
- **Track 2** witness for "every word is admitted" is `B = wordC·X^wordC`, `M = D·2^wordC`, and the main statement holds for every solving `C`.
- **Track 3** `B-36` is scoped to `d = 2`. `d = 5` was later settled by a complete search to `S ≤ 60`: two primitive rotation orbits with `Φ_5 ∣ wordC` at `S = 55` (lab only; see the Results table in the probe plan).
- Ledger now runs `B-01`–`B-40`.

<!-- APAF Bioinformatics | phase67_execution_plan_20261129_144358.md | Approved | 2026-11-29 -->
