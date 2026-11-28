# Step 4 Circuit-Threshold Audit Report (`2κ + j = 198` & `2^27` Sieve Floor)

> **Script:** `simulations/certificates/step4_circuit_threshold_check.py`  
> **Verdict:** **Stop Condition Triggered (`0` extra circuits gained; `< 4` circuit minimum)** — no new Lean threshold module is warranted.

---

## 1. Question Audited

In `CollatzLean/EffectiveMeasureHierarchy.lean`, `scaledRhinForm_implies_laurent` was parameterized to accept any exponent loss `2κ + j ≤ 420` (yielding `m ≤ 18` via the `2^23` sieve bootstrap in `SuperConvergentOctillion.lean`), whereas Phase 40 (`CollatzAnalytic/UnconditionalCycles.lean`) proved `ScaledRhinForm23 (11801^28) 85`, which has `2κ + j = 198`. Combining both the unused exponent margin (`420 → 198`) and the upgraded Phase 33B sieve floor (`2^27 = 134,217,728` in `StreamSieve134MB.lean`, `m ≤ 491 ⇒ A ≥ 190,537` in `Convergent134M2442.lean`), how many additional circuit counts beyond `m = 18` are closed?

---

## 2. Exact Bottleneck Analysis

1. **Where the `m ≤ 18` threshold comes from (continued-fraction ignition, not the `2κ + j` exponent):**
   - Starting from `x_min + 1 ≥ 134,217,730` (`2^27`), the Simons–de Weger squeeze on an `m`-circuit cycle satisfies `0 < S log 2 - A log 3 < m / (x_min + 1 - m)`.
   - By `Convergent134M2442.lean`, convergent `c[11] = (79,335, 125,743)` rules out `A < 190,537` for every `m ≤ 491` (`max m ≈ 134,217,730 · 3.665 × 10⁻⁶ ≈ 491`).
   - To cross the next odd convergent `c[13] = (190,537, 301,994)` (partial quotient `a₁₄ = 55`, gap `301,994 log 2 - 190,537 log 3 ≈ 6.4494 × 10⁻⁸`) up to `A ≥ 10,781,274`, a proof must certify `x_min + 1 > m / (6.4494 × 10⁻⁸)` (`279.1M` at `m = 18`, `294.6M` at `m = 19`).
2. **Comparison at `m = 18` vs. `m = 19` (`Telescoping24727.lean`):**
   - At `m = 18`: `E_24727(18) = 6,810`, so `190,537 / 6,810 = 27.98` bits — and `nontrivial_18_circuit_min_vertex_ge_864m` pushes `x_min + 1 ≥ 864,000,000 > 279.1M`, igniting the `c[14]..c[581]` Centillion CF cascade (`A ≥ 1.91 × 10^303`).
   - At `m = 19`: `E_24727(19) = 10,794`, dropping `A₀ / E_24727(19)` from `27.98` to **`17.65 < 27`**. Vertex telescoping is strictly weaker than the `2^27` sieve floor (`27` bits < required `28.134` bits for `294.6M`), so ignition stalls at `A = 190,537`.
3. **Why `2κ + j = 198` (vs. `420`) buys `0` circuits at `A = 190,537`:**
   - Directly plugging `ScaledRhinForm23 (11801^28) 85` into `x_min + 1 - m ≤ m · 11801^28 · S^85` at `(A, S) = (190,537, 301,994)` gives an RHS requirement of **`1,929` bits** (`> 10^580`), compared with the `2^27` sieve lower bound (`27` bits) and `A₀ / E_24727(19) = 17.65` bits. Even `RhinStatement` (`S^14`, `260` bits) or an idealized `420`-exponent bound requires `> 7,600` bits of `x_min`, and cannot close `m = 19` from `(A, S) = (190,537, 301,994)` without first verifying the Collatz conjecture numerically past `294,600,000` (`> 2^28.134`).

---

## 3. Conclusion

- Under the proved `2^27 = 134,217,728` verified range and `ScaledRhinForm23 (11801^28) 85` (`2κ + j = 198`), the provable circuit threshold remains **`m ≤ 18`** (`0` extra circuits gained, below Step 4's `≥ 4` cutoff). No new Lean threshold module is added.

<!-- APAF Bioinformatics | R_is_for_Robot | Approved -->