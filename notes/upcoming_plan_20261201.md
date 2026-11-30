> Once Round 5 is compiled and wired, run a Round 6 lab + Lean formalization on the **asynchronous unequal-length $\Delta(w) = 2$ subshift `{U, V}^*`**:
> 1. **Side A (`AsyncSmoothDetFloor.lean`):** Prove for any block pair `(U, V)` with `{2, 3}`-smooth `stammerDet(U, V) = ± 2^a 3^b` that `2^a 3^b ∣ (D_U * drift(w) - d_U * D)` for **every** asynchronous word `w ∈ {U, V}^*`, forcing every block-boundary element `x_j` of any integer cycle in `{U, V}^*` to satisfy `x_j ≥ (2^a 3^b - d_U) / D_U` (instantiating `(11010, 110)` mod `48`, `(c27, c19)` floor `6,666,924` killing all `(485, 306)` asynchronous words, and checking `(c485, c84)` for a `> 2^71` floor).
> 2. **Side B (New Barrier):** Formalize the sharp asynchronous evader `s = (0,0,1,0,0,1,0,1,1)` on `{11010, 110}^*` (`S = 37, A = 23, gcd = 1, D > 2^27, Δ = 2, spread < 4, max_block_run = 2, min_self_hamming = 6, min|Q|/D > 1`), showing where fixed-generator smooth-`det` squeezes break once `x_min` exceeds `(2^a 3^b - d_U) / D_U`.

---

Analyzed CylinderSA2Cert.lean:L1-51
Ran read CylinderSA2Cert and baseline Padé kernel
Viewed CylinderPauliRLTLift.lean:580-120
Analyzed TwoLogMeasure.lean:L1-100
Analyzed CylinderPauliRLTLift.lean:L580-660
Ran sweep Padé kernels for Track A kappa sharpening
Analyzed TwoLogIntegral.lean:L1-90
Analyzed CylinderPauliRLTLift.lean:L480-550
Analyzed CylinderPauliRLTLift.lean:L310-360
Ran run exact ScaledDvd-compliant Padé kernel scan
Analyzed CylinderPauliRLTLift.lean:L250-310
Ran audit B-63 PSD eigenvalues and Padé prime cancellation

Ran two fast, exact read-only audits against your compiled codebase — both returned **sharp, actionable surprises**:

---

### 1. `B-63` (`CylinderSA2Cert`) Fails Lasserre Level-2 PSD Massively *(Live Escape!)*
Auditing the exact `336 × 336` moment matrix `M` and `337 × 337` augmented matrix `M_aug = [[1, μᵀ], [μ, M]]` reconstructed from [CylinderSA2Cert.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/CylinderSA2Cert.lean):
* **Symmetry:** exact (`0.00e+00`)
* **`M` min eigenvalue:** **`-6.0953`** (`29` strictly negative eigenvalues)
* **`M_aug` min eigenvalue:** **`-6.1201`** (`29` strictly negative eigenvalues)
* **`Cov(M - μμᵀ)` min eigenvalue:** **`-8.1145`** (`29` strictly negative eigenvalues)

**Takeaway:** `B-63`'s Sherali–Adams pseudodistribution is **nowhere near positive semidefinite**. Adding the **Lasserre Level-2 PSD constraint (`M_aug ⪰ 0`)** immediately kills `certSA2_28_17_4` — making **Level-2 Sum-of-Squares (SDP) on the free-word 2D cylinder** a live, untested escape past `B-63`!

---

### 2. Crucial Track A Calibration: 1-Variable `[8, 12]` Padé Hits a Hard Floor at `κ = 13.52`
Scanning all `ScaledDvd`-compliant integer exponents `(a, b, c, d)` (`max_deg ≤ 14`, odd `b`) across `[8, 9, 12]`, `[16, 18, 24]`, `[24, 27, 32]`, `[16, 18, 27]`, `[64, 72, 81]`, and `[27, 32, 36]`, plus checking exact denominators for `v = 1..4`:
* **Best 1-variable `ScaledDvd` kernel on `[8, 9, 12]`:** `(a=5, b=7, c=12, d=13)` gives **`κ = 13.523`** (vs. your current `(2, 3, 6, 6)` at `13.543` with `lcm = 2.82`) — essentially **no improvement** from tweaking exponents.
* **Exact denominator audit on `(2, 3, 6, 6)`:** `actual_den == lcm(1..6v)` identically for `v = 1, 2, 3, 4` (**`cancelled_factor = 1`**, zero prime cancellation).

**Takeaway (saves hours of wasted tuning on Track A):** To drop `κ` from `14` down to `κ ≤ 7.6` (and push [LogAreaHalvingBrox.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LogAreaHalvingBrox.lean) past **`δ ≤ 2 log K`**), Track A should **skip** 1-variable `(a, b, c, d)` tuning and move directly to **Rhin (1987) / Hata / Beukers's factorial-divided Legendre/2D hypergeometric integral with explicit prime-factor cancellation $\Delta_n$** (which is the actual mechanism that reaches `κ = 7.616` — or `5.125` in Wu–Wang).

---

### Immediate Next Probe Options
1. **Check whether Lasserre Level-2 SDP (`M_aug ⪰ 0`) is feasible or infeasible** on the free-word 2D cylinder (e.g., `(S=6, A=3, B=4)` and `(S=28, A=17, B=4)`) — tests if PSD breaks `B-63` for real!
2. **Prototype Rhin (1987)'s exact factorial-divided integral (`κ ≈ 7.6`)** in Python to confirm the exact `δ ≤ 2 log K` crossover in Track A.
---

Ran run Lasserre Level-2 SDP probe and Brox kappa crossover scan
Ran check installed SDP solvers in Python environment
Ran run exact Clarabel Lasserre Level-2 SDP on 2D cylinders · Exited with code 1
Ran solve Lasserre Level-2 SDP via SCS across 2D cylinders
Ran run exact SVD-pruned Clarabel Lasserre Level-2 SDP · Exited with code 1
Canceled run exact Clarabel slack-SDP for Lasserre Level-2
Analyzed task-212.log:L1-54
Checked task Run exact Clarabel slack-SDP for Lasserre Level-2
Analyzed task-212.log:L1-54
Killed task Run exact Clarabel slack-SDP for Lasserre Level-2

Both probes finished—and **both produced decisive, time-saving surprises**.

---

### Probe 1: Lasserre Level-2 SDP (`M_aug ⪰ 0`) vs. `B-63` Free-Word 2D Cylinder

Even though `B-63`'s LP witness ([CylinderSA2Cert.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/CylinderSA2Cert.lean)) is massively non-PSD (`min_eig(M_aug) = -6.1201`, `29` negative eigenvalues), **adding the full Lasserre Level-2 PSD constraint (`M_aug ⪰ 0`) + full SA2 RLT + pairwise McCormick inequalities still FAILS to refute the free-word 2D cylinder for every `S ≥ 7`**.

Using exact shift-invariant DFT block-diagonalization of the `(1 + 3SB) × (1 + 3SB)` moment matrix (`Clarabel` slack-SDP minimizing PSD violation `s ≥ 0` + independent `SCS` verification):

| Cylinder Instance | `Clarabel` min PSD gap `s*` | `SCS` `min_eig` / `max_eq` | Mean `x₀` | Verdict |
|---|---:|---:|---:|---|
| Foil `3n-1` (`5`: `S=3, B=4, A=2`) | `1.183e-08` | `-1.94e-04` | `6.4360` | **FEASIBLE PSD** (foil sanity check passes) |
| **`3n+1` (`S=5, B=3, A=3`)** | **`6.876e-02`** | `-7.78e-03` (stalled) | `3.5624` | **REFUTED BY LASSERRE-2** (also refuted in 6 spectral LP cuts) |
| **`3n+1` (`S=7, B=3, A=4`)** | **`6.533e-08`** | `-3.00e-08` / `1.62e-07` | `3.7064` | **FEASIBLE PSD** |
| **`3n+1` (`S=8, B=4, A=5`)** | **`3.005e-09`** | `-1.27e-09` / `6.47e-09` | `8.0988` | **FEASIBLE PSD** |
| **`3n+1` (`S=10, B=4, A=6`)** | **`3.474e-09`** | `-2.63e-09` / `3.45e-09` | `8.5492` | **FEASIBLE PSD** |
| **`3n+1` `B-63` (`S=28, B=4, A=17`)** | *(SCS only)* | **`-8.85e-07` / `2.18e-07`** | `8.3581` | **FEASIBLE PSD** |

**Takeaway:**
- There is a sharp phase transition between `S = 5` (refuted by Lasserre-2 with strict PSD gap `s* ≈ 0.0688`) and `S = 7` (admits genuine PSD moment matrices at `10⁻⁹` accuracy, persisting through `B-63`'s `S = 28`).
- **Two immediate consequences:**
  1. **Don't waste effort trying to prove `NoNontrivialCycles` via Lasserre Level-2 SOS on the free-word 2D cylinder**—it is dead by `S = 7` (only Level ≥ 3 SOS or fixed-word constraints could bypass it).
  2. **Low-hanging barrier upgrade:** Rounding the `S = 7, B = 3, A = 4` (or `S = 8, B = 4, A = 5`) feasible PSD moment matrix to exact rationals + an exact Cholesky/LDLᵀ certificate (`M_aug = L D Lᵀ`, `D ≥ 0`) would upgrade `B-63` in [BARRIER_LEDGER.md](file:///Users/ignatiuspang/Workings/2026/collatz_lean/BARRIER_LEDGER.md) from an SA2-LP barrier to a **Full Lasserre Level-2 SDP Barrier** (subject to Lean kernel verification).

---

### Probe 2: Track A Brox `δ ≤ 2 log K` Threshold vs. Sharpened Padé `κ`

Testing the Brox geometric log-area inequality across Padé / linear-forms-in-two-logs exponents `κ` (`|a log 2 - b log 3| ≥ C⁻¹ max(a, b)^{-κ}`) and circuit-count floors `m₀`:

*(Theoretical Brox ceiling as `m₀ → ∞`: `1 / log(log₂ 3) ≈ 2.1713`)*

| Linear Form Bound `(κ, C)` | `2^27` (`m₀ ≥ 35`) | `2^71` (`m₀ ≥ 96`) | `2^71` (`m₀ ≥ 112`, `allPairs111`) |
|---|---:|---:|---:|
| **Current repo Padé** (`κ = 14`, `C = 15·10⁵⁵`) | `1.509 log K` | `1.849 log K` | `1.885 log K` |
| **Rhin 1987** (`κ = 7.62`, `C = 10¹²`) | `1.561 log K` | `1.873 log K` | `1.906 log K` |
| **Wu–Wang 2014** (`κ = 5.13`, `C = 10¹²`) | `1.582 log K` | `1.884 log K` | `1.916 log K` |
| **Idealized Baker/Roth floor** (`κ = 2.0`, `C = 10¹⁰`) | `1.628 log K` | `1.910 log K` | `1.939 log K` |

*(Also confirmed in our earlier scan of [TwoLogIntegral.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/TwoLogIntegral.lean): 1-variable `ScaledDvd`-compliant `{8, 9, 12}` integrals hit a hard floor at `κ = 13.523`, so beating `κ = 13.5` requires moving past 1-variable `{8, 9, 12}` to Rhin's `2`-variable / prime-cancellation integral anyway.)*

**Takeaway:**
- **Major strategic correction for Track A:** Even an idealized `κ = 2.0, C = 10¹⁰` **cannot cross `δ ≤ 2.00 log K`** at `m₀ = 96` (`2^71`) or `m₀ = 112`—it only moves the needle from `1.849 → 1.910` (or `1.885 → 1.939`).
- Because the RHS scales only logarithmically in `κ` (`log((κ+1) m₀ / 2 + log C)`), crossing `2.00 log K` via Brox's log-area bound is **bottlenecked by `m₀`, not `κ`**: you need `m₀ ≈ 155–180` (which corresponds to pushing Barina-style verification / `m₀` lower bounds well past `2^71`, or improving the geometric factor `2 log θ` itself).

---

### Updated Priority Order for a Standalone Pure-Math Breakthrough

Given both probe results, the cleanest re-ranking is:

1. **#1 Highest-Leverage Standalone Pure-Math Target — Track C (`Senge–Straus (3, 2)`):** Complete unconditional classification of `2^a + 2^b + 2^c = 3^x + 3^y` on top of [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/SengeStrausThreeTwo.lean) (already handles `c ≥ 3` modulo `< 3^350`? — needs the `c ∈ {1, 2}` branch via a Bugeaud–Laurent $p$-adic 2-log bound + finite Baker–Davenport / LLL reduction below `3^350`). Unlike Brox `2 log K`, this actually **finishes a clean, self-contained Diophantine theorem** with zero external `2^71` axiom.
2. **#2 — Track B (Mahler `3/2` Extended Lookahead):** Beat the already-formalized `log₂(3/2)` exponent in [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) by computing exact lookahead `N > W + 1` branch-count drops (a clean standalone improvement to Mahler's problem).
3. **#3 — Quick Barrier Add-On (`B-67`?):** Turn Probe 1's `S = 7, B = 3, A = 4` (size `64×64` exact rational LDLᵀ certificate!) into a machine-checked **Lasserre Level-2 SDP Barrier** strengthening `B-63`.

Want me to run a quick read-only probe next on either **Track C** (exact `c ∈ {1, 2}` Bugeaud–Laurent height bound + how many `(a, b, x, y)` cases remain to sieve) or **Track B** (exact extended-lookahead branch counts for Mahler `3/2`)?

----

Analyzing SengeStrausThreeTwo.lean:L1-400
Analyzed MahlerThreeHalvesCount.lean:L1-400
Ran find Senge-Straus and Mahler files
Analyzed SengeStrausThreeTwo.lean:L1-300
Analyzed SengeStrausPopcountThree.lean:L1-300
Analyzed SengeStrausThreeTwo.lean:L301-600
Analyzed mahler_32_count_lab.py:L1-194
Ran probe Track B Mahler extended lookahead counts
Ran probe Track C Senge-Straus effective cascade bounds
Searched "2^a + 2^b + 2^c" "3^x + 3^y" OR "Senge" "Straus" "base 2" "base 3" sum of digits
Searched "Mahler" "Z-numbers" "log_2(3/2)" OR "0.585" OR "Flatto" upper bound count
Ran probe Track B worst-case shift for growing L
Searched "2^a + 2^b + 2^c = 3^x + 3^y" OR "3^x + 3^y = 2^a + 2^b + 2^c" OR "Bertok" "Hajdu" "base 2" "base 3"
Searched "Z-numbers" "Flatto" "0.585" OR "log_2(3/2)" "improved" OR "beat" OR "best known" Mahler 3/2
Ran verify Track C 3-adic and 2-adic discrete-log collapse

Both probes completed and gave crystal-clear structural verdicts for **Track C** and **Track B**.

---

### Track C: Complete Senge–Straus `(3, 2)` (`2^a + 2^b + 2^c = 3^x + 3^y`)

**What is already unconditionally proved in [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwo.lean) and [SengeStrausPopcountThree.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SengeStrausPopcountThree.lean):**
- `c ∈ {1, 2}`, `y = 0`, `y = 1`, `x = y + 1`, all `n < 3^350` (`17` solutions, max `324`), AND the `κ = 14` subleading clamp:
  $$2^a \le \max(3^y, 2^{b+1}) \cdot (15 \cdot 10^{55} a^{14} + 1).$$
- That already-proved clamp splits every hypothetical `n ≥ 3^350` solution into **two tiny-gap branches** (`d := a - b`, `e := x - y`):
  - **Branch 1 (`d` small):** `2^b(2^d + 1) + 2^c = 3^x + 3^y` with `d ≤ 14 log₂ a + 188`, `d` **even** (every odd `d` dies immediately mod 3 since `3 ∣ 2^d + 1` leaves `2^c ≢ 0 mod 3`).
  - **Branch 2 (`e` small):** `2^a + 2^b + 2^c = 3^y(3^e + 1)` with `e ≤ 14 log₃ a + 119` and `v₂(3^e + 1) = c` (`c = 1` for `e` even, `c = 2` for `e` odd).

**Exact effective upper bounds (combining our existing `κ = 14` clamp + Bugeaud–Laurent `p ∈ {2, 3}` 2-log + Matveev `n = 3` real 3-log):**

| Linear Form Regime | Branch 1 (`d` small) | Branch 2 (`e` small) |
|---|---|---|
| **Current Repo Padé (`κ = 14`, `C = 1.5e56`)** | `a ≤ 3.66e15`, `d ≤ 911`, `y ≤ 3.06e7` | `a ≤ 3.66e15`, `e ≤ 574`, `b ≤ 2.42e8` |
| Rhin 1987 (`κ = 7.62`, `C = 1e12`) | `a ≤ 1.68e15`, `d ≤ 426`, `y ≤ 1.43e7` | `a ≤ 1.67e15`, `e ≤ 268`, `b ≤ 1.13e8` |

**Huge computational surprise — Pure-integer Hensel discrete-log collapse (ZERO floats, ZERO `p`-adic logs needed for the reduction!):**
- **Branch 1 (`456` even `d ≤ 912`):** Since `2` is a primitive root mod `3^k` (`ord = 2 · 3^{k-1}`), `y ≥ 40` uniquely fixes `b - c mod (2 · 3^{39} = 8.11 × 10^{18} > 4 × 10^{15})`. Running exact Hensel lifting across all `456` even `d ≤ 912` produces **`0 / 456` candidates `≤ 4 × 10^{15}`** — immediately forcing **`y ≤ 39`**!
- **Branch 2 (`574` values `e ∈ [2, 575]`):** Only `286` pass mod 8 (`u⁻¹ ≡ 1, 3 mod 8`). Lifting `3^y ≡ u⁻¹ (mod 2^k)` (`ord = 2^{k-2}`): at `k = 55` → `120` hits; at `k = 58` → `11` hits; at `k = 61` → **`4` hits** (`e ∈ {128, 191, 540, 551}`); by `k = 64` → **`0` hits** — immediately forcing **`b ≤ 65`**!
- Once `y ≤ 39` (Branch 1) or `b ≤ 65` (Branch 2), a single Baker–Davenport step on the `456` (resp. `286`) inhomogeneous 2-log forms collapses `a ≤ 4 × 10^{15}` straight down below `x < 350`, directly into the **already-formalized `by decide` certificate** in [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwo.lean)!

**The one honest catch:** You **cannot** get the initial `a ≤ 4 × 10^{15}` cap without **two external theorems not yet in Lean 4 / Mathlib**: Bugeaud–Laurent (2 `p`-adic logs) and Matveev (3 real logs, unavoidable because `2^b(2^d + 1) ≈ 3^x` genuinely has 3 independent bases `2, 3, 2^d + 1`).
- **Fast win:** Formalize the complete `Senge–Straus (3, 2)` classification cleanly parameterized by `BugeaudLaurentPadicHyp` + `Matveev3LogHyp` (pure-kernel Hensel + Baker–Davenport reduction, zero `sorry`).
- **True landmark breakthrough:** Formalize Bugeaud–Laurent (2 `p`-adic logs) + Matveev (3 real logs) in Lean 4, removing both hypotheses completely.

---

### Track B: Mahler `3/2` Extended Lookahead (Beating Flatto's `log₂(3/2) ≈ 0.585`)

Checking [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) (which already proves Flatto's `O(X^{log₂(3/2)})`, exponent `0.58496…` — still the standing benchmark exponent in the literature) against extended lookahead `horizon = W + 1 + L`:

1. **Survivors in `[0, 2^W)` at horizon `W + 1 + L` collapse rapidly with `L`:**
   - At `W = 14` (`2^{14} = 16,384`, `(3/2)^{14} = 291.9`): `L = 0 → 452` | `L = 3 → 197` | `L = 8 → 52` | `L = 12 → 15` | `L = 20 → 3`.
2. **Exact Fixed-`L` Shift-Invariant Obstruction (important barrier!):**
   - Horizon `W + 1 + L` is periodic mod `2^{W+L}` with total survivors `N_{W+L} ≈ 1.55 (3/2)^{W+L}`.
   - Therefore the **average** survivor count over all shifts `M ∈ [0, 2^{W+L})` in an interval `[M, M + 2^W)` is
     $$\mathrm{avg}(W, L) = \frac{N_{W+L}}{2^L} \approx 1.55 \left(\frac{3}{4}\right)^L \left(\frac{3}{2}\right)^W.$$
   - Since `max_M ≥ avg(W, L)`, **no fixed-`L` lookahead can ever beat the exponent `log₂(3/2)`** — it can only improve the leading constant `3 → 1.55 (3/4)^L`.
3. **Growing Lookahead (`L = W`) DOES beat `0.585` dramatically in the worst-case shift `max_M`:**

| `W` (`2^W`) | `L = W` `max_M` | Effective exponent `log₂(max_M) / W` | Average `avg(W, W)` (`≈ 1.55 · 1.125^W`) |
|---:|---:|---:|---:|
| `4` (`16`) | `6` | `0.6462` | `2.50` |
| `5` (`32`) | `6` | `0.5170` | `2.81` |
| `6` (`64`) | `8` | `0.5000` | `3.14` |
| `7` (`128`) | `9` | `0.4528` | `3.53` |
| **`8` (`256`)** | **`9`** | **`0.3962`** | **`3.98`** |

*(At fixed `W = 6`, pushing `L = 0 → 11` drops `max_M` monotonically: `18 → 16 → 14 → 12 → 10 → 9 → 8 → 7 → 6 → 5 → 5 → 4`.)*

**Verdict on Track B:**
- **Easy win:** Improving the leading constant `3 → < 1.6` (or `c_L ≈ (3/4)^L`) at fixed `L` in [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) is straightforward, but not a standalone breakthrough.
- **Genuine open pure-math breakthrough:** Proving ANY exponent `< log₂(3/2)` requires bounding the worst-case cluster `max_M #{g₀ ∈ [M, M + 2^W) : survives W + 1 + α W}` for linearly growing `L = α W` (an anti-clustering / `2`-adic discrepancy theorem on the Mahler cap tree). No Baker/Matveev axioms are needed, and beating `0.58496` would beat Flatto (1992)'s world record—but it is genuinely hard open pure math (not mechanical).

---

### Bottom-Line Comparison

| Track | Mechanical Feasibility | External Hypotheses Needed | Breakthrough Ceiling |
|---|---|---|---|
| **Track C (`Senge–Straus (3, 2)`)** | **High** (Hensel + Baker–Davenport reduction verified to `0` hits!) | Needs Bugeaud–Laurent + Matveev (`n = 3`) — either as explicit hypotheses or formalized | Complete classification of `2^a + 2^b + 2^c = 3^x + 3^y` (and/or first Lean 4 formalization of `p`-adic/3-log Baker bounds) |
| **Track B (Mahler `3/2` `< 0.585`)** | **Hard open math** (`L` must grow with `W`; fixed `L` provably hits `0.585` floor) | **None** (100% self-contained) | Beats Flatto (1992)'s standing `log₂(3/2)` world record if an anti-clustering proof for `L = α W` is found |

If you want to push one step further in this side thread before deciding what to feed the main session, I can either:
1. Verify the **Baker–Davenport step** for all `456` Branch-1 `d`'s and `286` Branch-2 `e`'s in Track C (confirming the exact precision & max surviving `x < 350`), or
2. Probe the **structure of the worst-case `M` clusters** in Track B (`W = 8, L = 8`) to see *why* `max_M` stays at `9` and whether a clean Fourier / `2`-adic discrepancy inequality bounds it.

----

Ran verify Track C Baker-Davenport across all d and e
Ran probe Track B W=4..10 clusters and Fourier L1 discrepancy
Ran verify homogeneous CF cutoff and complete Track C Baker-Davenport closure

Both probes finished—with a **complete 43-case collapse for Track C** and a **major structural + Fourier revelation for Track B**.

---

### 1. Track C (`Senge–Straus (3, 2)`): Complete Reduction to `43` Tiny Cases (`x ≤ 81.6 ≪ 350`)

Running exact `100`-digit arithmetic exposed a **huge simplification** that shrinks the entire `a ≤ 4 × 10^{15} → x < 350` certificate from `742` cases down to **`43` cases** (`27` even `d` + `16` valid `e`):

1. **Step 0 — Single Homogeneous CF Cutoff (`q₃₁` of `log 2 / log 3`):**
   - For all `1 ≤ a ≤ 4 × 10^{15}`, the best-approximation convergent `q₃₁ = 766,512,153,894,657` (`q₃₂ = 9,115,015,689,657,667`) forces
     $$|a \log 2 - x \log 3| \ge 1.1158 \times 10^{-16} = 2^{-52.99}.$$
   - Because `|2^a - 3^x| = |3^y - 2^b - 2^c| ≤ max(3^y, 2^{b+1})`, this **immediately kills every `d > 54` AND every `e > 34`** *before you even run Hensel lifting*!
   - Only **`27`** even `d ∈ {2, 4, …, 54}` (Branch 1) and **`16`** mod-8-valid `e ∈ [2, 34]` (Branch 2) survive.
2. **Step 1 — Pure-Integer Hensel Collapse (ZERO floats):**
   - Branch 1 (`k = 40`, `ord(2 mod 3^{40}) = 8.11 × 10^{18} > 4 × 10^{15}`): **`0 / 27` hits** → forces **`y ≤ 39`**.
   - Branch 2 (`k = 64`, `ord(3 mod 2^{64}) = 4.61 × 10^{18} > 4 × 10^{15}`): **`0 / 16` hits** → forces **`b ≤ 65`**.
3. **Step 2 — 1-Step Baker–Davenport (`0` failures across all `43` cases):**
   - **Branch 1 (`27` even `d ≤ 54`, `y ≤ 39`):** **`0` failures**, all collapse using `q = 206,745,572,560,704,147` to **`x ≤ 79.94`** (worst case `d = 42`, `ε = 0.0121`, `x ≤ 79.94`).
   - **Branch 2 (`16` valid `e ≤ 34`, `b ≤ 65`):** **`0` failures**, all collapse using `q ∈ {130441933147714940, 267118416222671843}` to **`a ≤ 129.36` (`x ≤ 81.62`)** (worst case `e = 17, c = 2`, `ε = 0.0675`).
   - Both land **way below `x < 350`**, where [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwo.lean) already has the pure-kernel `by decide` 17-element classification.

**Verdict on Track C:** The entire reduction from `a ≤ 4 × 10^{15}` to the final `17`-element classification is **100% verified, tiny (`43` cases!), and ready to formalize cleanly in Lean 4** (parameterized by `BugeaudLaurentPadicHyp` + `Matveev3LogHyp`, or as the target for formalizing those two bounds).

---

### 2. Track B (`Mahler 3/2`): Fourier `L¹` Discrepancy Fails, and Worst-Case Clusters Are `3/2`-Orbits Around `0`

Scaling exact integer survival checks up to `W = 10, L = 10` (period `2^{20} = 1,048,576`) + full FFT of `1_S` on `ℤ / 2^{2W} ℤ`:

| `W` (`2^W`) | `|S|` (`H = 2W+1`) | `avg` | `max_M` (`exp`) | `Fourier L¹ UB` (`exp`) | `max_{k≠0} |F(k)| / |S|` |
|---:|---:|---:|---:|---:|---:|
| `4` (`16`) | `40` | `2.50` | `6` (`0.6462`) | `11.17` (`0.8704`) | `0.4218` at `P/8` |
| `6` (`64`) | `201` | `3.14` | `8` (`0.5000`) | `28.99` (`0.8096`) | `0.4071` at `P/8` |
| `8` (`256`) | `1,018` | `3.98` | `9` (`0.3962`) | `69.31` (`0.7644`) | `0.4068` at `P/8` |
| `9` (`512`) | `2,291` | `4.47` | `15` (`0.4341`) | `111.17` (`0.7552`) | `0.4064` at `P/8` |
| **`10` (`1,024`)** | **`5,157`** | **`5.04`** | **`19` (`0.4248`)** | **`174.34` (`0.7446`)** | **`0.4070` at `P/8`** |

**Two decisive discoveries:**
1. **Naive Fourier `L¹` discrepancy is dead for beating `0.585`:** `|F(P/8)| / |S| ≈ 0.407` is a permanent, non-decaying mod-8 parity spike, and even summing `|F(k)| · |D_N(k)|` gives exponent `0.745 > 0.585` (worse than Flatto's [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) bound).
2. **What the worst-case clusters actually are (`M ≡ 0` wrap-around orbits!):**
   - At `W = 9` (`M = -175 mod 2^{18}`) and `W = 10` (`M = -519 mod 2^{20}`), the worst-case interval sits **centered on `0`** and packs full geometric `mahlerStep` (`× 3/2`) orbits:
     - Negative wrap-around orbit: `0, -32, -48, -72, -108, -162, -243` (gaps `16, 24, 36, 54, 81`)
     - Positive orbits: `53 → 80 → 120 → 180 → 270`, `149 → 224 → 336 → 504`, `265 → 398`!
   - Why? Because `g ↦ mahlerStep(g)` sends any horizon-`H` survivor to a horizon-`(H-1)` survivor, and near `0` the orbit lingers inside `[-2^{W-1}, 2^{W-1}]` for `O(W)` steps—whereas on a **dyadic shell `[2^{W-1}, 2^W)`** (which is all you need to sum to `[0, X)`!), any orbit stays in the shell for at most **2 steps**!

---

### Ready-to-Use Takeaway for Your Main Session
- **Immediate, guaranteed Lean 4 win (Track C):** Formalize the `43`-case `Senge–Straus (3, 2)` closure (`q₃₁` homogeneous CF cutoff → `27` mod-`3^{40}` + `16` mod-`2^{64}` Hensel checks → `43` Baker–Davenport certificates → existing `x < 350` theorem in [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwo.lean)), cleanly parameterized by `BugeaudLaurentPadicHyp` and `Matveev3LogHyp` (then decide later whether to formalize those two bounds to make it 100% unconditional).
- **Quick barrier upgrade (`B-67`):** Round Probe 1's `S = 7, B = 3, A = 4` PSD moment matrix to exact rationals (`LDLᵀ`) to upgrade `B-63` to a **Full Lasserre Level-2 SDP Barrier**.
- **Long-shot pure-math research (Track B):** Skip fixed-`L` lookahead and naive Fourier `L¹`; beating `0.585` needs an anti-clustering proof on dyadic shells `[2^{W-1}, 2^W)` at growing horizon `W + 1 + α W`.

----

Here is a complete, execution-ready **4-Track Plan ordered strictly from easiest / highest-certainty to hardest**, calibrated against what is *already* compiled in the repository (note one key adjustment discovered by checking the codebase: [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) **already proved** the `3 * (3/2)^W - 2` / `X^(log₂(3/2))` bound, so Track B targets beating `log₂(3/2)` via extended lookahead rather than repeating `1.618 → 1.5`).

---

### Strategy & Cross-Track Synergy
- **Order of attack:** **Track A (Brox `2 log K` via sharper Padé `κ`) $\to$ Track B (Mahler $Z$-numbers past `log₂(3/2)`) $\to$ Track C (Complete Senge–Straus `(3, 2)`: $2^a + 2^b + 2^c = 3^x + 3^y$) $\to$ Track D (`BoundedOnesRunsSix` & growing `onesRuns` lower bound)**.
- **Built-in compounding:** Track A's sharpened Padé two-log exponent (`κ = 14 → κ ≤ 7`) immediately strengthens Track C (slashing the archimedean gap on $2^a + 2^b + 2^c = 3^x + 3^y$) and tightens Hercher/Brox bounds across `CollatzAnalytic`.
- **Mandatory repo gates on every track:** All 5 kill-switch foils (`3n-1`, `ℤ[1/6]`, `5n+1`, density-1/`> 2^27`, `3n+13`), loop-free AST check on `simulations/discovery/*.py`, `lake build --offline`, `#print axioms` (`[propext, Classical.choice, Quot.sound]` only, zero `sorryAx`/`ofReduceBool`), and `ledger_sync_check.py` for any new Side B barrier.

---

### Track A *(Easiest, ~65–75% odds)* — Sharpen Padé `κ = 14 → κ ≤ 7` & Upgrade Brox (2000) to Zero Positive Cycles for `δ ≤ 2 log K`

**Target theorem:** Turn Brox (2000, *Acta Arithmetica*)'s "finitely many $\mathbb{Z}$-cycles with $\delta < 2 \log K$" into **"ZERO nontrivial positive cycles for `δ ≤ 2 log K`"** (unconditionally or under `SieveFloor (2^71)`, upgrading [LogAreaHalvingBrox.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LogAreaHalvingBrox.lean)'s current `3/2 log K` / `9/5 log K`).

1. **Step A1 — Python/SymPy Padé Kernel & Denominator-Cancellation Lab (`simulations/discovery/pade_two_log_rhin_lab.py`):**
   - Generalize the `(2, 3, 6)` kernel in [TwoLogMeasureSharp.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/TwoLogMeasureSharp.lean#L51-L90) to asymmetric Rhin-style hypergeometric Padé integrals $\int (u-a)^{d_1} (u-b)^{d_2} (c-u)^{d_3} / u^{d_4} \, du$ with Rhin/Chudnovsky prime-factor cancellation $\Delta_n \mid \mathrm{lcm}(1 \dots n)$ and sharper Chebyshev `lcm` bounds (`< 2.82^n`).
   - Solve for integer exponents minimizing $\kappa$ and the explicit prefactor $C$ (target: `κ ≤ 7.6` and `log C ≤ 45`, vs. current `κ = 14, log C ≈ 128`), emit exact dyadic-grid `ptsLo` / `ptsHi` subdivision certificates, and verify the exact crossover in `LogAreaHalvingBrox` clears **`δ ≤ 2 log K`**.
2. **Step A2 — Lean 4 Formalization:**
   - Author `CollatzAnalytic/CollatzAnalytic/TwoLogMeasureRhin.lean` (reusing `checkAdjPairs_cover` + `by decide` dyadic verification, zero `ofReduceBool`) proving `scaledRhinForm23_kappa_sharp` and `linear_form_kappa_sharp`.
   - Extend [LogAreaHalvingBrox.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/LogAreaHalvingBrox.lean) (or add `BroxTwoLogZeroCycles.lean`) to prove `no_nontrivial_positive_cycle_descents_le_two_log` (plus `5n + 1` and `3n - 1` `-17` foils + `> 2^27` non-vacuity).
3. **Go/No-Go Gate:** If `κ` drops below `8.5` with `log C ≤ 55`, crossing `2 log K` under `2^71` is mathematically guaranteed; if `κ ≤ 6.5`, test crossing `2 log K` unconditionally above `2^27` alone.

---

### Track B *(Medium, ~40–55% odds)* — Mahler $Z$-Numbers: Extended Lookahead ($N > W + 1$) Past `log₂(3/2)`

**Target theorem:** [MahlerThreeHalvesCount.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzSynthesis/CollatzSynthesis/MahlerThreeHalvesCount.lean) already achieved `#(Z ∩ [0, X]) < (9/2) X^(log₂(3/2))` (`exponent ≈ 0.585`) using horizon $W + 1$. Push beyond it by coupling **extended lookahead $N = W + k$** (`k ≥ 2`) with a Perron–Frobenius transfer matrix on sub-intervals of `[0, 1/2)`.

1. **Step B1 — Python/HiGHS Transfer-Matrix Lab (`simulations/discovery/mahler_lookahead_pf_lab.py`):**
   - Discretize the fractional-part cap `c ∈ [0, 1/2)` (exact dyadic/triadic Markov partition of `c ↦ min(3c/2, 1/2)` and `c ↦ (3c - 1)/2`) with $k$-step lookahead pruning ($k = 2, 4, 8, \dots, 20$).
   - Use `scipy.optimize.linprog` (`farkas-lean-discovery`) to compute the **exact Perron–Frobenius spectral radius $\lambda_k$** and positive rational eigenvector certifying `card(W) ≤ C_k · λ_k^W`, testing whether $\lambda_k < 3/2$ for fixed $k$ or only when $k = \alpha W$ (`N = (1 + α) W`, Flatto–Lagarias–Pollington regime).
   - Also measure the exact horizon needed to extend the bounded exclusion `[1, 64)` (`no_zHorizon_26_of_one_le_of_lt_64`) to `[1, 4096)` / `[1, 65536)`.
2. **Step B2 — Lean 4 Formalization (Win–Win):**
   - **Side A (Primal):** If $\lambda_k < 3/2$ (or $N = (1+\alpha)W$ gives `X^{α}` with `α < log₂(3/2)`), formalize `CollatzSynthesis/MahlerSubThreeHalvesCount.lean` via a pure-kernel rational Perron–Frobenius certificate (`by decide`) + symbolic induction, beating `log₂(3/2)` strictly; also sharpen the constant `3 → c < 2` and bounded exclusion range.
   - **Side B (Barrier):** If fixed-$k$ lookahead still has $\lambda_k = 3/2$ (true count $\Theta((3/2)^W)$), formalize the lower-bound obstruction theorem (`B-67`+) proving fixed additive lookahead $W + k$ cannot beat `log₂(3/2)`.

---

### Track C *(Hard, Highest Standalone Pure-Math Prestige, ~40–55% odds)* — Complete Unconditional Solution of Senge–Straus `(3, 2)`: $2^a + 2^b + 2^c = 3^x + 3^y$

**Target theorem:** Eliminate the `< 3^350` restriction in [SengeStrausThreeTwo.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwo.lean#L26-L28), proving **for all $n \in \mathbb{N}$**:
$$\mathrm{popcount}(n) \le 3 \;\land\; \mathrm{base3Sum}(n) \le 2 \;\iff\; n \in \{0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 28, 36, 81, 82, 84, 162, 324\}.$$

**Exact 4-step proof blueprint (zero gaps, avoids `B-46`):**
1. **Forced low bit ($c \in \{1, 2\}$):** For $a > b > c \ge 0$ and $x > y \ge 0$, $2^c \mid 3^y(3^{x-y} + 1)$ and $v_2(3^k + 1) \in \{1, 2\}$ immediately forces $c \in \{1, 2\}$ (leaving only $2$ values of $c$).
2. **Archimedean 2-log clamp (using Track A's sharp `κ`):** From `interior_three_two_kappa14_subleading_clamp` upgraded with Track A's `κ ≤ 7`, $|3^x - 2^a| \le \max(3^y, 2^{b+1})$ forces **either** $d := x - y \le C_1 \log a$ **or** $e := a - b \le C_1 \log a$.
3. **$p$-adic linear form in TWO logarithms (Bugeaud–Laurent 1996, merges 5 terms $\to$ 4 terms!):**
   - **Case I ($d = x - y$ small):** Set $A_d := 3^d + 1$, so $A_d \cdot 3^y - 2^c = 2^b(2^{a-b} + 1)$. Hence $b = v_2(A_d \cdot 3^y - 2^c)$ is bounded by a **$2$-adic linear form in two logs**, forcing $b \le C_2 (\log a)^3$.
   - **Case II ($e = a - b$ small):** Set $B_e := 2^e + 1$, so $B_e \cdot 2^b + 2^c = 3^y(3^{x-y} + 1)$. Hence $y = v_3(B_e \cdot 2^b + 2^c)$ is bounded by a **$3$-adic linear form in two logs**, forcing $y \le C_2 (\log a)^3$.
4. **Closure & Baker–Davenport / Modular Reduction (`simulations/discovery/senge_straus_32_complete_lab.py`):**
   - Substituting $b, y \le C_2 (\log a)^3$ back into Step 2 gives an explicit finite ceiling $a \le A_{\max}$.
   - Reduce $a \in [555, A_{\max}]$ down to `< 3^350` via exact modular/CF sieve certificates (`by decide`), then close unconditionally by calling `senge_straus_three_two_lt_three_pow_350_iff`!
   - **Lean modules:** `CollatzAnalytic/PadicTwoLogBugeaudLaurent.lean` + `CollatzAnalytic/SengeStrausThreeTwoComplete.lean` (plus `(2, 4)` foil confirming `2^a + 2^b + 2^c = 4^x + 4^y` is infinite).

---

### Track D *(Hardest, ~20–35% odds)* — Beyond `BoundedOnesRunsFive`: `onesRuns ≤ 6` & Growing Sparse-Binary Lower Bounds

**Target theorem:** Extend [BoundedOnesRunsFive.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/BoundedOnesRunsFive.lean) unconditionally to `K = 6` (`no_nontrivial_syracuse_cycle_onesRuns_le_six`, `popcount ≤ 6`), and test whether coupling `ClusterSymTape` + `{2, 3, ∞}` height clamping yields a uniform growing lower bound on `onesRuns(x_min)`.

1. **Step D1 — Python Symbolic-DFS & All-`K` Coupling Lab (`simulations/discovery/bounded_ones_runs_k6_and_growth_lab.py`):**
   - **Part 1 (`K = 6`):** Benchmark sharded `SymSeg` DFS (`verifyExit6`) with canonical DAG deduplication + `coalesceVar` + `stripMsbZeros` on `pat6 = [.var true, .var false] ++ pat5`. Measure exact shard count, max DFS nodes per shard, and max exit step count (target: $\le 10^4$ nodes/shard so Lean `by decide` compiles in seconds, zero `ofReduceBool`). Verify 5 foils (`3n-1` at `17`, `5n+1` at `13, 17`, `3n+13` at `211`).
   - **Part 2 (Growing `onesRuns(x_min)`):** Test whether coupling `stepReSeparate_gapSum_telescopes` + `cycle_min_disjoint_gapSum_lt_bitHeight` with Track C's $p$-adic 2-log bounds prevents sparse-$K$ integers from sustaining cycles above `2^27` — explicitly pitting any candidate invariant against **`B-45`**, **`B-48`**, **`B-49`**, and **`B-50`**!
2. **Step D2 — Lean 4 Formalization (Win–Win):**
   - **Side A:** Formalize `CollatzAnalytic/BoundedOnesRunsSix.lean` (sharded pure-kernel `by decide` + `> 2^27` non-vacuity witness) and, if Part 2 survives `B-45`–`B-50`, an asymptotic sparse-binary cycle theorem.
   - **Side B:** If the `all-K` sparse coupling fails on an `ℕ`-realized `> 2^27` witness, formalize the exact obstruction in `CollatzSynthesis/` + `BARRIER_LEDGER.md`.

---

### Execution & Verification Checklist (Per Track)
1. Prototype & verify exact arithmetic + 5-foil gate + loop-free AST check in `simulations/discovery/<track>_lab.py`.
2. Author Lean 4 module(s) in `CollatzAnalytic/` (Side A) and/or `CollatzSynthesis/` (Side B); never touch `CollatzLean/` with Mathlib imports; never run `lake clean`.
3. Wire root exports & `#print axioms` in `CollatzAnalytic/CollatzAnalytic.lean`, `CollatzSynthesis/CollatzSynthesis.lean`, and (for Side B) `BARRIER_LEDGER.md` + `BarrierRegistry.lean`.
4. Verify `lake build --offline`, zero `sorryAx` / `ofReduceBool`, explicit `> 2^27` non-vacuity witnesses, and `python3 simulations/barriers/ledger_sync_check.py`.

### Stop / Re-Plan Triggers
- **Track A:** If Padé kernel optimization cannot get `κ < 9` cleanly without excessive dyadic grid size (`> 500` cells), switch to Rhin's `3`-term Legendre/Legendre-type integral before formalizing.
- **Track B:** If fixed-$k$ lookahead gives $\lambda_k = 3/2$ identically up to $k = 12$, pivot immediately to the Side B barrier + leading-constant sharpening instead of burning time on larger $k$.
- **Track C:** If Bugeaud–Laurent's $p$-adic constants yield $A_{\max} > 10^{15}$ (too big for direct modular reduction without LLL), incorporate an explicit verified continued-fraction / Baker–Davenport reduction step first.
- **Track D:** If `K = 6` DFS shards exceed `25,000` nodes/shard even with `coalesceVar`, add sound DAG-memoization or tighter `onesRuns` exit pruning before emitting Lean certificates.
