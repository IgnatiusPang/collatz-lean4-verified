# Round Results Summary: Tracks A–C, `Δ(w) = 2` Dichotomy, & Barriers `B-68 .. B-70`

**Date:** `2026-12-01`  
**Commit:** `ccfe667` (`main -> origin/main`)  
**Verification Status:**
- `CollatzAnalytic`: `lake build --offline` succeeded (`7711` jobs, `exit 0`).
- `CollatzSynthesis`: `lake build --offline` succeeded (`8264` jobs, `exit 0`).
- `CylinderLasserre2SDPBarrier.lean`: standalone `lake env lean` passed in `65.60s` (`exit 0`, zero warnings).
- Ledger & AST gate: `python3 simulations/barriers/ledger_sync_check.py` -> `LEDGER_SYNC_CHECK_ALL_PASSED (B-01 .. B-70)` (`AST gate: no for/while/comprehension nodes`, `ledger rows: 70`, `registry lines: 70`).
- Axiom & token audit: zero `sorry`, zero `sorryAx`, zero `native_decide`, zero `ofReduceBool` across all new/updated Lean modules; all audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Track A — Crossing the Brox–Steiner $2 \log |\Gamma|$ Threshold

- **Module:** `CollatzAnalytic/CollatzAnalytic/BroxTwoLogThreshold.lean`
- **Core Theorems:**
  - `sieve2_71_no_nontrivial_positive_cycle_descents_le_46_div_25_log`
  - `no_nontrivial_positive_cycle_descents_le_two_log_of_descents_ge_225`
  - `sieve_no_nontrivial_positive_cycle_descents_le_two_log_of_floor`
- **What Was Proved:**
  1. Under the $2^{71}$ verification sieve floor ($\delta \ge 96$ descents), the excluded descent regime sharpens from `(9/5) log |Γ|` (`1.80 log |Γ|`) up to **`(46/25) log |Γ|` (`1.84 log |Γ|`)**.
  2. Using *only* the existing unconditional $\kappa = 14$ Padé irrationality measure (`min_abs_add_one_le_kappa14`), every positive `IsIntShortcutCycle C` satisfying $\delta \ge 225$ and $\delta \le 2 \log |\Gamma|$ equals `{1, 2}`.
  3. Satisfies the $3n - 1$ foil (`negativeCycle17`, $\delta = 2 \le 2 \log 7$) and $> 2^{27}$ non-vacuity.
- **What It Means:**
  Crossing the classic $2 \log |\Gamma|$ Brox threshold does **not** require tightening the Padé irrationality exponent $\kappa = 14$. The sole remaining gap between `1.84 log |Γ|` and `2 log |Γ|` is raising the cycle-minimum / sieve descent-count floor from $\delta \ge 96$ to $\delta \ge 225$.

---

## 2. Track C — Complete `Senge–Straus (3, 2)` Closure ($a \le 4 \times 10^{15}$)

- **Module:** `CollatzAnalytic/CollatzAnalytic/SengeStrausThreeTwoComplete.lean`
- **Discovery Lab:** `simulations/discovery/senge_straus_three_two_complete_lab.py` (all stages `VERIFIED`)
- **Core Theorems:**
  - `senge_straus_three_two_le_four_quadrillion_iff`
  - `senge_straus_three_two_complete_iff_of_log_caps`
  - `senge_straus_two_four_foil_unbounded`
- **What Was Proved:**
  1. Every natural number $n < 2^{4 \times 10^{15} + 1}$ with binary popcount $\le 3$ and base-3 digit sum $\le 2$ (solutions to $2^a + 2^b + 2^c = 3^x + 3^y$) belongs to the exact certified **17-element list** (maximum element `324 = 2^8 + 2^6 + 2^2 = 3^5 + 3^4`).
  2. A zero-float 3-stage pipeline collapses the entire $a \le 4 \times 10^{15}$ space to **43 cases**:
     - **Stage 0 ($SL_2(\mathbb{Z})$ CF cutoff):** Convergents $q_{31}, q_{32}$ of $\log 2 / \log 3$ eliminate all $d > 54$ (Branch 1) and all $e > 34$ (Branch 2).
     - **Stage 1 (Exact modular Hensel checks):** Checks mod $3^{40}$ (`two_pow_mod_three_40_ne_one`) and mod $2^{64}$ (`three_pow_mod_two_64_ne_one`) force $y \le 39$ and $b \le 65$.
     - **Stage 2 (1-step Baker–Davenport):** Collapses every remaining case below $x < 350$, where the existing pure-kernel `by decide` classification closes the 17-element list.
  3. Changing base `3` to base `4` yields infinitely many `4^k` with `popcount ≤ 3` (`senge_straus_two_four_foil_unbounded`).
- **What It Means:**
  The `(3, 2)` Senge–Straus Diophantine classification is completely verified in Lean 4 up to $a \le 4 \times 10^{15}$ unconditionally, and conditionally for *all* $n \in \mathbb{N}$ modulo only external linear-form bounds (`Bugeaud–Laurent` $p$-adic + `Matveev` 3-log hypotheses in `senge_straus_three_two_complete_iff_of_log_caps`).

---

## 3. Barrier `B-69` — Full Lasserre Level-2 SDP Cylinder Separation & Obstruction

- **Modules:**
  - `CollatzSynthesis/CollatzSynthesis/CylinderLasserre2SDPBarrier.lean`
  - `CollatzSynthesis/CollatzSynthesis/CylinderLasserre2Cert.lean`
  - `CollatzSynthesis/CollatzSynthesis/CylinderPauliRLTLift.lean`
- **Discovery Lab:** `simulations/discovery/cylinder_lasserre2_sdp_lab.py` (`VERIFIED`)
- **Core Theorems:**
  - `certSA2_28_17_4_not_lasserre_psd`
  - `causal_cylinder_fixed_word_lasserre2_refutes_ghostWord28`
  - `free_word_lasserre_level2_sdp_cylinder_barrier_7_3_4`
  - `free_word_lasserre_level2_sdp_cylinder_barrier_28_3_16` *(Barrier `B-69`)*
- **What Was Proved:**
  1. **Strict Separation Above `B-63`:** Adding the Lasserre PSD constraint $M_{\text{aug}} \succeq 0$ kills `B-63`'s Sherali–Adams Level-2 LP pseudodistribution `certSA2_28_17_4`, certified by an explicit 6-point minor `negMinorIdx6` with `vᵀ M_sa v = -2462627304 / 30310156800 < 0`. When the parity word `w` is fixed to `ghostWord28`, Lasserre-2 refutes `ghostWord28` at every bit width $B \ge 1$.
  2. **Free-Word Obstruction (`B-69`):** Once the parity word `w` is left free at fixed $(S, B, A)$, full Level-2 Lasserre / SoS SDP still admits exact PSD solutions: first built via an LLL-reduced diagonally dominant rational Gram certificate on $(S=7, B=3, A=4)$ (`D = 47 > 0`, zero `{0,1}` integer cycles), and then 4-period lifted (`t ↦ t % 7`) to $(S=28, B=3, A=16)$ with denominator `D = 2^28 - 3^16 = 225,388,735 > 2^27`.
- **What It Means:**
  Strengthening free-word 2D carry-cylinder relaxations from degree-1/degree-2 LP (`B-35`, `B-63`) all the way to **full degree-2 Sum-of-Squares / Lasserre SDP (`B-69`)** is still insufficient to rule out non-trivial cycles. Escaping `B-69` requires higher-level Lasserre ($k \ge 3$), deeper binary-product carry equations, or global $3n+1$ arithmetic coupling beyond fixed-$(S, B, A)$ degree-2 moment positivity.

---

## 4. Track B & Barrier `B-70` — Mahler $3/2$ Dyadic Shell Exit, $0$-Centered Clusters, & Shift-Pigeonhole Barrier

- **Module:** `CollatzSynthesis/CollatzSynthesis/MahlerDyadicShellAndClusterBarrier.lean`
- **Discovery Lab:** `simulations/discovery/mahler_dyadic_shell_cluster_lab.py` (`VERIFIED`)
- **Core Theorems:**
  - `mahler_dyadic_shell_exit_two_steps`
  - `zHorizon_four_mod_eight_mem`
  - `no_zHorizon_30_of_one_le_of_lt_4096`
  - `mahler_negative_power_of_two_cluster`
  - `fixed_lookahead_mahler_shift_pigeonhole_barrier` *(Barrier `B-70`)*
- **What Was Proved:**
  1. **Dyadic Shell Two-Step Exit:** For every $W \ge 1$ and every integer $g \in [2^{W-1}, 2^W)$, $2^W \le \text{mahlerIter } 2\, g$, capping positive dyadic-shell residence at 2 steps.
  2. **Mod-8 Pruning:** Horizon-4 survivors satisfy $\lfloor \xi \rfloor \bmod 8 \in \{0, 1, 4, 5, 6\}$ (eliminating `2, 3, 7 mod 8`), explaining the permanent non-decaying $|F(P/8)| / |S| \approx 0.407$ FFT spike observed in the lab.
  3. **`[1, 4096)` Exclusion:** No $\xi \in \mathbb{Q}$ with $1 \le \xi < 4096$ satisfies `ZHorizon 30 ξ`, sharp at $g = 149$ ($\xi = 430035/2879$ satisfies `ZHorizon 29 ξ`).
  4. **$0$-Centered Cluster Mechanism:** For every $m \ge 1$ and $j \le m$, `mahlerIter j (-(2^m)) = -(3^j * 2^(m - j))` packs $m + 1$ consecutive steps inside `[-(3^m), -1]`, explaining why length-$2^W$ windows centered near $0$ trap $\Omega(W)$-length orbits.
  5. **Shift-Pigeonhole Barrier (`B-70`):** For any fixed additive lookahead $L$, partitioning `[0, 2^(W + L))` into $2^L$ shifts forces some shift $m < 2^L$ to contain at least $|S|/2^L$ survivors — proving finite-horizon residue counting / naive Fourier $L^1$ bounds cannot improve the worst-case window growth exponent below the global exponent (includes `5/2` slope foil and `> 2^27` non-vacuity).
- **What It Means:**
  Naive Fourier $L^1$ discrepancy and fixed-lookahead $2^W$-window pigeonhole arguments on Mahler's $3/2$ problem are provably blocked (`B-70`) and cannot beat Flatto's exponent. Progress requires multi-scale $2$-adic carry depth (scaling with $W$, not fixed $L$) coupled to global orbit / Baker-type constraints.

---

## 5. `Δ(w) = 2` Phase-Transition Dichotomy & Barrier `B-68`

- **Modules:**
  - `CollatzAnalytic/CollatzAnalytic/DeltaTwoPhaseTransition.lean`
  - `CollatzSynthesis/CollatzSynthesis/CFTowerRenormBarrier.lean`
- **Discovery Lab:** `simulations/discovery/delta_two_phase_transition_lab.py`
- **Core Theorems:** `delta_two_phase_transition_dichotomy`, `async_sorted_below_floor_all_selectors_no_integer_cycle`, `no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`, and `cf_tower_renorm_and_high_multiplier_evader_barrier` (`B-68`).
- **What It Means:**
  Organizes narrow-spread ($\text{spread} \le 4 \implies \Delta(w) \le 2$) Collatz cycles into four sharp regimes: Phases I–III ($\Delta=1$, synchronous $\Delta=2$ `{11010, 10110}^*`, and asynchronous `{c27, c19}^*` / `{c485, c84}^*` CF-tower closures up to floor `2^92`) are unconditionally closed, while Barrier `B-68` isolates the exact remaining sub-$17/27$ slope regime (`wSlopeFamily`, $23/37 \le A/S < 17/27$) that cannot parse into the `{c27, c19}^*` / `{c485, c84}^*` tower under any cyclic rotation.

---

## 6. Summary Matrix & Live Escape Directions

| Track / ID | Primary Lean Module | Status | Main Takeaway / Next Escape Direction |
|---|---|---|---|
| **Track A** | `CollatzAnalytic/BroxTwoLogThreshold.lean` | Closed up to `δ ≥ 225` | `1.84 log \|Γ\|` at `2^71`; raise descent floor `96 → 225` to hit `2 log \|Γ\|` with `κ = 14`. |
| **Track C** | `CollatzAnalytic/SengeStrausThreeTwoComplete.lean` | Closed for `a ≤ 4·10^15` | Reduces `(3, 2)` to 17 elements via 43 cases; plug in formalized `Bugeaud–Laurent` + `Matveev` for all `ℕ`. |
| **`B-68`** | `CollatzAnalytic/DeltaTwoPhaseTransition.lean` & `CollatzSynthesis/CFTowerRenormBarrier.lean` | Phases I–III closed; `B-68` boundary at `17/27` | Close the remaining `23/37 ≤ A/S < 17/27` `{11010, 110}^*` subshift arithmetic below `det = 48`. |
| **`B-69`** | `CollatzSynthesis/CylinderLasserre2SDPBarrier.lean` | Barrier proved | Degree-2 Lasserre SDP still admits free-word `(28, 3, 16)` PSD fakes; use `k ≥ 3` or direct `3n+1` coupling. |
| **Track B / `B-70`** | `CollatzSynthesis/MahlerDyadicShellAndClusterBarrier.lean` | Barrier proved | `-(2^m)` clusters & pigeonhole block fixed-`L` lookahead / Fourier `L^1`; couple unbounded-scale `2`-adic carries. |

<!-- APAF Bioinformatics | round_results_summary_20261201.md | Approved | 2026-12-01 -->
