# Public Release Checklist (`notes/PUBLIC_RELEASE_CHECKLIST.md`)

> **Goal:** Follow these 7 phases in order before switching the GitHub repository from **Private** to **Public**, so mathematicians and automated proof agents can immediately reuse the Lean 4 modules, avoid dead ends in [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md), and reproduce every axiom audit from a fresh clone.

---

## Phase 1 — Lean 4 Kernel & Axiom Audit

- [ ] Verify toolchain pin matches across all packages ([`../lean-toolchain`](../lean-toolchain): `leanprover/lean4:v4.36.0`).
- [ ] Build all three packages cleanly without `lake clean` and without `-j`:
  ```bash
  lake build
  (cd CollatzAnalytic && lake build --offline)
  (cd CollatzSynthesis && lake build --offline)
  ```
- [ ] Confirm all `#print axioms` checks across [`../CollatzLean.lean`](../CollatzLean.lean), [`../CollatzAnalytic/CollatzAnalytic.lean`](../CollatzAnalytic/CollatzAnalytic.lean), and [`../CollatzSynthesis/CollatzSynthesis.lean`](../CollatzSynthesis/CollatzSynthesis.lean) report **only** standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and **zero** `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`:
  ```bash
  lake env lean CollatzLean.lean
  (cd CollatzAnalytic && lake env lean CollatzAnalytic.lean)
  (cd CollatzSynthesis && lake env lean CollatzSynthesis.lean)
  ```
- [ ] Scan the entire Lean codebase for leftover proof escapes or forbidden tactics:
  ```bash
  git grep -nE "\bsorry\b|\badmit\b|native_decide|\baxiom\b" -- '*.lean'
  ```
  Verify every remaining hit is only in comments/docstrings or explicitly documented axioms (`RhinStatement` in `CollatzAnalytic/RhinBridge.lean`, separated from unconditional `scaledRhinForm23_kappa14`).
- [ ] Confirm every conditional positive theorem introduced since the last release includes a verified non-vacuity witness (`example : ∃ n > 2^27, ...`).

---

## Phase 2 — Python Simulations & AST Audit

- [ ] Syntax-check all Python scripts under [`../simulations/`](../simulations/README.md):
  ```bash
  python3 -m compileall -q simulations
  ```
- [ ] Confirm loop-free AST compliance for all active scripts in `simulations/` (no imperative `for`/`while` loops outside documented legacy waivers).
- [ ] Confirm [`../simulations/README.md`](../simulations/README.md) documents every new script added under `simulations/discovery/`, `simulations/certificates/`, or `simulations/barriers/`.

---

## Phase 3 — Number, Record & Barrier Consistency Sweep

- [ ] Recompute exact module and file counts:
  ```bash
  find CollatzLean -name '*.lean' | wc -l
  find CollatzAnalytic/CollatzAnalytic -name '*.lean' | wc -l
  find CollatzSynthesis/CollatzSynthesis -name '*.lean' | wc -l
  ```
- [ ] Check that [`../README.md`](../README.md) matches:
  - Exact module/file counts and latest Phase number.
  - Exact unconditional cycle record (`no_nontrivial_cycles_le_*` in [`../CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean`](../CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean)) and exact verified sieve floor (`2^28` or newer).
  - Exact barrier span (`B-01`–`B-XX`) matching [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md).
  - Latest merged object status across [`../README.md`](../README.md), [`Objects_List.md`](Objects_List.md), [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md), and [`COLLATZ_PLAN.md`](COLLATZ_PLAN.md).
- [ ] Open [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) and confirm **every** `B-XX` barrier appears in both the main ledger table and the bottom **Folklore Approach → Formal Barrier Cross-Reference** table (especially `B-30+`).
- [ ] Verify [`../README.md`](../README.md) leads cleanly with:
  1. The explicit **does not prove the Collatz conjecture** scope notice.
  2. A scannable **Reusable Standalone Theorems** / quick-import snippet so outside mathematicians (including Wall 4 Effective Pillai, `TwoLogMeasureSharp.lean`, `LogTwoMeasure.lean`, `BivariateCarryStokes.lean`) can import results in minutes.

---

## Phase 4 — Privacy, Secrets, Links & History Hygiene

- [ ] Confirm zero local filesystem paths anywhere outside `.lake/`, `.git/`, and `__pycache__/`:
  ```bash
  git grep -nE '/[U]sers/|[C]:\\\\Users\\\\|/home/[a-zA-Z0-9_-]+/' -- ':!*.lake*' ':!__pycache__'
  ```
- [ ] Confirm zero raw external URLs outside [`../references.md`](../references.md), `lake-manifest.json`, [`../LICENSE`](../LICENSE), [`../CITATION.cff`](../CITATION.cff), and [`../NOTICE`](../NOTICE):
  ```bash
  git grep -nE '[h]ttps?://' -- ':!references.md' ':!*lake-manifest.json' ':!LICENSE' ':!CITATION.cff' ':!NOTICE'
  ```
- [ ] Verify every local Markdown relative link across [`../README.md`](../README.md), [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md), and [`notes/`](README.md) resolves to an existing file on disk:
  ```bash
  python3 -c '
  import re, pathlib, sys, urllib.parse
  mds = [pathlib.Path("README.md"), pathlib.Path("BARRIER_LEDGER.md"), pathlib.Path("simulations/README.md")] + sorted(pathlib.Path("notes").glob("*.md"))
  bad = 0
  for f in mds:
      txt = f.read_text()
      for l in re.findall(r"\[[^\]]+\]\(([^)]+)\)", txt):
          if l.startswith("#") or "://" in l: continue
          target = (f.parent / urllib.parse.unquote(l.split("#")[0])).resolve()
          if not target.exists():
              print("BROKEN:", f, "->", l); bad += 1
  print("ALL_MD_LINKS_OK" if bad == 0 else f"BROKEN_COUNT={bad}")
  sys.exit(bad)
  '
  ```
- [ ] Check untracked/ignored files and secrets (`API keys`, `.env`, scratch outputs):
  ```bash
  git status --ignored -s
  ```
- [ ] Review git author name/email and recent commit messages before publishing history:
  ```bash
  git log --format='%h %an <%ae> %s' -n 30
  ```

---

## Phase 5 — IP Protection, Attribution, Citation & Priority Proof

> **Realistic IP Scope (Practical Guidance, Not Legal Advice):** Mathematical theorems, identities, and conjectures themselves cannot be copyrighted, whereas your **Lean 4 code, certificate generators, Python labs, curated tables (`BARRIER_LEDGER.md`), and research prose** are automatically protected by copyright upon creation. Once public, you protect your credit and repository references by combining **legally enforceable Apache 2.0 attribution**, **immutable timestamped priority (DOI + SWHID + signed tags)**, and **frictionless citation metadata**.

### 5A. Mandatory Legal Attribution (`Apache-2.0` + `NOTICE` + File Headers)
- [ ] Verify [`../LICENSE`](../LICENSE) (`Copyright 2026 Ignatius Pang`, Apache License 2.0) is intact in the repository root.
  - *Why keep Apache 2.0:* It matches Mathlib4 (so Lean mathematicians can import your modules directly without license incompatibility) and gives explicit **patent grant** and **mandatory attribution retention** clauses. (Only switch `notes/` prose to `CC-BY-4.0` or code to `GPLv3` if you intentionally want copyleft at the cost of blocking Mathlib upstreaming.)
  - *Important rule:* **Do NOT add custom "no-AI" or bespoke attribution clauses** onto Apache 2.0—that makes the license non-OSI-standard and causes institutional/Mathlib teams to avoid the repo.
- [ ] Create a root `NOTICE` file (enforced under **Apache 2.0 Section 4(d)**—every downstream distributor of derivative works is legally required to keep and display this notice; add `Macquarie University` to the `Copyright` line if released as institutional/co-owned IP per 5D):
  ```text
  collatz-lean4-verified (CollatzLean, CollatzAnalytic, CollatzSynthesis)
  Copyright 2026 Ignatius Pang

  Affiliation: Australian Proteome Analysis Facility (APAF), Macquarie University
  Original repository: <github-repo-url>
  Author ORCID: <your-orcid-id>
  Archival DOI: <reserved-zenodo-doi>

  This software includes machine-checked Lean 4 formalizations, Python discovery
  labs, and the Formal Barrier Ledger (B-01..B-XX) authored by Ignatius Pang
  (Australian Proteome Analysis Facility (APAF), Macquarie University).
  Per Apache License 2.0 Section 4(d), redistributors of derivative works must
  retain this NOTICE file alongside the LICENSE.
  ```
- [ ] Add compact **SPDX + copyright headers** to flagship `.lean` and `.py` files (survives file-level copy/paste under **Apache 2.0 Section 4(c)**):
  - Lean 4 header:
    ```lean
    /-
    Copyright (c) 2026 Ignatius Pang.
    Released under Apache 2.0 license as described in the file LICENSE.
    SPDX-License-Identifier: Apache-2.0
    -/
    ```
  - Python header:
    ```python
    # Copyright (c) 2026 Ignatius Pang.
    # SPDX-License-Identifier: Apache-2.0
    ```
- [ ] Keep **Apache 2.0 Section 6 (Trademarks & Endorsement)** in mind: the license does **not** allow downstream forks to use your name or project branding to imply endorsement. Never grant trademark permission in `README.md`.

### 5B. Immutable Priority & Independent Timestamping
- [ ] **Reserve a Zenodo DataCite DOI *before* tagging `v1.0.0`:**
  - Connect your GitHub account to Zenodo (or use the repository's Zenodo deposit workflow) and **pre-reserve** a DOI + Concept DOI so `v1.0.0` embeds its own permanent citation DOI directly inside `CITATION.cff`, `NOTICE`, and [`../README.md`](../README.md).
  - *Why this protects priority:* A Zenodo DataCite DOI is permanent, indexed across scholarly graphs, and cannot be silently altered or deleted like an unarchived git branch.
- [ ] **Link an ORCID iD:** Create/use a free ORCID researcher identifier and include it in `CITATION.cff`, `NOTICE`, and your Zenodo deposit so credit stays unified across name variations.
- [ ] **Configure cryptographic git commit/tag signing (SSH or GPG):** Ensure `git tag -s v1.0.0` verifies with a `Verified` badge on GitHub, cryptographically binding releases to your key.
- [ ] **Preserve chronological git history:** Keep original commit history intact when going public (never squash away the development timeline proving when each barrier and theorem was formalized).
- [ ] *(Optional, high academic payoff)* Write a short **3–5 page Technical Note / Artifact Summary PDF** (deposited alongside the Zenodo DOI or as a preprint) pointing readers to the Lean 4 modules and [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md) so Google Scholar and Semantic Scholar index your work directly as a citable paper.

### 5C. Frictionless Citation & AI/RAG Attribution Signals
- [ ] Create `CITATION.cff` in the repository root (GitHub renders a **"Cite this repository"** sidebar widget automatically from this file):
  ```yaml
  cff-version: 1.2.0
  message: "If you use this Lean 4 library, standalone (2, 3) theorems, or Barrier Ledger in research or AI benchmarks, please cite this repository."
  title: "collatz-lean4-verified: Machine-Checked Partial Results, Reusable (2, 3) Diophantine Theorems, and Formal Barrier Atlas"
  type: software
  authors:
    - family-names: Pang
      given-names: Ignatius
      affiliation: "Australian Proteome Analysis Facility (APAF), Macquarie University"
      orcid: "<your-orcid-id>"
  license: Apache-2.0
  version: "1.0.0"
  date-released: "<YYYY-MM-DD>"
  repository-code: "<github-repo-url>"
  doi: "<reserved-zenodo-doi>"
  keywords:
    - lean4
    - formal-verification
    - collatz-conjecture
    - diophantine-approximation
    - barrier-ledger
    - number-theory
  ```
- [ ] Add a **`## How to Cite & Attribute`** section near the bottom of [`../README.md`](../README.md) with a ready-to-copy BibTeX entry (linking your repo URL and Zenodo DOI from [`../references.md`](../references.md)):
  ```bibtex
  @software{pang2026collatzlean,
    author    = {Pang, Ignatius},
    title     = {collatz-lean4-verified: Unconditional Partial Results, Reusable (2, 3) Diophantine Theorems, and Formal Barrier Atlas},
    year      = {2026},
    version   = {1.0.0},
    doi       = {<reserved-zenodo-doi>},
    note      = {Lean 4 (v4.36.0) repository; GitHub repo URL listed in references.md}
  }
  ```
- [ ] Strengthen **AI-training & retrieval attribution** naturally (without breaking open licenses): keep consistent canonical project/theorem identifiers (`collatz-lean4-verified`, `CollatzLean`, `BiRadixCarrySystem`, `BARRIER_LEDGER.md`), keep `Copyright 2026 Ignatius Pang` + DOI inside [`../README.md`](../README.md), `NOTICE`, `CITATION.cff`, and root module docstrings so both LLMs and citation tools link the theorems and barriers back to your repo.
- [ ] Verify [`../references.md`](../references.md) lists all external literature citations cleanly and prepare GitHub repository metadata before flipping visibility:
  - **Description:** `Machine-checked Lean 4 (v4.36.0) partial results for Collatz (zero sorry/ofReduceBool), reusable (2, 3) Diophantine & Carry-Stokes theorems, and a formal Barrier Ledger.`
  - **Topics:** `lean4`, `formal-verification`, `mathematics`, `number-theory`, `collatz-conjecture`, `diophantine-approximation`, `theorem-proving`, `formal-methods`

### 5D. Workplace Affiliation & Institutional Attribution (APAF, Macquarie University)
- [ ] **Check Macquarie University IP & Open-Source Policy Sign-Off (Practical Guidance, Not Legal Advice):**
  - Review university IP policy / speak with your APAF supervisor or Macquarie University commercialization/research office *before* flipping public—especially if workplace compute, staff time, or work-allocated AI tokens contributed—to confirm which release model applies:
    - **(a) Personal hobby release with institutional affiliation & acknowledgement:** Keep `Copyright 2026 Ignatius Pang` in [`../LICENSE`](../LICENSE) and `NOTICE`, credit APAF / Macquarie University in `README.md`, `CITATION.cff`, and Zenodo, and include a clear non-endorsement / personal-time note if appropriate.
    - **(b) Institutionally supported or co-owned workplace release:** Update [`../LICENSE`](../LICENSE) and `NOTICE` to list `Copyright 2026 Ignatius Pang and Macquarie University (Australian Proteome Analysis Facility)` (or the wording requested by Macquarie University), and include any required facility/NCRIS/Bioplatforms Australia acknowledgement if applicable.
- [ ] **Propagate machine-readable institutional metadata:** Ensure `"Australian Proteome Analysis Facility (APAF), Macquarie University"` (plus Macquarie University's ROR identifier if depositing on Zenodo) is filled into:
  1. `CITATION.cff` (`affiliation:` under `authors:`).
  2. `NOTICE` (Apache 2.0 §4(d) mandatory derivative-work notice).
  3. **Zenodo creator affiliation** (so DataCite, ORCID, OpenAIRE, and institutional research trackers automatically index the DOI under APAF and Macquarie University).
- [ ] Add a **`## Affiliation & Acknowledgements`** section to [`../README.md`](../README.md) using one of the two templates below:
  - *Option A (personal project acknowledging workplace):*
    ```markdown
    ## Affiliation & Acknowledgements

    Authored by Ignatius Pang, **Australian Proteome Analysis Facility (APAF), Macquarie University**, Sydney, Australia.
    This work is a personal research project undertaken independently outside core facility duties; views and any errors are the author's own and do not necessarily represent Macquarie University or APAF.
    ```
  - *Option B (explicit workplace / facility contribution):*
    ```markdown
    ## Affiliation & Acknowledgements

    Authored by Ignatius Pang at the **Australian Proteome Analysis Facility (APAF), Macquarie University**, Sydney, Australia.
    We gratefully acknowledge support from APAF and Macquarie University <optional: and computational/AI resources used during development>.
    ```
- [ ] **Institutional Branding & APAF Footers Check:**
  - Use **plain-text** institutional attribution (`Australian Proteome Analysis Facility (APAF), Macquarie University`); do **not** embed official Macquarie University or APAF logos/wordmarks without written brand approval.
  - Decide before release whether to keep or standardize the existing `<!-- APAF Bioinformatics | ... | Approved | ... -->` HTML metadata footers across public Markdown files so attribution matches your chosen Option (a) or Option (b) cleanly.

---

## Phase 6 — Clean-Clone Dry Run

- [ ] Test a completely clean clone in a temporary directory to prove nothing depends on local untracked files or cached state:
  ```bash
  git clone --depth 1 . /tmp/collatz_lean_release_check
  cd /tmp/collatz_lean_release_check
  lake build
  (cd CollatzAnalytic && lake build --offline)
  (cd CollatzSynthesis && lake build --offline)
  lake env lean CollatzLean.lean
  (cd CollatzAnalytic && lake env lean CollatzAnalytic.lean)
  (cd CollatzSynthesis && lake env lean CollatzSynthesis.lean)
  cd - && rm -rf /tmp/collatz_lean_release_check
  ```

---

## Phase 7 — Tag, Archive, Flip Public & Monitor Attribution

- [ ] Commit `NOTICE`, `CITATION.cff`, header updates, and release polish changes, then push while still **Private** (`git status -sb` completely clean).
- [ ] Create and push a **signed** annotated release tag (e.g. `v1.0.0`):
  ```bash
  git tag -s v1.0.0 -m "Public release: Lean 4.36.0 verified partial results, (2, 3) Diophantine core, and Barrier Ledger"
  git push origin v1.0.0
  ```
- [ ] Change GitHub repository visibility **Private → Public** (`Settings` → `Danger Zone` → `Change repository visibility`), verify the **Cite this repository** button appears in the sidebar, and add the description + topics from Phase 5C.
- [ ] Publish the GitHub Release on tag `v1.0.0` (finalizing your **Zenodo DOI** automatically if GitHub-Zenodo integration is enabled, or upload/finalize the reserved deposit) summarizing:
  1. Unconditional cycle record (`m ≤ ...`, zero axioms/`sorry`/`ofReduceBool`).
  2. Reusable standalone `(2, 3)` theorems (`TwoLogMeasureSharp`, `LogTwoMeasure`, `BivariateCarryStokes`, plus any solved Wall 4–5 theorems).
  3. The machine-checked `B-01`–`B-XX` Barrier Atlas ([`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md)).
- [ ] Trigger an independent **Software Heritage** save (`Save code now`) on your public GitHub URL to record an immutable cryptographic **SWHID** outside GitHub and Zenodo.
- [ ] Open the public repository URL in an incognito browser tab and verify [`../README.md`](../README.md), [`../BARRIER_LEDGER.md`](../BARRIER_LEDGER.md), `NOTICE`, `CITATION.cff`, and [`WALLS_RESEARCH_GUIDE.md`](WALLS_RESEARCH_GUIDE.md) render cleanly with zero broken links.
- [ ] **Post-release attribution check (every few months):** Search GitHub, Google Scholar, and arXiv for distinctive identifiers (`collatz-lean4-verified`, `scaledRhinForm23_kappa14`, `CarryWangSystem`, `BARRIER_LEDGER.md`). If a downstream project reuses code without attribution, open a polite issue requesting **Apache 2.0 Section 4(a)–(d)** compliance (`LICENSE` + `NOTICE` + citation) before escalating.

<!-- APAF Bioinformatics | PUBLIC_RELEASE_CHECKLIST.md | Approved | 2026-11-29 -->
