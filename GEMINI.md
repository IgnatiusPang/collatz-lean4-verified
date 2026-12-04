# Workspace Rules (`collatz-lean4-verified`)

1. Enforce all mandatory repository gates in [`AGENTS.md`](AGENTS.md) (`collatz-kill-switches`, `BARRIER_LEDGER.md`, `collatz-anti-treadmill`, `collatz-lean4-standards`, `collatz-sympy-simulation`, `farkas-lean-discovery`, and `zenodo-git-push-sync`).
2. **Mandatory Git Push & Zenodo Sync Gate (`zenodo-git-push-sync`):** Every `git push` to `origin` MUST follow [`.agents/skills/zenodo-git-push-sync/SKILL.md`](.agents/skills/zenodo-git-push-sync/SKILL.md) using `scripts/zenodo_deposit.py --bump patch` and `scripts/zenodo_deposit.py --sync-push` under permanent Concept DOI `10.5281/zenodo.24649154` (Concept RecID `24649154`), staging only explicit file paths so dirty WIP edits never leak.
3. Keep zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`), use British spelling in prose/documentation, and never use em dashes (`U+2014`).

<!-- APAF Bioinformatics | GEMINI.md | Approved | 2026-12-04 -->
