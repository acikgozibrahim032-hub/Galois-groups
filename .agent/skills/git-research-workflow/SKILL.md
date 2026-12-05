---
name: git-research-workflow
description: Enforce the repository's mandatory Git sync workflow (pull before editing, conventional commits, build/test verification before push, and safe conflict handling).
---
# Git Research Workflow Skill

Use this skill at the start and end of every task in the `Galois-groups` repository.

## Mandatory Steps
1. **Sync before editing:** Always run:
   ```bash
   git pull --rebase origin main
   ```
2. **Verify before committing:** Confirm all modified scripts run cleanly and `lake build` passes (when `formal/` is touched).
3. **Commit with conventional prefixes:** Keep commits small and atomic using:
   - `proof:` — Lean 4 / Mathlib4 theorems and lemmas
   - `exp:` — SageMath / PARI-GP / Python experiments and `notes/` logs
   - `feat:` — New modules, tooling, or skills
   - `docs:` — `README.md`, `AGENTS.md`, `notes/`, or `paper/` updates
   - `fix:` — Build fixes or mathematical corrections
4. **Push cleanly:** Push verified commits with:
   ```bash
   git push origin main
   ```
5. **Safety:** Never run `git push --force`, never push broken builds to `main`, and stop to report any rebase/merge conflicts instead of overwriting work.
