# Agent Guidelines (AGENTS.md)

All AI agents working in this repository must follow these Git workflow and technical rules.

## 1. Mandatory Git Workflow (Pull, Commit, Push)
- **Always pull before starting:** Before editing any file or starting a new task, sync the local branch with:
  ```bash
  git pull --rebase origin main
  ```
- **Make small, meaningful commits:** Commit every completed proof step, lemma, script, or documentation update with a clear prefix:
  - `proof:` — Lean 4 / Mathlib4 theorems and lemmas
  - `exp:` — SageMath / PARI-GP / Python experiments and logged outputs
  - `feat:` — New modules, tooling, or structural additions
  - `docs:` — Updates to `README.md`, `notes/`, or `paper/`
  - `fix:` — Build fixes or mathematical corrections
- **Push after verification:** Once changes build and pass checks, push promptly:
  ```bash
  git push origin main
  ```
- **Safety rules:**
  - Never run `git push --force`.
  - Never push a broken Lean build or failing script to `main`.
  - If a merge/rebase conflict occurs, do not overwrite changes blindly; report it or open a clean branch.

## 2. Lean 4 & Mathlib4 Rules
- Search `mathlib4` before proving standard auxiliary lemmas—do not reinvent existing results.
- Do not leave `sorry` in final commits. If a temporary proof skeleton uses `sorry`, annotate it with `-- TODO:` and note it in the commit message.
- Run `lake build` after every Lean edit and confirm zero errors before committing and pushing.
- Prefer short, modular helper lemmas over monolithic tactic blocks.

## 3. SageMath, PARI/GP & Python Rules
- Keep all computational scripts deterministic and parameterized.
- Save experimental summaries, parameter ranges, and counterexamples to `notes/` (Markdown or CSV).
- Clearly distinguish computational observations ("conjecture" / "empirical check") from formal proofs.

## 4. Mathematical Rigor
- Cite exact references (author, year, paper/arXiv ID) for all external theorems used.
- State all hypotheses explicitly in proofs (e.g., separability, characteristic 0, coprimality conditions on $p$).
