---
name: lean4-galois-proof
description: Formalize polynomial irreducibility, discriminant, Newton polygon, and Galois group theorems in Lean 4 and Mathlib4 inside formal/, ensuring zero sorrys and passing lake build.
---
# Lean 4 & Mathlib4 Formalization Skill

Use this skill whenever writing, editing, or refactoring Lean 4 files in `formal/`.

## Workflow
1. **Audit Mathlib4 first:** Before proving any helper lemma, search `Mathlib.FieldTheory.Galois`, `Mathlib.RingTheory.Polynomial`, and `Mathlib.NumberTheory` for existing definitions and theorems (`Polynomial.Gal`, Eisenstein's criterion, separability, discriminants). Do not duplicate Mathlib results.
2. **Decompose into small lemmas:** Break target theorems into modular, reusable lemmas with explicit hypotheses (degree bounds, monicity, characteristic 0, coprimality).
3. **No unverified `sorry`:** Final commits must contain zero `sorry`s. If a temporary skeleton requires `sorry`, tag it with `-- TODO:` and note it explicitly in the commit message.
4. **Verify before committing:** Run `lake build` inside `formal/` after every edit. Only commit and push when `lake build` exits with code 0 and zero errors.
5. **Keep Mathlib notes updated:** When discovering useful APIs or missing Mathlib lemmas, record them in `notes/mathlib_audit.md`.
