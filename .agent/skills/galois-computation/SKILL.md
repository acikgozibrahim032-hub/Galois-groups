---
name: galois-computation
description: Run deterministic SageMath, PARI/GP, or Python/SymPy computational experiments on parametric polynomial families (irreducibility, discriminants, Newton polygons, monogenicity, and Galois groups) and log empirical findings to notes/.
---
# Galois Computational Discovery Skill

Use this skill whenever exploring polynomial families, testing conjectures, or searching for counterexamples.

## Workflow
1. **Check available engines:** Prefer `sage` or `gp` (PARI/GP) for `galois_group()`, `newton_polygon()`, and number-field monogenicity checks; fall back to `python3` (`sympy` / `cypari2`) only when Sage/PARI are unavailable.
2. **Write parameterized scripts:** Place all scripts under `scripts/` with CLI flags for degree range, coefficient bounds, and output path. Never hardcode single one-off runs.
3. **Compute core invariants systematically:**
   - Irreducibility over $\mathbb{Q}$ and factorization types modulo small primes $p$ (Dedekind's theorem).
   - Discriminant $\Delta(f)$ and whether $\Delta(f)$ is a rational square (separating $A_n$ from $S_n$).
   - $p$-adic Newton polygon slopes and monogenicity indicators (e.g., Jakhar–Khanduja–Sangwan criteria for trinomials).
   - Explicit Galois group structure for small degrees ($n \le 12$).
4. **Log structured outputs:** Save tables, parameter ranges, exceptional cases, and counterexamples to `notes/` (Markdown or CSV).
5. **Label rigor strictly:** Always mark computational results as **Empirical Observation** or **Conjecture**—never as a proof.
