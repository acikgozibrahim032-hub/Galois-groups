# Galois Groups — Parametric Trinomial Families & Kummer–Cyclotomic Collapse

[![CI](https://github.com/acikgozibrahim032-hub/Galois-groups/actions/workflows/ci.yml/badge.svg)](https://github.com/acikgozibrahim032-hub/Galois-groups/actions/workflows/ci.yml)

Research, deterministic computational discovery, and **Lean 4 / Mathlib4** formal verification repository for a TÜBİTAK 2204-A and Regeneron ISEF Mathematics project investigating irreducibility, monogenicity, discriminants, and Galois group collapse in parametric trinomial families $f(x) = x^n + ax^k + b \in \mathbb{Z}[x]$.

---

## Main Results

1. **Lemma 1 (Even-$\gcd$ Alternating Obstruction):**
   - For any irreducible trinomial $f(x) = x^n + ax^k + b$ with $k \ge 2$ and prime $q$, $q^2 \mid b \implies q \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ (via Dedekind's Index Criterion).
   - When $d = \gcd(n, k)$ is even, $\Delta(f)$ is a rational square ($\text{Gal}(f/\mathbb{Q}) \le A_n$) **iff** $(-1)^{n/2} b = c^2$, and monogenicity forces $c = 1$, i.e., $b = (-1)^{n/2}$.

2. **Main Theorem (Kummer–Cyclotomic Galois Collapse & Grand Dichotomy):**
   For an odd prime $p$ and $p^* = (-1)^{(p-1)/2} p$, consider $f(x) = x^{2p} + a x^p + b \in \mathbb{Z}[x]$ with $a^2 - 4b = p^* m^2$ ($m \ge 1$).
   - **$m = 1$ Rigidity:** Every prime $q \mid m$ (odd $q$, $q = 2$, and $q = p$) divides $[\mathcal{O}_K : \mathbb{Z}[\theta]]$; hence monogenicity forces $m = 1$, $a$ odd, and $b = (a^2 - p^*)/4$ squarefree.
   - **Grand Dichotomy (for monogenic irreducible $f$):**
     - **Tier-2 Collapse:** $|\text{Gal}(f/\mathbb{Q})| = p(p-1)$ ($\text{Gal}(f/\mathbb{Q}) \cong C_p \rtimes C_{p-1} \cong \text{AGL}(1, p)$, a $2p\times$ drop from the generic wreath bound $2p^2(p-1)$) **iff** $|b| = 1$ (equivalently $a^2 = p^* \pm 4$, e.g., $x^6 \pm x^3 + 1$, $x^{10} \pm x^5 - 1$, $x^{10} \pm 3x^5 + 1$, $x^{26} \pm 3x^{13} - 1$, $x^{58} \pm 5x^{29} - 1$).
     - **Tier-1 Collapse:** $|\text{Gal}(f/\mathbb{Q})| = p^2(p-1)$ ($\text{Gal}(f/\mathbb{Q}) \cong (C_p \times C_p) \rtimes C_{p-1}$, a $2\times$ drop) **iff** $|b| > 1$.

---

## Lean 4 Formalization (`formal/`, Lean `v4.33.1` + Mathlib4)

All modules compile with **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`**, targeted imports (no monolith `import Mathlib`), and only standard axioms (`[propext, Classical.choice, Quot.sound]`), verified continuously via GitHub Actions CI.

| Module | Lines | Formalized Definitions & Theorems |
| --- | :---: | --- |
| `formal/GaloisGroups/Basic.lean` | 273 | `trinomial`, `trinomial_natDegree`, `trinomial_monic`, `trinomial_derivative`, `trinomial_irreducible_eisenstein`, `pStar`, `pStar_mod_four`, `kummer_parity`, `kummer_p_dvd_a_iff_p_dvd_b`, `kummer_not_p_sq_dvd_b_of_p_dvd_a`, `kummer_trinomial_irreducible_eisenstein`, `kummer_tier2_prime_form` |
| `formal/GaloisGroups/Discriminant.lean` | 174 | `swanInner`, `swanDiscriminant`, `swanDiscriminant_quadratic`, `swanDiscriminant_depressed_cubic`, `swanDiscriminant_cubic_k2`, `swanDiscriminant_even_gcd_eq`, `swanDiscriminant_isSquare_iff_of_even_gcd`, `swanDiscriminant_kummer_general`, `swanDiscriminant_kummer_collapse` |
| `formal/GaloisGroups/Kummer.lean` | 292 | `dedekind_obstruction_const_term`, `kummer_poly_square_identity`, `kummer_even_m_poly_identity`, `kummer_two_exact_dvd_m_obstruction`, `kummer_p_sq_dvd_b_of_p_dvd_m`, `kummer_b_eq_pm_p_only_3_or_5`, `not_cube_p3_exceptional_unit`, `not_fifth_power_p5_exceptional_unit`, `kummer_tier2_p3`, `kummer_tier2_p5`, `kummer_tier2_p13`, `kummer_tier2_p29`, `kummer_p17_no_tier2` |
| `formal/GaloisGroups.lean` | 3 | Root barrel importing `Basic`, `Discriminant`, and `Kummer` |
| **Total** | **742** | **30 verified theorems & lemmas** |

### Build & Verify Locally
```bash
cd formal
lake exe cache get
lake build
```

---

## Computational Discovery Benchmarks (`scripts/` & `notes/`)

Zero-dependency pure Python 3 scripts (`scripts/explore_trinomials.py`, `scripts/explore_kummer_trinomials.py`) implementing exact Swan discriminants (cross-checked against Bareiss Sylvester resultants), exact $\mathbb{Q}$-irreducibility (Berlekamp–Zassenhaus Hensel lifting), exact monogenicity (Dedekind's Index Criterion at all primes $p^2 \mid \Delta(f)$), $p$-adic Newton polygons, and Dedekind/Chebotarev Frobenius cycle-type fingerprinting.

| Sweep | Scope | Polynomials | Irreducible | Monogenic | Anomalies | Log |
| --- | --- | :---: | :---: | :---: | :---: | --- |
| Benchmark A | $n \in \{6, 8, 10\}$, $\|a\|, \|b\| \le 4$ | 768 | 600 | 407 | 0 | `notes/initial_exploration.md` |
| Frontier B | $n \in \{8, 10\}$, $\gcd(n,k) > 1$, $\|ab\| \ge 4$ | 992 | 841 | 505 | 0 | `notes/initial_exploration.md` |
| Kummer Sweep 1 | $p \in \{3, 5, 7, 11\}$, $m \le 5$, 200 primes $q$ | 216 | 215 | 35 (100% $m=1$) | 0 | `notes/kummer_collapse.md` |
| Kummer Sweep 2 | $p \in \{13, 17, 29\}$ (deg 26, 34, 58), $m=1$ | 18 | 18 | 13 | 0 | `notes/kummer_collapse.md` |

```bash
python3 scripts/explore_trinomials.py --self-test
python3 scripts/explore_kummer_trinomials.py --primes 3,5,7,11 --m-max 5 --a-max 22 --b-max 150 --num-primes 200 --only-positive-a
```

---

## Repository Structure
- `formal/` — Lean 4 / Mathlib4 formal proofs (`GaloisGroups.{Basic,Discriminant,Kummer}`)
- `scripts/` — Deterministic Python exploration & setup scripts
- `notes/` — Proof outlines (`proof_sketches.md`), empirical tables (`initial_exploration.md`, `kummer_collapse.md`), Mathlib4 audit (`mathlib_audit.md`)
- `paper/` — LaTeX manuscript, TÜBİTAK 2204-A / Regeneron ISEF report files
- `.github/workflows/ci.yml` — Automated Lean 4 build, zero-sorry/axiom verification, and Python self-test CI
