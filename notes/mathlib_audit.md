# Mathlib4 Audit: Galois Theory, Polynomials, Discriminants & Gaps

This document audits the current upstream Mathlib4 modules relevant to our formalization of irreducibility, discriminants, monogenicity, and Galois groups of parametric trinomials $f(x) = x^n + ax^k + b \in \mathbb{Z}[x]$.

> **Environment Note:** `elan` and `lake` are not yet installed in this workspace (see `notes/lean_setup.md` and `scripts/setup_lean.sh`). Per `AGENTS.md`, `formal/GaloisGroups/Basic.lean` will be created and verified with `lake build` as soon as the Lean 4 toolchain is installed.

---

## 1. Ready-to-Reuse Mathlib4 Modules & Theorems

### A. Galois Theory & Polynomial Galois Groups
| Module | Key Declarations | Direct Role in Our Project |
| --- | --- | --- |
| `Mathlib.FieldTheory.Galois.Basic` | `IsGalois F E`, `IsGalois.card_aut_eq_finrank`, Fundamental Theorem of Galois Theory (`intermediateFieldEquivSubgroup`) | Connecting subfields (e.g., $\mathbb{Q}(\alpha^d) \subset \mathbb{Q}(\alpha)$ when $\gcd(n,k) = d > 1$) to imprimitivity / block subgroups of $\text{Gal}(f)$. |
| `Mathlib.FieldTheory.PolynomialGaloisGroup` | `Polynomial.Gal p`, `galActionHom`, `galActionHom_injective`, `galActionHom_bijective_of_prime_degree`, `card_of_separable` | Embedding $\text{Gal}(f) \hookrightarrow S_n$ via action on roots; proving $\text{Gal}(f) \cong S_p$ for prime-degree trinomials with a transposition (complex conjugation / mod-$p$ lift). |
| `Mathlib.GroupTheory.SpecificGroups.Alternating` | `alternatingGroup`, simplicity for $n \ge 5$, generation by 3-cycles, `Equiv.Perm.sign` | Separating $\text{Gal}(f) \le A_n$ from $\text{Gal}(f) \not\le A_n$ via squareness of $\Delta(f)$. |

### B. Polynomials, Irreducibility, Separability & Resultants
| Module | Key Declarations | Direct Role in Our Project |
| --- | --- | --- |
| `Mathlib.RingTheory.Polynomial.Eisenstein.Criterion` | `Polynomial.irreducible_of_eisenstein_criterion`, `Polynomial.IsEisensteinAt` | Immediate formal irreducibility proofs for Eisenstein trinomials (e.g., $p \mid a$, $p \mid b$, $p^2 \nmid b$, such as $x^{10} \pm 5x^5 + 5$). |
| `Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral` | Integral closure / Eisenstein local ring properties | Connecting Eisenstein conditions at $p$ to $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$. |
| `Mathlib.RingTheory.Polynomial.GaussLemma` | `Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast` | Moving irreducibility cleanly between $\mathbb{Z}[x]$ and $\mathbb{Q}[x]$ for monic trinomials. |
| `Mathlib.FieldTheory.Separable` | `Polynomial.Separable`, `Polynomial.separable_iff_derivative_ne_zero`, `IsCoprime p (derivative p)` | Proving separability of $f(x) = x^n + ax^k + b$ over $\mathbb{Q}$ from $\Delta(f) \ne 0$ or $\gcd(f, f') = 1$. |
| `Mathlib.RingTheory.Polynomial.Resultant.Basic` | `Polynomial.resultant` and basic resultant identities | Foundation for formalizing $\Delta(f) = (-1)^{n(n-1)/2} \operatorname{Res}(f, f')$ and Swan's (1962) trinomial discriminant formula. |
| `Mathlib.RingTheory.Discriminant` | `Algebra.discr`, power basis discriminant formulas | Connecting field discriminant $d_K$, polynomial discriminant $\Delta(f)$, and index $[\mathcal{O}_K : \mathbb{Z}[\theta]]^2 \cdot d_K = \Delta(f)$. |

---

## 2. Missing from Mathlib4 (Our Formalization Opportunities)

These theorems are **not** currently present in core Mathlib4 as turnkey APIs, making them high-value formalization targets (both for our research theorems and potential Mathlib contributions):

1. **Swan's (1962) Trinomial Discriminant Formula:**
   $$\Delta(x^n + ax^k + b) = (-1)^{n(n-1)/2} b^{k-1} \left(n^{n_1} b^{n_1 - k_1} - (-1)^{n_1} (n-k)^{n_1 - k_1} k^{k_1} a^{n_1}\right)^d, \quad d = \gcd(n, k).$$
   - *Strategy:* Prove via `Polynomial.resultant` reduction on $f'(x) = n x^{n-1} + k a x^{k-1} = x^{k-1}(n x^{n-k} + k a)$.
   - *Immediate corollary (high impact, clean Lean proof):* When $d = \gcd(n, k)$ is even, $\Delta(f)$ is a rational square $\iff (-1)^{n/2} b$ is a square!

2. **$p$-adic Newton Polygons & Dumas's Irreducibility Criterion:**
   - Core Mathlib4 does not currently include a `NewtonPolygon` module.
   - *Strategy:* For trinomials, the Newton polygon has at most 2 segments (3 vertices $(0, v_p(b)), (k, v_p(a)), (n, 0)$), so we can formalize a specialized **trinomial pure-slope irreducibility lemma** before attempting general $n$-point convex hulls.

3. **Dedekind's Theorem (Mod-$p$ Cycle Types in `Polynomial.Gal f`):**
   - Lifting the degrees of irreducible factors of $f \bmod p$ (for unramified $p \nmid \Delta(f)$) to cycle types of a Frobenius element in `Polynomial.Gal f`.

4. **Jordan's Theorem on Primitive Permutation Groups:**
   - Not yet in `Mathlib.GroupTheory.Perm`: a primitive subgroup $G \le S_n$ containing a $p$-cycle ($p$ prime, $p \le n - 3$) contains $A_n$.

5. **Dedekind's Index Criterion & Jakhar–Khanduja–Sangwan (2017) Monogenicity Criterion:**
   - Characterizing $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ for monic irreducible trinomials.

---

## 3. Planned Starter Module (`formal/GaloisGroups/Basic.lean`)

Once `scripts/setup_lean.sh` has been executed and `lake build` succeeds in `formal/`, the first module `formal/GaloisGroups/Basic.lean` will define and verify (with zero `sorry`s):

- `def trinomial (n k : ℕ) (a b : ℤ) : Polynomial ℤ := X ^ n + C a * X ^ k + C b`
- `lemma trinomial_monic (hkn : k < n) : (trinomial n k a b).Monic`
- `lemma trinomial_natDegree (hkn : k < n) : (trinomial n k a b).natDegree = n`
- `lemma trinomial_derivative (n k : ℕ) (a b : ℤ) : derivative (trinomial n k a b) = C (n : ℤ) * X ^ (n - 1) + C ((k : ℤ) * a) * X ^ (k - 1)` (for $1 \le k < n$)
- `lemma trinomial_irreducible_eisenstein` (wrapper around `Polynomial.irreducible_of_eisenstein_criterion` for $p \mid a$, $p \mid b$, $p^2 \nmid b$).
