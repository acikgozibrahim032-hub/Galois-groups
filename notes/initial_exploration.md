# Initial Computational Exploration: Parametric Trinomials $f(x) = x^n + ax^k + b$

> **Rigor Notice:** All computational patterns and Galois-group signatures below are **Empirical Observations** or **Conjectures** unless explicitly linked to a cited theorem (e.g., Swan 1962, Dedekind 1878, Jordan 1873, Jakhar–Khanduja–Sangwan 2017).

---

## 1. Environment & Engine Audit

| Tool / Engine | Status | Notes |
| --- | --- | --- |
| `sage` (SageMath) | Not installed | See Section 5 for SageMath / PARI-GP `galois_group()` / `polgalois` cross-verification commands. |
| `gp` (PARI/GP) | Not installed | PowerShell `gp` resolves to built-in `Get-ItemProperty` alias. |
| `python` / `python3` | Installed (`Python 3.15.2`) | `sympy`, `cypari2`, `numpy`, `gmpy2` not installed in system Python. |
| `scripts/explore_trinomials.py` | Active (pure Python 3 stdlib) | Zero external dependencies; exact Swan discriminant (cross-checked against Bareiss Sylvester resultant), exact $\mathbb{Q}$-irreducibility (Berlekamp–Zassenhaus Hensel lifting + Landau–Mignotte bound), exact monogenicity (Dedekind's Index Criterion at all primes $p^2 \mid \Delta(f)$), $p$-adic Newton polygons, and Dedekind/Jordan Galois fingerprinting. |

### Self-Test Verification
```bash
python scripts/explore_trinomials.py --self-test
```
Passed: Swan's discriminant formula matched the exact Sylvester resultant on all 9 test cases, and known irreducibility/monogenicity/Galois benchmarks (`x^4+4x^2+4`, $\Phi_{12}(x) = x^4-x^2+1$, Selmer $x^5-x-1$, $x^4+x^2+1$, Eisenstein $x^6+2x^3+2$) all verified.

---

## 2. Benchmark Sweep A: Degrees $n \in \{6, 8, 10\}$, Small Box ($a, b \in [-4, 4] \setminus \{0\}$, $1 \le k \le n/2$)

**Reproducibility command:**
```bash
python scripts/explore_trinomials.py --degrees 6,8,10 --symmetry --a-range -4 4 --b-range -4 4 --num-primes 50 --output notes/benchmark_n6_8_10.csv
```
**Raw data:** `notes/benchmark_n6_8_10.csv` (768 polynomials total: 600 irreducible, 407 monogenic, 58 square-discriminant).

| $(n, k)$ | $\gcd(n, k)$ | Total | Irreducible | Monogenic | Monogenic & $\Delta$ squarefree | Monogenic & $\Delta = \square$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(6, 1)$ | 1 | 64 | 52 | 40 | 14 | 0 |
| $(6, 2)$ | 2 | 64 | 51 | 34 | 0 | 5 |
| $(6, 3)$ | 3 | 64 | 48 | 36 | 0 | 0 |
| $(8, 1)$ | 1 | 64 | 50 | 38 | 20 | 0 |
| $(8, 2)$ | 2 | 64 | 51 | 32 | 0 | 6 |
| $(8, 3)$ | 1 | 64 | 50 | 34 | 6 | 0 |
| $(8, 4)$ | 4 | 64 | 47 | 30 | 0 | 4 |
| $(10, 1)$ | 1 | 64 | 52 | 38 | 16 | 0 |
| $(10, 2)$ | 2 | 64 | 50 | 28 | 0 | 4 |
| $(10, 3)$ | 1 | 64 | 52 | 36 | 8 | 0 |
| $(10, 4)$ | 2 | 64 | 49 | 31 | 0 | 5 |
| $(10, 5)$ | 5 | 64 | 48 | 30 | 0 | 0 |

---

## 3. Frontier Sweep B: Degrees $n \in \{8, 10\}$, $\gcd(n, k) > 1$, $|ab| \ge 4$, $a, b \in [-6, 6] \setminus \{0\}$

**Reproducibility command:**
```bash
python scripts/explore_trinomials.py --degrees 8,10 --only-gcd-gt-1 --a-range -6 6 --b-range -6 6 --min-ab 4 --num-primes 50 --output notes/frontier_gcd_ab4.csv
```
**Raw data:** `notes/frontier_gcd_ab4.csv` (992 polynomials total: 841 irreducible, 505 monogenic, 104 square-discriminant).

| $(n, k)$ | $\gcd(n, k)$ | Total | Irreducible | Monogenic | Monogenic & $\Delta$ squarefree | Monogenic & $\Delta = \square$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(8, 2)$ | 2 | 124 | 105 | 60 | 0 | 4 |
| $(8, 4)$ | 4 | 124 | 100 | 62 | 0 | 3 |
| $(8, 6)$ | 2 | 124 | 109 | 70 | 0 | 4 |
| $(10, 2)$ | 2 | 124 | 104 | 60 | 0 | 4 |
| $(10, 4)$ | 2 | 124 | 103 | 60 | 0 | 4 |
| $(10, 5)$ | 5 | 124 | 102 | 68 | 0 | 0 |
| $(10, 6)$ | 2 | 124 | 109 | 67 | 0 | 4 |
| $(10, 8)$ | 2 | 124 | 109 | 58 | 0 | 4 |

---

## 4. Exceptional Cases, Empirical Observations & Candidate Conjectures

### Empirical Observation 1 — Squarefree Discriminants Vanish Completely for $\gcd(n, k) > 1$, Yet Monogenicity Remains High (~60%)
- Across all $1,760$ scanned polynomials, **0** irreducible trinomials with $d = \gcd(n, k) > 1$ had a squarefree discriminant, whereas **505 / 841 (60.0%)** in Frontier Sweep B were still monogenic ($\mathbb{Z}[\theta] = \mathcal{O}_K$).
- **Algebraic explanation (from Swan 1962, Theorem 2):**
  $$\Delta(x^n + ax^k + b) = (-1)^{n(n-1)/2} b^{k-1} D_0^d, \quad D_0 = n^{n_1} b^{n_1 - k_1} - (-1)^{n_1} (n-k)^{n_1 - k_1} k^{k_1} a^{n_1},$$
  where $d = \gcd(n, k)$, $n_1 = n/d$, $k_1 = k/d$. Whenever $d \ge 2$ and $|D_0| > 1$, $D_0^d$ forces $p^2 \mid \Delta(f)$ for every prime $p \mid D_0$. Consequently, squarefree-discriminant heuristics cannot detect monogenicity in the $d > 1$ regime; Dedekind's Index Criterion / Jakhar–Khanduja–Sangwan (2017) is essential.

### Empirical Observation 2 — Exact Mechanism for Square Discriminants ($\text{Gal}(f) \le A_n$) in Even-$\gcd$ Trinomials
- In both sweeps, **every** monogenic square-discriminant trinomial occurred when $d = \gcd(n, k)$ was **even**, and specifically with $b = (-1)^{n/2}$ (i.e., $b = -1$ for $n = 6, 10$; $b = +1$ for $n = 8$).
- **Algebraic explanation:** When $d$ is even, both $n$ and $k$ are even, so $D_0^d = (D_0^{d/2})^2$ is a square, $k - 1$ is odd, and $(-1)^{n(n-1)/2} = (-1)^{n/2}$. Hence $\Delta(f)$ is a rational square **if and only if** $(-1)^{n/2} b = c^2$ for some $c \in \mathbb{Z}_{>0}$.
- **Empirical Observation on $c > 1$:** In our range ($|b| \le 6$), $b = (-1)^{n/2} \cdot 2^2 = \pm 4$ yielded square discriminants, yet **none** of the $b = \pm 4$ cases in Sweep A/B were monogenic. (This warrants checking whether $2 \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ always holds when $b = \pm 4$ and $2 \mid d$, or whether odd $c \ge 3$ such as $b = \pm 9$ produces infinite monogenic $A_n$-subgroups with $|ab| \ge 9$.)

### Empirical Observation 3 — Notable Low-Cycle-Type Monogenic Exceptional Polynomials
The following irreducible monogenic trinomials exhibited strikingly few Dedekind cycle types over the first 50 unramified primes (indicating small proper transitive subgroups of $S_d \wr S_{n/d}$):

| Polynomial $f(x)$ | $\gcd(n,k)$ | $|ab|$ | $\Delta = \square$ | Observed Cycle-Type Signature (50 primes) | Empirical Galois Hypothesis |
| --- | :---: | :---: | :---: | --- | --- |
| $x^6 - 3x^2 - 1$ | 2 | 3 | Yes | `[3,3]:34; [2,2,1,1]:12; [1^6]:4` | Candidate $A_4 \le (S_2 \wr S_3) \cap A_6$ (order 12) |
| $x^8 - x^4 + 1 = \Phi_{24}(x)$ | 4 | 1 | Yes | `[2,2,2,2]:47; [1^8]:3` | $C_2^3 \cong (\mathbb{Z}/24\mathbb{Z})^\times$ (order 8, cyclotomic) |
| $x^8 + 3x^4 + 1$ | 4 | 3 | Yes | `[2,2,2,2]:32; [4,4]:14; [1^8]:4` | Candidate $C_4 \times C_2$ or $D_4$ (order 8) |
| $x^8 \pm 4x^4 + 1$, $x^8 - 5x^4 + 1$ | 4 | 4, 5 | Yes | `[2^4], [4,4], [2,2,1^4], [1^8]` | Candidate order-16 subgroup of $(S_4 \wr S_2) \cap A_8$ |
| $x^{10} \pm 5x^5 + 5$ | 5 | 25 | No | `[4,4,2]:28; [2^4,1^2]:11; [5,5]:9; [5,1^5]:2` | Candidate solvable Kummer collapse ($\mathbb{Q}(\sqrt{5}) \subset \mathbb{Q}(\zeta_5)$, order 20 or 40) |

### Candidate Conjectures to Test Next
1. **Conjecture 1 (Monogenic $b = (-1)^{n/2} c^2$ Imprimitive $A_n$ Family):** For even $d = \gcd(n, k)$ and $b = (-1)^{n/2} c^2$, characterize the exact congruence conditions on $(a, c)$ under which $f(x) = x^n + ax^k + b$ is monogenic (especially whether $2 \mid c$ is obstructed at $p = 2$, while odd squarefree $c$ yields infinite monogenic families with $\text{Gal}(f) \le (S_d \wr S_{n/d}) \cap A_n$).
2. **Conjecture 2 (Kummer-Cyclotomic Collapse in $x^{2p} + a x^p + b$):** For odd prime $p$, when $a^2 - 4b = p \cdot m^2$ (or $(-1)^{(p-1)/2} p \cdot m^2$), the quadratic subfield $\mathbb{Q}(\sqrt{a^2 - 4b})$ embeds in $\mathbb{Q}(\zeta_p)$, collapsing $\text{Gal}(x^{2p} + ax^p + b)$ from the generic wreath product $C_p \rtimes C_{p-1} \wr C_2$ down to a solvable group of order dividing $2p(p-1)$ (seen empirically at $x^{10} \pm 5x^5 + 5$, where $a^2 - 4b = 5$).

---

## 5. How to Cross-Verify Exact `TransitiveGroup` IDs in SageMath / PARI-GP

When SageMath or PARI/GP is installed (e.g., via WSL Ubuntu `sudo apt install sagemath pari-gp`), run the following snippet against any CSV output from `scripts/explore_trinomials.py` to obtain exact `TransitiveGroup` IDs (`nTm`):

```python
# Run with: sage -python verify_galois_sage.py
import csv
from sage.all import PolynomialRing, QQ

R = PolynomialRing(QQ, "x")
x = R.gen()

with open("notes/frontier_gcd_ab4.csv") as fh:
    for row in csv.DictReader(fh):
        if row["monogenic"] != "True":
            continue
        n, k, a, b = int(row["n"]), int(row["k"]), int(row["a"]), int(row["b"])
        f = x**n + a * x**k + b
        G = f.galois_group(pari_group=True)  # uses PARI polgalois for n <= 11
        print(f"x^{n} + ({a})x^{k} + ({b}) -> {G.label()} (order {G.order()})")
```

---

## 6. References
- R. Dedekind (1878), *Über den Zusammenhang zwischen der Theorie der Ideale und der Theorie der höheren Kongruenzen*, Abh. Königl. Ges. Wiss. Göttingen 23, 1–23.
- C. Jordan (1873), *Sur la limite de transitivité des groupes non alternés*, Bull. Soc. Math. France 1, 40–71.
- R. G. Swan (1962), *Factorization of polynomials over finite fields*, Pacific J. Math. 12(3), 1099–1106 (Theorem 2: exact discriminant of trinomials).
- A. Jakhar, S. K. Khanduja, N. Sangwan (2017), *Characterization of primes dividing the index of a trinomial*, Int. J. Number Theory 13(10), 2505–2514.
- L. Jones (2021), *Infinite families of reciprocal monogenic polynomials and their Galois groups*, New York J. Math. 27, 1465–1493.
