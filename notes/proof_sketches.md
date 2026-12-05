# Mathematical Proof Outlines: Lemma 1 & Main Theorem (Kummer–Cyclotomic Collapse)

This document contains rigorous proof sketches for our two core theoretical results:
1. **Lemma 1 (Support Lemma):** Exact square-discriminant criterion for even-$\gcd$ trinomials and a general $p^2 \mid b$ non-monogenicity obstruction (which forces $|b| = 1$ for monogenic alternating even-$\gcd$ trinomials).
2. **Main Theorem (Candidate 2):** Exact monogenicity characterization and Kummer–cyclotomic Galois group collapse for $f(x) = x^{2p} + ax^p + b$ with $a^2 - 4b = p^* m^2$ across all odd primes $p$.

---

## 1. Lemma 1 — Even-$\gcd$ Square Discriminants & Non-Monogenicity Obstruction

### Statement (Lemma 1A — General $p^2 \mid b$ Obstruction)
Let $f(x) = x^n + ax^k + b \in \mathbb{Z}[x]$ be monic and irreducible with $2 \le k < n$, and let $K = \mathbb{Q}(\theta)$ for a root $\theta$ of $f$. If there exists a prime $q$ such that $q^2 \mid b$, then $q \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$; in particular, $f$ is **not monogenic**.

### Proof of Lemma 1A (via Dedekind's Index Criterion, 1878)
Reduce $f(x)$ modulo $q$. Since $q^2 \mid b$, we have $b \equiv 0 \pmod q$, so
$$\bar{f}(x) \equiv x^n + \bar{a} x^k = x^k (x^{n-k} + \bar{a}) \pmod q.$$
Because $k \ge 2$, the irreducible polynomial $\bar{g}_1(x) = x \in \mathbb{F}_q[x]$ divides $\bar{f}(x)$ with multiplicity $e_1 \ge k \ge 2$. Let $\bar{f}(x) = x^{e_1} \prod_{j=2}^r \bar{g}_j(x)^{e_j}$ be the complete irreducible factorization in $\mathbb{F}_q[x]$, and choose monic lifts $g_1(x) = x$ and $g_j(x) \in \mathbb{Z}[x]$ ($j \ge 2$). Set
$$G(x) = \prod_{j=2}^r g_j(x)^{e_j} \in \mathbb{Z}[x], \qquad h(x) = \frac{f(x) - x^{e_1} G(x)}{q} \in \mathbb{Z}[x].$$
Evaluating at $x = 0$ gives
$$h(0) = \frac{f(0) - 0^{e_1} G(0)}{q} = \frac{b}{q}.$$
Since $q^2 \mid b$, we have $h(0) = b/q \equiv 0 \pmod q$, which means $x \mid \bar{h}(x)$ in $\mathbb{F}_q[x]$. Because $x$ is a repeated factor of $\bar{f}(x)$ ($e_1 \ge 2$), Dedekind's Index Criterion (Dedekind 1878) implies $q \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$. $\square$

### Corollary (Lemma 1B — Monogenic Even-$\gcd$ Alternating Trinomials)
Let $f(x) = x^n + ax^k + b \in \mathbb{Z}[x]$ be irreducible with $0 < k < n$ and $d = \gcd(n, k)$ **even**.
1. The discriminant $\Delta(f)$ is a rational square (equivalently, $\text{Gal}(f/\mathbb{Q}) \le A_n$) **if and only if** $(-1)^{n/2} b = c^2$ for some integer $c \ge 1$.
2. If $2 \mid c$ (more generally, if $c > 1$), then $f(x)$ is **never monogenic**. Consequently, every monogenic irreducible trinomial with even $\gcd(n, k)$ and $\text{Gal}(f/\mathbb{Q}) \le A_n$ must satisfy $b = (-1)^{n/2}$.

### Proof of Lemma 1B
1. By Swan's Theorem (Swan 1962, Theorem 2), letting $n_1 = n/d$ and $k_1 = k/d$,
   $$\Delta(f) = (-1)^{n(n-1)/2} b^{k-1} D_0^d, \qquad D_0 = n^{n_1} b^{n_1 - k_1} - (-1)^{n_1} (n-k)^{n_1 - k_1} k^{k_1} a^{n_1}.$$
   Since $d$ is even, both $n$ and $k$ are even; hence $n(n-1)/2 \equiv n/2 \pmod 2$, $k - 1$ is odd, and $D_0^d = (D_0^{d/2})^2 > 0$ (as $f$ is irreducible and separable, $D_0 \ne 0$). Thus
   $$\Delta(f) = \bigl((-1)^{n/2} b\bigr) \cdot \bigl(b^{(k-2)/2} D_0^{d/2}\bigr)^2,$$
   which is a rational square iff $(-1)^{n/2} b = c^2$ for some $c \in \mathbb{Z}_{>0}$.
2. Since $d$ is even and $d \mid k$, we have $k \ge 2$. If $c > 1$ (in particular, if $2 \mid c$), let $q$ be any prime dividing $c$; then $q^2 \mid c^2 = |b|$. Applying Lemma 1A at $q$ yields $q \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$, so $f$ is not monogenic. $\square$

---

## 2. Main Theorem (Candidate 2) — Kummer–Cyclotomic Galois Collapse in $x^{2p} + ax^p + b$

### Setup & Hypotheses
Let $p$ be an odd prime, and let $p^* = (-1)^{(p-1)/2} p$ be the fundamental discriminant of the unique quadratic subfield $\mathbb{Q}(\sqrt{p^*}) \subseteq \mathbb{Q}(\zeta_p)$. Consider the trinomial
$$f(x) = x^{2p} + a x^p + b \in \mathbb{Z}[x], \qquad a, b \in \mathbb{Z} \setminus \{0\},$$
satisfying the **Kummer–cyclotomic discriminant condition**:
$$a^2 - 4b = p^* m^2 \quad \text{for some integer } m \ge 1.$$
(Since $p^* \equiv 1 \pmod 4$, integer solutions exist iff $a \equiv m \pmod 2$, giving $b = (a^2 - p^* m^2)/4$.)
Let $g(y) = y^2 + ay + b$ have roots $\alpha_1, \alpha_2 = \frac{-a \pm m\sqrt{p^*}}{2} \in \mathbb{Q}(\sqrt{p^*})$, and assume $f$ is irreducible over $\mathbb{Q}$.

---

### Part (a): Exact Monogenicity Characterization (Roadmap via Swan + JKS / Dedekind)

1. **Exact Discriminant:** Applying Swan's formula with $n = 2p$, $k = p$, $d = p$, $n_1 = 2$, $k_1 = 1$:
   $$\Delta(f) = (-1)^{p(2p-1)} b^{p-1} \left(4p^2 b - p^2 a^2\right)^p = (-1)^{p+1} p^{2p} b^{p-1} (a^2 - 4b)^p = (-1)^{(p-1)/2} p^{3p} b^{p-1} m^{2p}.$$
   Notice that every prime $q$ with $q^2 \mid \Delta(f)$ must satisfy $q \in \{p\}$, $q \mid b$, or $q \mid m$.

2. **Local Index Conditions at Each Prime $q$ (Jakhar–Khanduja–Sangwan 2017 / Dedekind):**
   - **Primes $q \mid b$ ($q \ne p$):** Since $k = p \ge 3$, Lemma 1A forces $q^2 \nmid b$. Conversely, if $q \| b$ and $q \nmid a$, then $\bar{f}(x) \equiv x^p(x^p + \bar{a}) \pmod q$ where $x$ is the only repeated factor (unless $q \mid m$, handled below), and $h(0) = b/q \not\equiv 0 \pmod q$, so $x \nmid \bar{h}(x)$.
   - **Primes $q \mid m$ ($q \ne 2, p$ and $q \nmid b$):** Since $q^2 \mid p^* m^2 = a^2 - 4b$, we have $4 f(x) = (2x^p + a)^2 - p^* m^2 \equiv (2x^p + a)^2 \pmod{q^2}$. Let $a_0 \in \mathbb{Z}$ satisfy $2a_0 \equiv a \pmod{q^2}$; then $f(x) \equiv (x^p + a_0)^2 \pmod{q^2}$. In $\mathbb{F}_q[x]$, every irreducible factor $\bar{g}_i$ of $x^p + \bar{a}_0$ occurs with multiplicity $\ge 2$ in $\bar{f}$, and because $f(x) - (x^p + a_0)^2 \equiv 0 \pmod{q^2}$, we obtain $\bar{h}(x) \equiv 0 \pmod q$! Hence **every odd prime $q \mid m$ with $q \nmid pb$ divides the index $[\mathcal{O}_K : \mathbb{Z}[\theta]]$**! (Even when $q \mid b$ and $q \mid m$, then $q \mid a^2 = 4b + p^* m^2 \implies q \mid a \implies q^2 \mid 4b \implies q^2 \mid b$, so Lemma 1A still forces $q \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$!)
   - **Prime $q = 2$ (when $2 \mid m$):** Since $a \equiv m \equiv 0 \pmod 2$, write $a = 2a_1$, $m = 2m_1$. Then $b = a_1^2 - p^* m_1^2$, and $f(x) = (x^p + a_1)^2 - p^* m_1^2$.
     - If $2 \mid m_1$ (i.e. $4 \mid m$), then $f(x) \equiv (x^p + a_1)^2 \pmod 4$, so $h(x) \equiv 0 \pmod 2$ and $2 \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$.
     - If $2 \nmid m_1$ (i.e. $2 \| m$), then $p^* m_1^2 \equiv 1 \pmod 4$ (since $p^* \equiv 1 \pmod 4$ for every odd prime $p$). Thus $f(x) \equiv (x^p + a_1 + 1)^2 \pmod 2$, and lifting $G(x) = (x^p + a_1 + 1)^2$ gives
       $$f(x) - (x^p + a_1 + 1)^2 = -2(x^p + a_1) - (1 + p^* m_1^2).$$
       Since $1 + p^* m_1^2 \equiv 2 \pmod 4$, dividing by $2$ yields $h(x) \equiv -(x^p + a_1) - 1 \equiv x^p + a_1 + 1 \pmod 2$. Hence $\gcd(\bar{h}(x), x^p + a_1 + 1) = x^p + a_1 + 1 \ne 1$ in $\mathbb{F}_2[x]$, so $2 \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$!
   - **Consequence ($m = 1$ Rigidity Theorem):** Combining the cases $q \mid m$ ($q \ne 2, p$), $q = 2$, and $q = p$ (below), **every** prime $q \mid m$ divides $[\mathcal{O}_K : \mathbb{Z}[\theta]]$. Therefore, if $f(x) = x^{2p} + ax^p + b$ with $a^2 - 4b = p^* m^2$ is **monogenic**, then **necessarily $m = 1$** (so $a$ is odd and $b = (a^2 - p^*)/4$).
   - **Prime $q = p$:**
     - **Eisenstein branch ($p \mid a$):** Since $a^2 - 4b = p^* m^2$, $p \mid a \iff p \mid b$. If $p \nmid m$, then $p^2 \nmid (a^2 - 4b)$ and $p^2 \mid a^2 \implies p^2 \nmid b$, so $f$ is Eisenstein at $p$ and automatically $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$. If $p \mid m$, then $p^2 \mid a^2 - p^* m^2 = 4b \implies p^2 \mid b$, violating Lemma 1A!
     - **Non-Eisenstein branch ($p \nmid a, p \nmid b$):** Modulo $p$, $a^2 \equiv 4b \pmod p$, so $f(x) \equiv (x^2 + ax + b)^p \equiv (x + a/2)^{2p} \pmod p$. By Dedekind's criterion, $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ iff $f(r) \not\equiv 0 \pmod{p^2}$ where $r \in \mathbb{Z}$ satisfies $2r \equiv -a \pmod{p^2}$ (i.e., $r^{2p} + a r^p + b \not\equiv 0 \pmod{p^2}$).

---

### Part (b): Galois-Theoretic Proof of the Kummer–Cyclotomic Degree Drop

Let $K_0 = \mathbb{Q}(\zeta_p)$ and let $L$ be the splitting field of $f(x) = x^{2p} + ax^p + b$ over $\mathbb{Q}$.

1. **Cyclotomic Absorption of the Quadratic Subfield:**
   By classical Gauss sums (quadratic Gauss sum $\tau = \sum_{t=1}^{p-1} \left(\frac{t}{p}\right) \zeta_p^t$ satisfies $\tau^2 = (-1)^{(p-1)/2} p = p^*$), we have
   $$\mathbb{Q}(\sqrt{a^2 - 4b}) = \mathbb{Q}(\sqrt{p^*}) \subseteq K_0 = \mathbb{Q}(\zeta_p).$$
   Hence $\alpha_1, \alpha_2 \in K_0$, and the splitting field of $f(x) = (x^p - \alpha_1)(x^p - \alpha_2)$ is
   $$L = K_0(\alpha_1^{1/p}, \alpha_2^{1/p}).$$
   In contrast to a generic trinomial $x^{2p} + ax^p + b$ (where $\sqrt{a^2 - 4b} \notin K_0$ and $[K_0(\sqrt{a^2 - 4b}) : \mathbb{Q}] = 2(p-1)$), we have $[K_0 : \mathbb{Q}] = p - 1$.

2. **Kummer Theory over $K_0$:**
   Since $\text{char}(K_0) = 0$ and $\zeta_p \in K_0$, Kummer theory yields a canonical isomorphism
   $$\text{Gal}(L / K_0) \cong \Delta := \langle \alpha_1, \alpha_2 \rangle (K_0^\times)^p / (K_0^\times)^p \subseteq K_0^\times / (K_0^\times)^p.$$
   Thus $\text{Gal}(L / K_0) \cong (\mathbb{Z}/p\mathbb{Z})^r$ with $r = \dim_{\mathbb{F}_p} \Delta \in \{0, 1, 2\}$, and
   $$|\text{Gal}(f / \mathbb{Q})| = [L : \mathbb{Q}] = p^r (p - 1).$$
   Since $f$ is irreducible of degree $2p$, $2p \mid [L : \mathbb{Q}]$, which forces $r \ge 1$. Therefore:
   - **Tier-1 Collapse ($r = 2$):** $|\text{Gal}(f/\mathbb{Q})| = p^2(p-1)$ (half of the generic bound $2p^2(p-1)$), with structure $(C_p \times C_p) \rtimes C_{p-1}$.
   - **Tier-2 Double Collapse ($r = 1$):** $|\text{Gal}(f/\mathbb{Q})| = p(p-1)$ (a factor of $2p$ below the generic bound), with structure $C_p \rtimes C_{p-1} \cong \text{AGL}(1, p)$ (acting transitively on $2p$ roots!).

3. **Exact Criterion for Tier-2 Collapse ($r = 1$):**
   The group $\text{Gal}(K_0 / \mathbb{Q}) \cong \mathbb{F}_p^\times$ acts on the kernel of the surjection $\mathbb{F}_p^2 \twoheadrightarrow \Delta$, $(u, v) \mapsto \alpha_1^u \alpha_2^v \bmod (K_0^\times)^p$. Any non-square $\sigma \in \mathbb{F}_p^\times$ restricts to the nontrivial automorphism of $\mathbb{Q}(\sqrt{p^*})/\mathbb{Q}$, swapping $\alpha_1 \leftrightarrow \alpha_2$ and thus swapping $(u, v) \mapsto (v, u)$.
   Since $p$ is odd, the only 1-dimensional subspaces of $\mathbb{F}_p^2$ invariant under $(u, v) \mapsto (v, u)$ are $\langle (1, 1) \rangle$ and $\langle (1, -1) \rangle$. Therefore, $r = 1$ holds **if and only if** one of the following holds:
   - **Norm relation:** $\alpha_1 \alpha_2 = b \in (K_0^\times)^p$. Taking the norm $N_{K_0/\mathbb{Q}}$ gives $b^{p-1} \in (\mathbb{Q}^\times)^p$; since $\gcd(p-1, p) = 1$, this is equivalent to $b \in (\mathbb{Q}^\times)^p$ (i.e. $b = c^p$ in $\mathbb{Z}$).
   - **Root-ratio relation:** $\alpha_1 / \alpha_2 \in (K_0^\times)^p$. Taking the relative norm $N_{K_0 / \mathbb{Q}(\sqrt{p^*})}$ gives $(\alpha_1 / \alpha_2)^{(p-1)/2} \in (\mathbb{Q}(\sqrt{p^*})^\times)^p$; since $\gcd((p-1)/2, p) = 1$, this is equivalent to $\alpha_1 / \alpha_2 \in (\mathbb{Q}(\sqrt{p^*})^\times)^p$.

   **Remark (Monogenic Tier-2 Collapse):** Combining Part (a) (Lemma 1A: $b$ is squarefree) with Part (b), a **monogenic** trinomial in this family can satisfy the norm relation $b = c^p$ **only** if $b = \pm 1$; all other monogenic Tier-2 collapses ($|G| = p(p-1)$) MUST arise from the root-ratio relation $\alpha_1 / \alpha_2 \in (\mathbb{Q}(\sqrt{p^*})^\times)^p$! $\square$

---

## 3. References
- R. Dedekind (1878), *Über den Zusammenhang zwischen der Theorie der Ideale und der Theorie der höheren Kongruenzen*, Abh. Königl. Ges. Wiss. Göttingen 23, 1–23.
- R. G. Swan (1962), *Factorization of polynomials over finite fields*, Pacific J. Math. 12(3), 1099–1106.
- A. Jakhar, S. K. Khanduja, N. Sangwan (2017), *Characterization of primes dividing the index of a trinomial*, Int. J. Number Theory 13(10), 2505–2514.
- S. Lang (2002), *Algebra* (3rd ed.), Chapter VI, §8 (Kummer Theory).
