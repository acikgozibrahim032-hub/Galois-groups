#!/usr/bin/env python3
"""
explore_trinomials.py — Deterministic Computational Discovery Toolkit for Parametric Trinomials

Investigates irreducibility over Q, exact discriminants (Swan's formula),
rational-square discriminant detection, monogenicity via Dedekind's index
criterion (equivalent to Jakhar-Khanduja-Sangwan for trinomials), p-adic Newton
polygon slopes, and Dedekind/Jordan Galois group fingerprinting for trinomials:

    f(x) = x^n + a * x^k + b  in Z[x]   (0 < k < n, a != 0, b != 0)

Runs with zero external dependencies (pure Python 3 standard library). If SymPy
is installed, it can optionally cross-check irreducibility. For exact
TransitiveGroup IDs in degrees n <= 12, see the SageMath / PARI-GP verification
commands in notes/initial_exploration.md.

Usage examples:
    python scripts/explore_trinomials.py --self-test
    python scripts/explore_trinomials.py --degrees 6,8,10 --a-range -6 6 --b-range -6 6 --output notes/sweep.csv
    python scripts/explore_trinomials.py --degrees 8 --k-values 2,4 --a-range -10 10 --b-range -10 10 --only-monogenic
"""

from __future__ import annotations

import argparse
import csv
import itertools
import math
import random
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

try:
    import sympy  # type: ignore
    HAS_SYMPY = True
except ImportError:
    HAS_SYMPY = False


# =============================================================================
# 1. Integer & Number-Theoretic Primitives
# =============================================================================

def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin primality test (exact for n < 3.3e24)."""
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small_primes:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def first_primes(count: int) -> List[int]:
    """Return the first `count` prime numbers deterministically."""
    primes: List[int] = []
    cand = 2
    while len(primes) < count:
        if is_prime(cand):
            primes.append(cand)
        cand += 1 if cand == 2 else 2
    return primes


SMALL_PRIMES_500 = first_primes(500)


def pollard_rho(n: int) -> int:
    """Deterministic Pollard's rho factorization helper."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 50):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    # Fallback deterministic trial division
    f = 5
    while f * f <= n:
        if n % f == 0:
            return f
        f += 2
    return n


def factorize_int(n: int) -> Dict[int, int]:
    """Return prime factorization of |n| as {prime: exponent}. Returns {} for |n| <= 1."""
    n = abs(n)
    if n <= 1:
        return {}
    factors: Dict[int, int] = {}
    for p in SMALL_PRIMES_500:
        if p * p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors[p] = e
    if n == 1:
        return factors

    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
            continue
        d = pollard_rho(m)
        stack.append(d)
        stack.append(m // d)
    return dict(sorted(factors.items()))


def is_perfect_square(n: int) -> bool:
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def v_p(n: int, p: int) -> int:
    """p-adic valuation of integer n (returns -1 to represent +infinity when n == 0)."""
    if n == 0:
        return -1
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


# =============================================================================
# 2. Polynomial Arithmetic over Z and F_p (lowest-degree-first representation)
# =============================================================================

def poly_trim(a: List[int]) -> List[int]:
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_mod_p(a: Sequence[int], p: int) -> List[int]:
    return poly_trim([c % p for c in a])


def poly_deg(a: Sequence[int]) -> int:
    if len(a) == 1 and a[0] == 0:
        return -1
    return len(a) - 1


def poly_add_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(res)


def poly_sub_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(res)


def poly_mul_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res)


def poly_mul_z(a: Sequence[int], b: Sequence[int]) -> List[int]:
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return poly_trim(res)


def poly_divmod_mod(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[List[int], List[int]]:
    a = poly_mod_p(a, p)
    b = poly_mod_p(b, p)
    db = poly_deg(b)
    if db < 0:
        raise ZeroDivisionError("Polynomial division by zero mod p")
    da = poly_deg(a)
    if da < db:
        return [0], a
    inv_lc = pow(b[-1], -1, p)
    q = [0] * (da - db + 1)
    r = list(a)
    for shift in range(da - db, -1, -1):
        coeff = (r[shift + db] * inv_lc) % p
        q[shift] = coeff
        if coeff != 0:
            for j in range(db + 1):
                r[shift + j] = (r[shift + j] - coeff * b[j]) % p
    return poly_trim(q), poly_trim(r)


def poly_divmod_monic_z(a: Sequence[int], b: Sequence[int]) -> Tuple[List[int], List[int]]:
    """Exact polynomial division in Z[x] assuming b is monic."""
    assert b[-1] == 1
    a = poly_trim(list(a))
    db = poly_deg(b)
    da = poly_deg(a)
    if da < db:
        return [0], a
    q = [0] * (da - db + 1)
    r = list(a)
    for shift in range(da - db, -1, -1):
        coeff = r[shift + db]
        q[shift] = coeff
        if coeff != 0:
            for j in range(db + 1):
                r[shift + j] -= coeff * b[j]
    return poly_trim(q), poly_trim(r)


def poly_make_monic_mod(a: Sequence[int], p: int) -> List[int]:
    a = poly_mod_p(a, p)
    if poly_deg(a) < 0:
        return [0]
    inv = pow(a[-1], -1, p)
    return [(c * inv) % p for c in a]


def poly_gcd_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    a = poly_mod_p(a, p)
    b = poly_mod_p(b, p)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod_mod(a, b, p)
        a, b = b, r
    return poly_make_monic_mod(a, p)


def poly_xgcd_mod(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[List[int], List[int], List[int]]:
    """Extended GCD in F_p[x]: returns (g, s, t) with g monic and s*a + t*b = g."""
    r0, r1 = poly_mod_p(a, p), poly_mod_p(b, p)
    s0, s1 = [1], [0]
    t0, t1 = [0], [1]
    while not (len(r1) == 1 and r1[0] == 0):
        q, r2 = poly_divmod_mod(r0, r1, p)
        s2 = poly_sub_mod(s0, poly_mul_mod(q, s1, p), p)
        t2 = poly_sub_mod(t0, poly_mul_mod(q, t1, p), p)
        r0, r1 = r1, r2
        s0, s1 = s1, s2
        t0, t1 = t1, t2
    if poly_deg(r0) >= 0:
        inv = pow(r0[-1], -1, p)
        r0 = [(c * inv) % p for c in r0]
        s0 = [(c * inv) % p for c in s0]
        t0 = [(c * inv) % p for c in t0]
    return r0, s0, t0


def poly_deriv_mod(a: Sequence[int], p: int) -> List[int]:
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))])


def poly_powmod(base: Sequence[int], exp: int, mod_poly: Sequence[int], p: int) -> List[int]:
    res = [1]
    cur = poly_divmod_mod(base, mod_poly, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_divmod_mod(poly_mul_mod(res, cur, p), mod_poly, p)[1]
        cur = poly_divmod_mod(poly_mul_mod(cur, cur, p), mod_poly, p)[1]
        e >>= 1
    return res


# =============================================================================
# 3. Factorization in F_p[x] (Yun's Squarefree + DDF + Cantor-Zassenhaus EDF)
# =============================================================================

def poly_squarefree_mod(f: Sequence[int], p: int) -> List[Tuple[List[int], int]]:
    """Squarefree factorization of monic f in F_p[x]. Returns list of (g_i, mult)."""
    f = poly_make_monic_mod(f, p)
    if poly_deg(f) <= 0:
        return []
    df = poly_deriv_mod(f, p)
    c = poly_gcd_mod(f, df, p)
    w, _ = poly_divmod_mod(f, c, p)
    result: List[Tuple[List[int], int]] = []
    i = 1
    while poly_deg(w) > 0:
        y = poly_gcd_mod(w, c, p)
        z, _ = poly_divmod_mod(w, y, p)
        if poly_deg(z) > 0:
            result.append((poly_make_monic_mod(z, p), i))
        w = y
        c, _ = poly_divmod_mod(c, y, p)
        i += 1
    if poly_deg(c) > 0:
        # c is a p-th power in F_p[x]
        root = [c[j] for j in range(0, len(c), p)]
        for g, m in poly_squarefree_mod(root, p):
            result.append((g, m * p))
    return result


def poly_ddf_mod(f: Sequence[int], p: int) -> List[Tuple[List[int], int]]:
    """Distinct-degree factorization of monic squarefree f in F_p[x]."""
    f = poly_make_monic_mod(f, p)
    res: List[Tuple[List[int], int]] = []
    h = [0, 1]  # x
    d = 1
    cur = list(f)
    while poly_deg(cur) >= 2 * d:
        h = poly_powmod(h, p, cur, p)
        g = poly_gcd_mod(poly_sub_mod(h, [0, 1], p), cur, p)
        if poly_deg(g) > 0:
            res.append((g, d))
            cur, _ = poly_divmod_mod(cur, g, p)
            cur = poly_make_monic_mod(cur, p)
            h = poly_divmod_mod(h, cur, p)[1]
        d += 1
    if poly_deg(cur) > 0:
        res.append((cur, poly_deg(cur)))
    return res


def poly_edf_mod(f: Sequence[int], d: int, p: int) -> List[List[int]]:
    """Equal-degree factorization of monic squarefree f (product of degree-d irreducibles) in F_p[x]."""
    f = poly_make_monic_mod(f, p)
    deg = poly_deg(f)
    if deg == d:
        return [f]
    rng = random.Random(1000003 * p + 9176 * d + deg)
    factors: List[List[int]] = [f]
    out: List[List[int]] = []
    while factors:
        cur = factors.pop()
        if poly_deg(cur) == d:
            out.append(cur)
            continue
        while True:
            a = poly_trim([rng.randrange(p) for _ in range(poly_deg(cur))])
            if poly_deg(a) <= 0:
                continue
            g = poly_gcd_mod(a, cur, p)
            if 0 < poly_deg(g) < poly_deg(cur):
                factors.append(g)
                q, _ = poly_divmod_mod(cur, g, p)
                factors.append(poly_make_monic_mod(q, p))
                break
            if p == 2:
                # Trace map T(a) = a + a^2 + a^4 + ... + a^(2^(d-1)) mod cur
                b = list(a)
                t = list(a)
                for _ in range(d - 1):
                    t = poly_divmod_mod(poly_mul_mod(t, t, 2), cur, 2)[1]
                    b = poly_add_mod(b, t, 2)
                g = poly_gcd_mod(b, cur, 2)
            else:
                exp = (pow(p, d) - 1) // 2
                b = poly_sub_mod(poly_powmod(a, exp, cur, p), [1], p)
                g = poly_gcd_mod(b, cur, p)
            if 0 < poly_deg(g) < poly_deg(cur):
                factors.append(g)
                q, _ = poly_divmod_mod(cur, g, p)
                factors.append(poly_make_monic_mod(q, p))
                break
    return sorted(out)


def factor_mod_p(f: Sequence[int], p: int) -> List[Tuple[List[int], int]]:
    """Complete factorization of monic f in F_p[x] as [(irreducible_monic, mult), ...]."""
    sqf = poly_squarefree_mod(f, p)
    out: List[Tuple[List[int], int]] = []
    for g, mult in sqf:
        for h, d in poly_ddf_mod(g, p):
            for irr in poly_edf_mod(h, d, p):
                out.append((irr, mult))
    return sorted(out, key=lambda x: (poly_deg(x[0]), x[0]))


def ddf_degree_pattern(f: Sequence[int], p: int) -> Optional[Tuple[int, ...]]:
    """
    Fast degree multiset of irreducible factors of f mod p (for unramified p).
    Returns None if f mod p is not squarefree.
    """
    fm = poly_make_monic_mod(f, p)
    df = poly_deriv_mod(fm, p)
    if poly_deg(poly_gcd_mod(fm, df, p)) > 0:
        return None
    degs: List[int] = []
    for g, d in poly_ddf_mod(fm, p):
        count = poly_deg(g) // d
        degs.extend([d] * count)
    degs.sort(reverse=True)
    return tuple(degs)


# =============================================================================
# 4. Exact Irreducibility over Q (Fast Filters + Berlekamp-Zassenhaus Hensel Lift)
# =============================================================================

def eval_poly_z(f: Sequence[int], x: int) -> int:
    val = 0
    for c in reversed(f):
        val = val * x + c
    return val


def has_rational_root_monic(f: Sequence[int]) -> bool:
    """Exact rational root check for monic f in Z[x]."""
    b = abs(f[0])
    if b == 0:
        return True
    fac = factorize_int(b)
    divs = [1]
    for p, e in fac.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    for d in divs:
        if eval_poly_z(f, d) == 0 or eval_poly_z(f, -d) == 0:
            return True
    return False


def possible_subset_degrees(pattern: Tuple[int, ...], max_deg: int) -> Set[int]:
    """All achievable factor degrees in {1, ..., max_deg} from a mod-p degree multiset."""
    reachable = {0}
    for d in pattern:
        reachable = reachable | {r + d for r in reachable if r + d <= max_deg}
    reachable.discard(0)
    return reachable


def hensel_lift_two(
    f: Sequence[int],
    g0: Sequence[int],
    h0: Sequence[int],
    p: int,
    target_mod: int,
) -> Tuple[List[int], List[int]]:
    """Quadratic Hensel lift of monic f = g0 * h0 (mod p) to (mod p^(2^k) >= target_mod)."""
    _, s, t = poly_xgcd_mod(g0, h0, p)
    g = list(g0)
    h = list(h0)
    mod = p
    while mod < target_mod:
        mod2 = mod * mod
        # Lift g, h
        gh = poly_mul_z(g, h)
        e = [((f[i] if i < len(f) else 0) - (gh[i] if i < len(gh) else 0)) % mod2 for i in range(max(len(f), len(gh)))]
        e = poly_trim(e)
        # Compute q, r = divmod(s * e, h) mod mod2 (h is monic!)
        se = poly_mul_mod(s, e, mod2)
        q, r = poly_divmod_mod_monic(se, h, mod2)
        g = poly_add_mod(g, poly_add_mod(poly_mul_mod(t, e, mod2), poly_mul_mod(q, g, mod2), mod2), mod2)
        h = poly_add_mod(h, r, mod2)
        # Lift Bezout cofactors s, t
        b = poly_sub_mod(poly_add_mod(poly_mul_mod(s, g, mod2), poly_mul_mod(t, h, mod2), mod2), [1], mod2)
        sb = poly_mul_mod(s, b, mod2)
        c, d = poly_divmod_mod_monic(sb, h, mod2)
        s = poly_sub_mod(s, d, mod2)
        t = poly_sub_mod(t, poly_add_mod(poly_mul_mod(t, b, mod2), poly_mul_mod(c, g, mod2), mod2), mod2)
        mod = mod2
    return g, h


def poly_divmod_mod_monic(a: Sequence[int], b: Sequence[int], mod: int) -> Tuple[List[int], List[int]]:
    """Polynomial division by a monic polynomial b modulo an arbitrary modulus `mod`."""
    a = poly_trim([c % mod for c in a])
    db = poly_deg(b)
    da = poly_deg(a)
    if da < db:
        return [0], a
    q = [0] * (da - db + 1)
    r = list(a)
    for shift in range(da - db, -1, -1):
        coeff = r[shift + db] % mod
        q[shift] = coeff
        if coeff != 0:
            for j in range(db + 1):
                r[shift + j] = (r[shift + j] - coeff * b[j]) % mod
    return poly_trim(q), poly_trim(r)


def hensel_lift_list(f: Sequence[int], factors_p: List[List[int]], p: int, target_mod: int) -> Tuple[List[List[int]], int]:
    """Recursively Hensel-lift a list of pairwise coprime monic factors mod p to modulus >= target_mod."""
    if len(factors_p) == 1:
        mod = p
        while mod < target_mod:
            mod *= mod
        return [poly_trim([c % mod for c in f])], mod
    mid = len(factors_p) // 2
    left_p = [1]
    for fp in factors_p[:mid]:
        left_p = poly_mul_mod(left_p, fp, p)
    right_p = [1]
    for fp in factors_p[mid:]:
        right_p = poly_mul_mod(right_p, fp, p)
    g, h = hensel_lift_two(f, left_p, right_p, p, target_mod)
    left_lifted, mod_l = hensel_lift_list(g, factors_p[:mid], p, target_mod)
    right_lifted, _ = hensel_lift_list(h, factors_p[mid:], p, target_mod)
    return left_lifted + right_lifted, mod_l


def is_irreducible_over_q(f: Sequence[int], disc: int, observed_patterns: List[Tuple[int, ...]]) -> bool:
    """Exact irreducibility test over Q for monic f in Z[x]."""
    n = poly_deg(f)
    if n <= 1:
        return n == 1
    if disc == 0:
        return False
    if has_rational_root_monic(f):
        return False

    # Fast mod-p degree-set intersection check
    half = n // 2
    possible: Set[int] = set(range(1, half + 1))
    for pat in observed_patterns:
        if len(pat) == 1:
            return True
        possible &= possible_subset_degrees(pat, half)
        if not possible:
            return True

    # SymPy cross-check if installed
    if HAS_SYMPY:
        x = sympy.Symbol("x")
        expr = sum(c * x**i for i, c in enumerate(f))
        return bool(sympy.Poly(expr, x, domain="ZZ").is_irreducible)

    # Exact Berlekamp-Zassenhaus fallback
    # Choose an unramified prime with the fewest irreducible factors
    best_p = None
    best_factors: Optional[List[List[int]]] = None
    for p in SMALL_PRIMES_500[:60]:
        if disc % p == 0:
            continue
        facs = [g for g, _ in factor_mod_p(f, p)]
        if len(facs) == 1:
            return True
        if best_factors is None or len(facs) < len(best_factors):
            best_p = p
            best_factors = facs
            if len(best_factors) <= 3:
                break
    assert best_p is not None and best_factors is not None

    # Landau-Mignotte bound for factor coefficients
    norm2 = math.isqrt(sum(c * c for c in f)) + 1
    bound = 2 * math.comb(n // 2, n // 4) * norm2 + 1
    lifted, mod = hensel_lift_list(f, best_factors, best_p, bound)
    half_mod = mod // 2

    def sym_mod(poly: Sequence[int]) -> List[int]:
        return poly_trim([c - mod if c > half_mod else c for c in poly])

    r = len(lifted)
    for s in range(1, r // 2 + 1):
        for combo in itertools.combinations(range(r), s):
            deg_sum = sum(poly_deg(lifted[idx]) for idx in combo)
            if deg_sum not in possible:
                continue
            cand = [1]
            for idx in combo:
                cand = poly_mul_mod(cand, lifted[idx], mod)
            cand_z = sym_mod(cand)
            if poly_deg(cand_z) != deg_sum or cand_z[-1] != 1:
                continue
            _, rem = poly_divmod_monic_z(f, cand_z)
            if len(rem) == 1 and rem[0] == 0:
                return False
    return True


# =============================================================================
# 5. Trinomial Invariants: Discriminant, Newton Polygons, Monogenicity, Galois
# =============================================================================

def trinomial_coeffs(n: int, k: int, a: int, b: int) -> List[int]:
    """Return lowest-degree-first coefficient list for x^n + a*x^k + b."""
    assert 0 < k < n
    c = [0] * (n + 1)
    c[0] = b
    c[k] = a
    c[n] = 1
    return c


def trinomial_discriminant_swan(n: int, k: int, a: int, b: int) -> int:
    """
    Exact discriminant of f(x) = x^n + a*x^k + b via Swan (1962), Theorem 2:
        d = gcd(n, k), n1 = n/d, k1 = k/d
        Delta(f) = (-1)^(n(n-1)/2) * b^(k-1) * (n^n1 * b^(n1-k1) - (-1)^n1 * (n-k)^(n1-k1) * k^k1 * a^n1)^d
    """
    d = math.gcd(n, k)
    n1 = n // d
    k1 = k // d
    sign = -1 if ((n * (n - 1) // 2) % 2 == 1) else 1
    sign_n1 = -1 if (n1 % 2 == 1) else 1
    inner = (n ** n1) * (b ** (n1 - k1)) - sign_n1 * ((n - k) ** (n1 - k1)) * (k ** k1) * (a ** n1)
    return sign * (b ** (k - 1)) * (inner ** d)


def sylvester_discriminant_exact(f: Sequence[int]) -> int:
    """Exact discriminant via Bareiss determinant of Sylvester matrix of (f, f') for self-testing."""
    n = poly_deg(f)
    df = [i * f[i] for i in range(1, n + 1)]
    # Sylvester matrix of size (2n - 1) x (2n - 1)
    size = 2 * n - 1
    mat = [[0] * size for _ in range(size)]
    f_rev = list(reversed(f))
    df_rev = list(reversed(df))
    for i in range(n - 1):
        for j, val in enumerate(f_rev):
            mat[i][i + j] = val
    for i in range(n):
        for j, val in enumerate(df_rev):
            mat[n - 1 + i][i + j] = val

    # Bareiss exact integer determinant
    prev_pivot = 1
    sign = 1
    for k in range(size - 1):
        if mat[k][k] == 0:
            swap_row = None
            for r in range(k + 1, size):
                if mat[r][k] != 0:
                    swap_row = r
                    break
            if swap_row is None:
                return 0
            mat[k], mat[swap_row] = mat[swap_row], mat[k]
            sign = -sign
        pivot = mat[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                mat[i][j] = (mat[i][j] * pivot - mat[i][k] * mat[k][j]) // prev_pivot
        prev_pivot = pivot
    res = sign * mat[size - 1][size - 1]
    disc_sign = -1 if ((n * (n - 1) // 2) % 2 == 1) else 1
    return disc_sign * res


def newton_polygon_trinomial(n: int, k: int, a: int, b: int, p: int) -> List[Tuple[int, Fraction]]:
    """
    Compute the p-adic Newton polygon of x^n + a*x^k + b.
    Returns a list of (segment_length, slope) pairs along the lower convex hull.
    """
    vb = v_p(b, p)
    va = v_p(a, p)
    pts: List[Tuple[int, int]] = []
    if vb >= 0:
        pts.append((0, vb))
    if va >= 0:
        pts.append((k, va))
    pts.append((n, 0))
    if len(pts) <= 1:
        return []
    # Lower convex hull of 2 or 3 points
    if len(pts) == 3:
        (x0, y0), (x1, y1), (x2, y2) = pts
        # Check if (x1, y1) lies strictly below the line from (x0, y0) to (x2, y2)
        # Cross product (x1-x0)*(y2-y0) - (y1-y0)*(x2-x0) > 0 means strictly below?
        # Line y(x1) = y0 + (y2-y0)*(x1-x0)/(x2-x0). Strictly below iff y1*(x2-x0) < y0*(x2-x0) + (y2-y0)*(x1-x0).
        if y1 * (x2 - x0) < y0 * (x2 - x0) + (y2 - y0) * (x1 - x0):
            return [
                (x1 - x0, Fraction(y1 - y0, x1 - x0)),
                (x2 - x1, Fraction(y2 - y1, x2 - x1)),
            ]
        return [(x2 - x0, Fraction(y2 - y0, x2 - x0))]
    (x0, y0), (x1, y1) = pts
    return [(x1 - x0, Fraction(y1 - y0, x1 - x0))]


def check_monogenic_dedekind(f: Sequence[int], disc: int) -> Tuple[bool, List[int], bool]:
    """
    Exact monogenicity test for monic irreducible f in Z[x]:
    Determines whether Z[theta] = O_K (equivalently p nmid [O_K : Z[theta]] for all primes p)
    using Dedekind's Index Criterion at every prime p with p^2 | disc.

    For trinomials, this is equivalent to the Jakhar-Khanduja-Sangwan (2017) theorem.
    Returns (is_monogenic, index_primes, disc_is_squarefree).
    """
    fac = factorize_int(disc)
    sq_primes = [p for p, e in fac.items() if e >= 2]
    if not sq_primes:
        return True, [], True

    index_primes: List[int] = []
    for p in sq_primes:
        factors_p = factor_mod_p(f, p)
        repeated = [g for g, mult in factors_p if mult >= 2]
        if not repeated:
            continue
        # Lift product prod g_i^{e_i} in Z[x]
        prod_z = [1]
        for g, mult in factors_p:
            for _ in range(mult):
                prod_z = poly_mul_z(prod_z, g)
        # h(x) = (f(x) - prod_z(x)) / p in Z[x]
        m = max(len(f), len(prod_z))
        h = []
        for i in range(m):
            diff = (f[i] if i < len(f) else 0) - (prod_z[i] if i < len(prod_z) else 0)
            assert diff % p == 0
            h.append(diff // p)
        h_mod = poly_mod_p(h, p)
        # p | [O_K : Z[theta]] iff some repeated g_i divides h_mod in F_p[x]
        divides_index = False
        for g in repeated:
            if poly_deg(poly_gcd_mod(g, h_mod, p)) > 0:
                divides_index = True
                break
        if divides_index:
            index_primes.append(p)

    return len(index_primes) == 0, index_primes, False


def classify_galois_dedekind(
    n: int,
    k: int,
    disc_is_sq: bool,
    patterns: List[Tuple[int, ...]],
) -> str:
    """
    Deduce provable lower/upper structural bounds on Gal(f) <= S_n from Dedekind
    cycle types, discriminant squareness, Jordan's theorem, and subfield imprimitivity.
    """
    pat_set = set(patterns)
    d = math.gcd(n, k)

    # Check if we have a transposition (2, 1, ..., 1)
    has_transposition = (2,) + (1,) * (n - 2) in pat_set
    # Check if we have a 3-cycle (3, 1, ..., 1)
    has_3cycle = n >= 3 and ((3,) + (1,) * (n - 3) in pat_set)
    # Check if we have an (n-1)-cycle (n-1, 1)
    has_n_minus_1 = (n - 1, 1) in pat_set
    # Check if we have a q-cycle for some prime q with n/2 < q < n - 2
    has_jordan_prime_cycle = False
    has_large_prime_cycle = False
    for pat in pat_set:
        # Cycle type has a prime q > n/2 and all other parts are 1?
        # Even better: raising an element of cycle type (q, c2, ...) with q prime > n/2
        # and gcd(q, c_i) = 1 to the power lcm(c_i) produces a pure q-cycle!
        for part in pat:
            if part > n // 2 and is_prime(part):
                if all(other == part or other % part != 0 for other in pat):
                    has_large_prime_cycle = True
                    if part < n - 2:
                        has_jordan_prime_cycle = True

    # Jordan's Theorem (1873) & elementary primitive-group criteria:
    if d == 1:
        # Check transposition + large prime cycle or (n-1)-cycle
        if has_transposition and (has_large_prime_cycle or has_n_minus_1):
            return "S_n (proved via Dedekind+Jordan)"
        if has_3cycle and has_jordan_prime_cycle:
            return "A_n (proved via Dedekind+Jordan)" if disc_is_sq else "S_n (proved via Dedekind+Jordan)"
        if disc_is_sq:
            # Check if every observed cycle is even (always true if disc is square)
            if has_jordan_prime_cycle:
                return "A_n (proved via Jordan)"
            return f"Subgroup of A_{n} (observed {len(pat_set)} cycle types)"
        # Check if all non-identity cycles have uniform lengths (regular / Frobenius-like)
        if all(len(set(p)) == 1 for p in pat_set):
            return f"Candidate regular/small transitive <= S_{n} ({len(pat_set)} types)"
        return f"Transitive <= S_{n} (non-A_n; {len(pat_set)} types)"
    else:
        # gcd(n, k) = d > 1 => f(x) = g(x^d) => subfield of degree n/d => imprimitive!
        prefix = f"Imprimitive (d={d}, <= S_{d} wr S_{n//d})"
        if disc_is_sq:
            return f"{prefix} & <= A_{n} ({len(pat_set)} types)"
        return f"{prefix} ({len(pat_set)} types)"


@dataclass
class TrinomialRecord:
    n: int
    k: int
    a: int
    b: int
    gcd_nk: int
    ab_abs: int
    irreducible: bool
    discriminant: int
    disc_is_square: bool
    disc_is_squarefree: bool
    monogenic: Optional[bool]
    index_primes: List[int]
    newton_slopes: str
    galois_estimate: str
    cycle_types_sample: str


def analyze_trinomial(n: int, k: int, a: int, b: int, num_primes: int = 60) -> TrinomialRecord:
    f = trinomial_coeffs(n, k, a, b)
    disc = trinomial_discriminant_swan(n, k, a, b)
    disc_sq = is_perfect_square(disc)
    d = math.gcd(n, k)

    # Collect Dedekind mod-p degree patterns for unramified primes
    patterns: List[Tuple[int, ...]] = []
    if disc != 0:
        for p in SMALL_PRIMES_500:
            if disc % p == 0:
                continue
            pat = ddf_degree_pattern(f, p)
            if pat is not None:
                patterns.append(pat)
                if len(patterns) >= num_primes:
                    break

    irred = is_irreducible_over_q(f, disc, patterns)

    # p-adic Newton polygon slopes for primes dividing b (up to first 4 distinct primes)
    b_primes = list(factorize_int(b).keys())[:4]
    np_parts = []
    for p in b_primes:
        segs = newton_polygon_trinomial(n, k, a, b, p)
        seg_str = ",".join(f"{length}x({slope})" for length, slope in segs)
        np_parts.append(f"p={p}:[{seg_str}]")
    newton_str = "; ".join(np_parts) if np_parts else "none"

    if not irred:
        return TrinomialRecord(
            n=n, k=k, a=a, b=b, gcd_nk=d, ab_abs=abs(a * b),
            irreducible=False, discriminant=disc, disc_is_square=disc_sq,
            disc_is_squarefree=False, monogenic=None, index_primes=[],
            newton_slopes=newton_str, galois_estimate="Reducible",
            cycle_types_sample="",
        )

    is_mono, idx_primes, disc_sqf = check_monogenic_dedekind(f, disc)
    gal_est = classify_galois_dedekind(n, k, disc_sq, patterns)
    top_pats = Counter(patterns).most_common(6)
    pat_str = "; ".join(f"{list(p)}:{cnt}" for p, cnt in top_pats)

    return TrinomialRecord(
        n=n, k=k, a=a, b=b, gcd_nk=d, ab_abs=abs(a * b),
        irreducible=True, discriminant=disc, disc_is_square=disc_sq,
        disc_is_squarefree=disc_sqf, monogenic=is_mono, index_primes=idx_primes,
        newton_slopes=newton_str, galois_estimate=gal_est,
        cycle_types_sample=pat_str,
    )


# =============================================================================
# 6. Self-Test Suite & CLI
# =============================================================================

def run_self_test() -> None:
    print("Running self-test suite...")
    # 1. Verify Swan's discriminant formula against exact Sylvester resultant
    test_cases = [
        (3, 1, 1, 1),
        (3, 2, -2, 3),
        (4, 1, 1, 1),
        (4, 2, -3, 2),
        (5, 1, -1, 1),
        (6, 2, 3, -2),
        (6, 3, 2, 5),
        (8, 2, -2, 3),
        (8, 4, 3, 2),
    ]
    for n, k, a, b in test_cases:
        f = trinomial_coeffs(n, k, a, b)
        d_swan = trinomial_discriminant_swan(n, k, a, b)
        d_sylv = sylvester_discriminant_exact(f)
        assert d_swan == d_sylv, f"Discriminant mismatch for {(n,k,a,b)}: swan={d_swan}, sylv={d_sylv}"
    print(f"  [OK] Swan discriminant matches exact Sylvester resultant on {len(test_cases)} cases.")

    # 2. Known irreducible / reducible trinomials
    # x^4 + 4 = (x^2 - 2x + 2)(x^2 + 2x + 2) -> reducible! (here x^4 + 0x^2 + 4 not trinomial, try x^4 + 4x^2 + 4)
    r_red = analyze_trinomial(4, 2, 4, 4, num_primes=25)
    assert not r_red.irreducible, "x^4 + 4x^2 + 4 should be reducible"
    # x^4 - x^2 + 1 = Phi_12(x) -> irreducible, cyclotomic, monogenic, disc = 144 = 12^2
    r_cyc = analyze_trinomial(4, 2, -1, 1, num_primes=30)
    assert r_cyc.irreducible and r_cyc.discriminant == 144 and r_cyc.disc_is_square and r_cyc.monogenic
    # x^5 - x - 1 -> Selmer, irreducible, monogenic, S_5, disc = 2869
    r_sel = analyze_trinomial(5, 1, -1, -1, num_primes=40)
    assert r_sel.irreducible and r_sel.discriminant == 2869 and r_sel.monogenic
    assert "S_n" in r_sel.galois_estimate, f"Expected S_5 for x^5-x-1, got {r_sel.galois_estimate}"
    # x^4 + x^2 + 1 = (x^2+x+1)(x^2-x+1) -> reducible (no rational roots!)
    r_red2 = analyze_trinomial(4, 2, 1, 1, num_primes=25)
    assert not r_red2.irreducible, "x^4 + x^2 + 1 should be reducible"
    # x^6 + 2x^3 + 2 -> Eisenstein at p=2, irreducible, monogenic check
    r_eis = analyze_trinomial(6, 3, 2, 2, num_primes=30)
    assert r_eis.irreducible
    print("  [OK] Irreducibility, monogenicity, and Galois checks passed on known benchmarks.")


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Deterministic computational explorer for parametric trinomials x^n + a*x^k + b."
    )
    parser.add_argument("--self-test", action="store_true", help="Run internal verification suite and exit.")
    parser.add_argument("--degrees", type=str, default="6,8,10", help="Comma-separated degrees n (e.g. 6,8,10).")
    parser.add_argument("--k-values", type=str, default="", help="Optional comma-separated k values (default: 1..n-1, or 1..n//2 with --symmetry).")
    parser.add_argument("--symmetry", action="store_true", help="Restrict k <= n // 2 (up to reciprocal x^n f(1/x) when |b|=1).")
    parser.add_argument("--a-range", type=int, nargs=2, default=[-4, 4], metavar=("AMIN", "AMAX"))
    parser.add_argument("--b-range", type=int, nargs=2, default=[-4, 4], metavar=("BMIN", "BMAX"))
    parser.add_argument("--min-ab", type=int, default=1, help="Minimum |a*b| filter (e.g. 4 for |ab| >= 4).")
    parser.add_argument("--only-gcd-gt-1", action="store_true", help="Only test pairs (n, k) with gcd(n, k) > 1.")
    parser.add_argument("--only-monogenic", action="store_true", help="Only emit monogenic irreducible trinomials.")
    parser.add_argument("--num-primes", type=int, default=60, help="Number of unramified primes for Dedekind analysis.")
    parser.add_argument("--output", type=str, default="", help="Optional CSV output file path.")
    return parser.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        run_self_test()
        return 0

    degrees = [int(x.strip()) for x in args.degrees.split(",") if x.strip()]
    k_override = [int(x.strip()) for x in args.k_values.split(",") if x.strip()] if args.k_values else None
    a_min, a_max = args.a_range
    b_min, b_max = args.b_range

    records: List[TrinomialRecord] = []
    for n in degrees:
        ks = k_override if k_override is not None else list(range(1, (n // 2 + 1) if args.symmetry else n))
        for k in ks:
            if not (0 < k < n):
                continue
            if args.only_gcd_gt_1 and math.gcd(n, k) == 1:
                continue
            for a in range(a_min, a_max + 1):
                if a == 0:
                    continue
                for b in range(b_min, b_max + 1):
                    if b == 0 or abs(a * b) < args.min_ab:
                        continue
                    rec = analyze_trinomial(n, k, a, b, num_primes=args.num_primes)
                    if args.only_monogenic and not rec.monogenic:
                        continue
                    records.append(rec)

    total = len(records)
    irred_recs = [r for r in records if r.irreducible]
    mono_recs = [r for r in irred_recs if r.monogenic]
    sq_disc_recs = [r for r in irred_recs if r.disc_is_square]
    non_sn_mono = [r for r in mono_recs if not r.galois_estimate.startswith("S_n")]

    print(f"Engine: pure-python (sympy={'available' if HAS_SYMPY else 'not installed'})")
    print(f"Scanned: {total} trinomials | Irreducible: {len(irred_recs)} | Monogenic: {len(mono_recs)} | Square-disc: {len(sq_disc_recs)}")
    print(f"Monogenic non-S_n (or unclassified/imprimitive): {len(non_sn_mono)}")

    gal_counts = Counter(r.galois_estimate for r in mono_recs)
    print("\nMonogenic Galois classification summary:")
    for label, cnt in gal_counts.most_common():
        print(f"  {cnt:4d}  {label}")

    if args.output:
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", newline="", encoding="utf-8") as fh:
            writer = csv.writer(fh)
            writer.writerow([
                "n", "k", "a", "b", "gcd_nk", "ab_abs", "irreducible",
                "discriminant", "disc_is_square", "disc_is_squarefree",
                "monogenic", "index_primes", "newton_slopes",
                "galois_estimate", "cycle_types_sample",
            ])
            for r in records:
                writer.writerow([
                    r.n, r.k, r.a, r.b, r.gcd_nk, r.ab_abs, r.irreducible,
                    r.discriminant, r.disc_is_square, r.disc_is_squarefree,
                    r.monogenic, ";".join(map(str, r.index_primes)),
                    r.newton_slopes, r.galois_estimate, r.cycle_types_sample,
                ])
        print(f"\nSaved {len(records)} rows to {out_path}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
