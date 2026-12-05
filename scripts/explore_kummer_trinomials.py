#!/usr/bin/env python3
"""
explore_kummer_trinomials.py — Computational Investigation of Kummer-Cyclotomic Galois Collapse

Investigates parametric trinomials of degree 2p (p an odd prime):
    f(x) = x^(2p) + a*x^p + b  in Z[x]
subject to the Kummer-cyclotomic discriminant condition:
    a^2 - 4b = p^* * m^2,   where p^* = (-1)^((p-1)/2) * p  and  m >= 1.

Since Q(sqrt(p^*)) is the unique quadratic subfield of Q(zeta_p), the splitting field
satisfies Q(zeta_p, sqrt(a^2 - 4b)) = Q(zeta_p), collapsing the Galois group order from
the generic bound 2 * p^2 * (p - 1) down to a divisor of p^2 * (p - 1), and further to
p * (p - 1) whenever b is a p-th power in Q or alpha_1 / alpha_2 is a p-th power in Q(sqrt(p^*)).

Usage examples:
    python scripts/explore_kummer_trinomials.py --primes 3,5,7,11 --m-max 5 --a-max 25 --b-max 200 --num-primes 200 --output notes/kummer_collapse.csv
"""

from __future__ import annotations

import argparse
import csv
import math
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

# Reuse verified primitives from explore_trinomials.py
sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_trinomials import (
    SMALL_PRIMES_500,
    check_monogenic_dedekind,
    ddf_degree_pattern,
    factorize_int,
    first_primes,
    is_irreducible_over_q,
    is_perfect_square,
    is_prime,
    trinomial_coeffs,
    trinomial_discriminant_swan,
)

PRIMES_1000 = first_primes(1000)


def p_star(p: int) -> int:
    """Return p^* = (-1)^((p-1)/2) * p for an odd prime p."""
    assert p % 2 == 1 and is_prime(p)
    return p if (p % 4 == 1) else -p


def is_pth_power_int(n: int, p: int) -> bool:
    """Return True iff integer n is an exact p-th power in Z (p odd)."""
    if n == 0 or n == 1 or n == -1:
        return True
    m = abs(n)
    r = round(m ** (1.0 / p))
    for cand in range(max(1, r - 2), r + 3):
        if cand ** p == m:
            return True
    return False


def dickson_poly_eval(p: int, t: Fraction) -> Fraction:
    """Evaluate monic Dickson polynomial D_p(t, 1) where D_p(u + u^-1, 1) = u^p + u^-p."""
    d_prev = Fraction(2)
    d_curr = t
    for _ in range(2, p + 1):
        d_prev, d_curr = d_curr, t * d_curr - d_prev
    return d_curr


def root_ratio_is_pth_power(a: int, b: int, p: int) -> Tuple[bool, Optional[Fraction]]:
    """
    Exact test for whether alpha_1 / alpha_2 is a p-th power in Q(sqrt(p^*)),
    where alpha_1, alpha_2 are the roots of y^2 + a*y + b = 0.

    Since N(alpha_1 / alpha_2) = 1 and p is odd, alpha_1 / alpha_2 = eta^p in Q(sqrt(p^*))
    iff N(eta) = 1 and t = eta + eta^-1 in Q satisfies:
        D_p(t, 1) = (alpha_1 / alpha_2) + (alpha_2 / alpha_1) = (a^2 - 2b) / b
    with (t^2 - 4) / p^* a rational square (so eta in Q(sqrt(p^*))).
    """
    ps = p_star(p)
    target = Fraction(a * a - 2 * b, b)
    # Any rational root t = r / s (in lowest terms) of monic D_p(t, 1) = target_num / target_den
    # must satisfy s^p | target_den.
    den_fac = factorize_int(target.denominator)
    s_divs = [1]
    for q, e in den_fac.items():
        max_exp = e // p
        if max_exp > 0:
            new_s = []
            qe = 1
            for _ in range(max_exp + 1):
                for s0 in s_divs:
                    new_s.append(s0 * qe)
                qe *= q
            s_divs = new_s

    # D_p(t, 1) is strictly increasing for |t| >= 2, and bounded in [-2, 2] for |t| <= 2.
    # For each valid denominator s, search candidate numerators r via binary search for |t| >= 2
    # and direct enumeration for |r| <= 2*s.
    for s in s_divs:
        # 1. Check |r| <= 2*s
        for r in range(-2 * s, 2 * s + 1):
            if math.gcd(abs(r), s) != 1:
                continue
            t = Fraction(r, s)
            if dickson_poly_eval(p, t) == target:
                disc_t = (t * t - 4) / ps
                if disc_t >= 0 and is_perfect_square(disc_t.numerator) and is_perfect_square(disc_t.denominator):
                    return True, t
        # 2. If |target| > 2, D_p(t, 1) is strictly monotone on t > 2 and t < -2
        if abs(target) > 2:
            sign = 1 if target > 0 else -1
            abs_target = abs(target)
            # Upper bound on |t|: since D_p(t, 1) >= (t/2)^p for t >= 2, wait: for t >= 2,
            # t = u + u^-1 => u^p + u^-p = abs_target => u <= abs_target^(1/p) => t <= u + 1
            hi_r = int(math.ceil((float(abs_target) ** (1.0 / p) + 2.0) * s)) + 2
            lo_r = 2 * s + 1
            while lo_r <= hi_r:
                mid = (lo_r + hi_r) // 2
                val = dickson_poly_eval(p, Fraction(mid, s))
                if val == abs_target:
                    if math.gcd(mid, s) == 1:
                        t = Fraction(sign * mid, s)
                        disc_t = (t * t - 4) / ps
                        if disc_t >= 0 and is_perfect_square(disc_t.numerator) and is_perfect_square(disc_t.denominator):
                            return True, t
                    break
                elif val < abs_target:
                    lo_r = mid + 1
                else:
                    hi_r = mid - 1
    return False, None


def infer_kummer_galois_signature(
    p: int,
    patterns: List[Tuple[int, ...]],
    b_is_ppow: bool,
    ratio_is_ppow: bool,
) -> Tuple[str, int, bool]:
    """
    Fingerprint the collapsed Galois group order & structure for f(x) = x^(2p) + a*x^p + b
    with a^2 - 4b = p^* * m^2, using both theoretical Kummer bounds and Chebotarev frequencies.

    Returns (label, predicted_order, has_p_1p_cycle).
    """
    pat_counts = Counter(patterns)
    total = len(patterns)
    p_1p = (p,) + (1,) * p
    p_p = (p, p)
    id_pat = (1,) * (2 * p)

    has_p_1p = pat_counts[p_1p] > 0
    has_p_p = pat_counts[p_p] > 0

    # Under a^2 - 4b = p^* m^2, [Q(zeta_p, sqrt(D_q)) : Q] = p - 1.
    # Kummer extension degree over Q(zeta_p) is:
    #   p^2  if neither b nor alpha_1/alpha_2 is a p-th power in Q(sqrt(p^*))
    #   p    if exactly one of b or alpha_1/alpha_2 is a p-th power in Q(sqrt(p^*))
    #   1    (reducible!) if both are p-th powers.
    if b_is_ppow or ratio_is_ppow:
        pred_order = p * (p - 1)
        reason = "b=c^p" if b_is_ppow else "alpha1/alpha2=eta^p"
        if has_p_1p:
            label = f"ANOMALY: predicted {pred_order} ({reason}) but saw [p,1^p]!"
        else:
            label = f"Tier-2 Collapse: |G|={pred_order} = p(p-1) ({reason}; C_p rtimes C_(p-1))"
    else:
        pred_order = p * p * (p - 1)
        if has_p_1p:
            label = f"Tier-1 Collapse: |G|={pred_order} = p^2(p-1) ((C_p x C_p) rtimes C_(p-1))"
        else:
            # Could be finite-sample miss of [p,1^p] (density 2/p^2) or unexpected collapse
            label = f"Tier-1 Candidate: |G|<={pred_order} (no [p,1^p] in {total} primes; expected {2.0*total/(p*p):.1f})"
    return label, pred_order, has_p_1p


@dataclass
class KummerRecord:
    p: int
    m: int
    a: int
    b: int
    p_div_a: bool
    p_div_b: bool
    eisenstein_at_p: bool
    irreducible: bool
    monogenic: Optional[bool]
    index_primes: List[int]
    b_is_pth_power: bool
    ratio_is_pth_power: bool
    ratio_trace_t: str
    generic_bound: int
    predicted_order: int
    has_p_1p_cycle: bool
    num_cycle_types: int
    galois_fingerprint: str
    top_cycle_types: str


def analyze_kummer_case(p: int, m: int, a: int, b: int, num_primes: int = 200) -> KummerRecord:
    n = 2 * p
    k = p
    f = trinomial_coeffs(n, k, a, b)
    disc = trinomial_discriminant_swan(n, k, a, b)
    p_div_a = (a % p == 0)
    p_div_b = (b % p == 0)
    eis_p = p_div_a and p_div_b and (b % (p * p) != 0)
    generic_bound = 2 * p * p * (p - 1)

    patterns: List[Tuple[int, ...]] = []
    if disc != 0:
        for q in PRIMES_1000:
            if disc % q == 0:
                continue
            pat = ddf_degree_pattern(f, q)
            if pat is not None:
                patterns.append(pat)
                if len(patterns) >= num_primes:
                    break

    irred = is_irreducible_over_q(f, disc, patterns)
    b_ppow = is_pth_power_int(b, p)
    ratio_ppow, t_val = root_ratio_is_pth_power(a, b, p)

    if not irred:
        return KummerRecord(
            p=p, m=m, a=a, b=b, p_div_a=p_div_a, p_div_b=p_div_b, eisenstein_at_p=eis_p,
            irreducible=False, monogenic=None, index_primes=[],
            b_is_pth_power=b_ppow, ratio_is_pth_power=ratio_ppow,
            ratio_trace_t=str(t_val) if t_val is not None else "",
            generic_bound=generic_bound, predicted_order=0, has_p_1p_cycle=False,
            num_cycle_types=0, galois_fingerprint="Reducible", top_cycle_types="",
        )

    is_mono, idx_primes, _ = check_monogenic_dedekind(f, disc)
    label, pred_order, has_p_1p = infer_kummer_galois_signature(p, patterns, b_ppow, ratio_ppow)
    pat_counts = Counter(patterns)
    top_str = "; ".join(f"{list(pat)}:{cnt}" for pat, cnt in pat_counts.most_common(6))

    return KummerRecord(
        p=p, m=m, a=a, b=b, p_div_a=p_div_a, p_div_b=p_div_b, eisenstein_at_p=eis_p,
        irreducible=True, monogenic=is_mono, index_primes=idx_primes,
        b_is_pth_power=b_ppow, ratio_is_pth_power=ratio_ppow,
        ratio_trace_t=str(t_val) if t_val is not None else "",
        generic_bound=generic_bound, predicted_order=pred_order, has_p_1p_cycle=has_p_1p,
        num_cycle_types=len(pat_counts), galois_fingerprint=label, top_cycle_types=top_str,
    )


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Sweep Kummer-cyclotomic trinomials x^(2p) + a*x^p + b with a^2 - 4b = p^* * m^2."
    )
    parser.add_argument("--primes", type=str, default="3,5,7,11", help="Comma-separated odd primes p.")
    parser.add_argument("--m-max", type=int, default=5, help="Maximum m >= 1.")
    parser.add_argument("--a-max", type=int, default=20, help="Maximum |a| (with a != 0).")
    parser.add_argument("--b-max", type=int, default=150, help="Maximum |b| (with b != 0).")
    parser.add_argument("--num-primes", type=int, default=200, help="Number of unramified primes q for Dedekind cycles.")
    parser.add_argument("--only-positive-a", action="store_true", help="Restrict a > 0 (since f(-x) = x^(2p) - a*x^p + b has identical invariants).")
    parser.add_argument("--output", type=str, default="", help="Optional CSV output path.")
    return parser.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    primes = [int(x.strip()) for x in args.primes.split(",") if x.strip()]

    records: List[KummerRecord] = []
    for p in primes:
        ps = p_star(p)
        a_start = 1 if args.only_positive_a else -args.a_max
        for m in range(1, args.m_max + 1):
            for a in range(a_start, args.a_max + 1):
                if a == 0 or (a - m) % 2 != 0:
                    continue
                num = a * a - ps * m * m
                assert num % 4 == 0
                b = num // 4
                if b == 0 or abs(b) > args.b_max:
                    continue
                rec = analyze_kummer_case(p, m, a, b, num_primes=args.num_primes)
                records.append(rec)

    print(f"Total Kummer-cyclotomic trinomials scanned: {len(records)}")
    for p in primes:
        sub = [r for r in records if r.p == p]
        irred = [r for r in sub if r.irreducible]
        mono = [r for r in irred if r.monogenic]
        eis_mono = [r for r in mono if r.eisenstein_at_p]
        noneis_mono = [r for r in mono if not r.eisenstein_at_p]
        tier2 = [r for r in irred if r.b_is_pth_power or r.ratio_is_pth_power]
        tier2_mono = [r for r in mono if r.b_is_pth_power or r.ratio_is_pth_power]
        anomalies = [r for r in irred if r.galois_fingerprint.startswith("ANOMALY")]
        print(
            f"p={p:2d} (p*={p_star(p):3d}): scanned={len(sub):3d} | irred={len(irred):3d} | "
            f"mono={len(mono):3d} (eis={len(eis_mono):2d}, non-eis={len(noneis_mono):3d}) | "
            f"tier2={len(tier2):2d} (mono={len(tier2_mono):2d}) | anomalies={len(anomalies)}"
        )

    if args.output:
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", newline="", encoding="utf-8") as fh:
            writer = csv.writer(fh)
            writer.writerow([
                "p", "m", "a", "b", "p_div_a", "p_div_b", "eisenstein_at_p",
                "irreducible", "monogenic", "index_primes",
                "b_is_pth_power", "ratio_is_pth_power", "ratio_trace_t",
                "generic_bound", "predicted_order", "has_p_1p_cycle",
                "num_cycle_types", "galois_fingerprint", "top_cycle_types",
            ])
            for r in records:
                writer.writerow([
                    r.p, r.m, r.a, r.b, r.p_div_a, r.p_div_b, r.eisenstein_at_p,
                    r.irreducible, r.monogenic, ";".join(map(str, r.index_primes)),
                    r.b_is_pth_power, r.ratio_is_pth_power, r.ratio_trace_t,
                    r.generic_bound, r.predicted_order, r.has_p_1p_cycle,
                    r.num_cycle_types, r.galois_fingerprint, r.top_cycle_types,
                ])
        print(f"Saved {len(records)} rows to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
