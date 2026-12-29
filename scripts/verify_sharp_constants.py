#!/usr/bin/env python3
"""Exact checks of Section 5: the signed key lemma, the sharper constants and the extensions.

All arithmetic uses integers and fractions.Fraction. Logarithms are replaced by rational
enclosures. Section 5 is not part of the Lean development. Its proofs are in the paper, and
this script checks every numerical step in them and tests the lemmas on small instances.
"""
import itertools
import math
import random
from fractions import Fraction as Fr
from math import comb, factorial

rng = random.Random(20261229)


# --- rational enclosures of the logarithm --------------------------------------------------
def ln(x, terms=30):
    """Rationals (lo, hi) with lo <= ln x <= hi, from ln x = 2 artanh((x-1)/(x+1))."""
    x = Fr(x)
    assert x > 0
    if x < 1:
        lo, hi = ln(1 / x, terms)
        return -hi, -lo
    k = 0
    while x > 2:
        x, k = x / 2, k + 1

    def small(y):
        s = (y - 1) / (y + 1)
        lo = 2 * sum((s ** j / j for j in range(1, 2 * terms, 2)), Fr(0))
        return lo, lo + 2 * s ** (2 * terms + 1) / ((2 * terms + 1) * (1 - s * s))
    a, b = small(x), small(Fr(2))
    return k * b[0] + a[0], k * b[1] + a[1]


# --- the constants and the table of parameters ---------------------------------------------
def base(r):
    return Fr(factorial(r - 1), 16 * (12 * r) ** (r - 1))


def general(r):
    return Fr(factorial(r - 1), 2 * r * (6 * r) ** (r - 1))


def kappa(r):
    return {2: Fr(1, 15), 3: Fr(1, 400)}.get(r) or general(r)


def T(r, t):
    return max(t ** s for s in range(1, r, 2))


def V(r, t):
    return max([t ** s for s in range(2, r, 2)], default=Fr(0))


assert (base(2), base(3)) == (Fr(1, 384), Fr(1, 10368))
assert kappa(2) / base(2) == Fr(256, 10) and kappa(3) / base(3) == Fr(2592, 100)
assert all(general(r) / base(r) == Fr(2 ** (r + 2), r) for r in range(3, 40))
assert general(3) == Fr(1, 972) < kappa(3) and general(4) == Fr(1, 18432)
assert kappa(2) * 100 == Fr(20, 3)                      # against Montgomery's 1/(100q), q >= 4


def parameters(r, q, row):
    """gamma, N, eps, t, z as in the table of Section 5."""
    if row == 2:
        return kappa(2) / q, 200 * q, Fr(40, 3), Fr(3, 80), Fr(2, 5)
    if row == 3:
        g = kappa(3) / q ** 2
        return g, 14 * q, g * comb(14 * q - 1, 2), Fr(1), Fr(11, 25)
    return general(r) / q ** (r - 1), 6 * r * q, Fr(1, 2 * r), Fr(1), Fr(1, 2)


def decay(r, q, row):
    """Check the hypotheses of the two lemmas and return N, z and a."""
    g, N, eps, t, z = parameters(r, q, row)
    assert N >= r * q and g * comb(N - 1, r - 1) <= eps and eps * T(r, t) <= Fr(1, 2)
    beta = 1 / (1 - eps * T(r, t))
    theta = t / (beta * (1 + t))
    u = t * (1 - z) / (1 + t * z)
    low = beta * (1 - z) * theta
    assert beta == 1 + beta * eps * T(r, t) and beta * theta / (1 - beta * theta) == t
    assert u == low / (1 - low) <= t
    a = (1 - r * g) * t / (1 + t) * (1 - eps * (T(r, t) + V(r, u)))
    assert a == (1 - r * g) * theta * (1 - beta * eps * V(r, u)) and 0 < a < 1
    return N, z, a


def size_test(r, q, N, z, a):
    """The inequality C(rq,r) (1-(1-z)a)^(N-r) <= (9/10) z^(rq-r-1)."""
    x, d = 1 - (1 - z) * a, r * q - r - 1
    return 10 * comb(r * q, r) * x.numerator ** (N - r) * z.denominator ** d \
        <= 9 * z.numerator ** d * x.denominator ** (N - r)


exact = 0
for r, q, row in [(2, q, 2) for q in range(3, 61)] + [(3, q, 3) for q in range(4, 61)] + \
        [(r, q, 4) for r in range(3, 11) for q in range(r + 1, r + 13)]:
    assert size_test(r, q, *decay(r, q, row)), (r, q, row)
    exact += 1
# control: the test can fail, here with a replaced by a/2
assert not size_test(2, 6, 1200, Fr(2, 5), Fr(3, 166) / 2)


# --- the same inequality for all q, by the estimates written out in the paper ---------------
l2, l3, l5, l10_9 = ln(2), ln(3), ln(5), ln(Fr(10, 9))
# r = 2, all q >= 3.
for q in range(3, 200):
    N, z, a = decay(2, q, 2)
    assert (1 - z) * a * (N - 2) > Fr(180, 83) * q - Fr(129, 415)
L = ln(Fr(5, 2))
slope = Fr(180, 83) - 2 * L[1] - Fr(1, 3)
const = -Fr(129, 415) + 3 * L[0] - l2[1] - l10_9[1] + 2 - 2 * ln(6)[1]
assert slope > 0 and const > Fr(1, 20)
# r = 3, all q >= 8. The orders 4 <= q <= 7 are among the exact cases above.
amin = Fr(1, 2) * (1 - 3 * kappa(3) / 64) * (1 - Fr(49, 200) * (1 + Fr(7, 18) ** 2))
rate = -ln(1 - Fr(14, 25) * amin)[1]
assert all(kappa(3) / q ** 2 * comb(14 * q - 1, 2) < Fr(49, 200) for q in range(4, 200))
assert rate > Fr(2243, 10000)
L = ln(Fr(25, 11))
assert Fr(2243, 10000) * 14 - 3 * L[1] > Fr(67, 100)
assert -3 * Fr(2243, 10000) + 4 * L[0] - ln(Fr(9, 2))[1] - l10_9[1] > 1
assert Fr(67, 100) * 8 + 1 - 3 * ln(8)[1] > 0 and Fr(67, 100) > Fr(3, 8)
# General row, all q > r >= 3.
for r in range(3, 60):
    for q in (r + 1, r + 2, 5 * r):
        g = general(r) / q ** (r - 1)
        assert r * g <= Fr(1, 5184)
        assert (1 - r * g) * (1 - Fr(5, 9 * r)) / 4 > Fr(203, 1000)
assert Fr(203, 1000) * 6 - l2[1] > Fr(52, 100)
assert -Fr(203, 1000) + l2[0] - 1 > -Fr(511, 1000) and l2[0] > l10_9[1]
assert Fr(52, 100) * 4 - Fr(511, 1000) - ln(4)[1] > 0 and Fr(52, 100) > Fr(1, 4)
print(f"constants: {exact} exact cases, all-q estimates for r = 2, r = 3 and r >= 3 | PASS")


# --- the signed key lemma, the law and the tail on small instances --------------------------
def transversals(parts, n):
    parts = list(parts)
    return [frozenset((i, c) for i, c in zip(parts, ch) if c >= 0)
            for ch in itertools.product(range(-1, n), repeat=len(parts))]


def supp(S):
    return {i for i, _ in S}


count = dict(families=0, ratios=0, marginals=0, tails=0)


def check(N, n, F, r):
    allT = transversals(range(N), n)
    clean = {S for S in allT if not any(f <= S for f in F)}
    parts = frozenset(range(N))
    byU = {frozenset(U): transversals(U, n)
           for k in range(N + 1) for U in itertools.combinations(range(N), k)}
    eps = Fr(0)
    for v in itertools.product(range(N), range(n)):
        for M in allT:
            if v[0] not in supp(M):
                eps = max(eps, sum((Fr(1, n ** len(e - M - {v})) for e in F if v in e
                                    and len(supp(M | e)) == len(M | e) and not e <= M | {v}),
                                   Fr(0)))
    for t in (Fr(3, 80), Fr(1, 3), Fr(1), Fr(5, 2)):
        if eps * T(r, t) >= 1:
            continue
        count["families"] += 1
        beta = 1 / (1 - eps * T(r, t))
        top = t / (beta * (1 + t))
        for theta in (top, top / 3):
            p, memo = theta / n, {}

            def Z(M, U):
                if (M, U) not in memo:
                    memo[M, U] = sum(((-p) ** len(S) for S in byU[U] if M | S in clean), Fr(0))
                return memo[M, U]
            u = beta * theta / (1 - beta * theta)
            assert u <= t
            for M in clean:
                for U in byU:
                    if U & supp(M):
                        continue
                    z0 = Z(M, U)
                    assert z0 > 0
                    assert all((1 - beta * theta) * Z(M, U - {i}) <= z0 for i in U)
                    for i in parts - U - supp(M):
                        for c in range(n):
                            y = Z(M | {(i, c)}, U)
                            assert 0 <= y <= beta * z0
                            if M | {(i, c)} in clean:
                                assert (1 - beta * eps * V(r, u)) * z0 <= y
                                assert y <= (1 + beta * eps * T(r, u)) * z0
                            count["ratios"] += 1
        p = top / n
        nu = {S: p ** len(S) * sum(((-p) ** len(R) for R in byU[parts - supp(S)]
                                    if S | R in clean), Fr(0)) for S in allT}
        assert min(nu.values()) >= 0
        for S in allT:
            assert sum((x for R, x in nu.items() if S <= R), Fr(0)) == \
                (p ** len(S) if S in clean else 0)
            count["marginals"] += 1
        for g in clean:
            if len(g) != r:
                continue
            rho = max([Fr(sum(g | {(i, c)} not in clean for c in range(n)), n)
                       for i in parts - supp(g)] or [Fr(0)])
            for z in (Fr(1, 4), Fr(2, 5), Fr(4, 5)):
                u = t * (1 - z) / (1 + t * z)
                a = (1 - rho) * t / (1 + t) * (1 - eps * (T(r, t) + V(r, u)))
                if a < 0:
                    continue
                for h in range(1, N + 2):
                    low = sum((x for S, x in nu.items() if g <= S and len(S) < h), Fr(0))
                    assert low <= p ** r * Fr(z) ** (r - h + 1) * (1 - (1 - z) * a) ** (N - r)
                    count["tails"] += 1


for k in range(70):
    N, n, r = [(3, 2, 2), (4, 2, 3), (4, 2, 2), (3, 3, 3), (4, 1, 4), (5, 1, 4), (4, 2, 4)][k % 7]
    pool = [S for S in transversals(range(N), n) if 2 <= len(S) <= r]
    check(N, n, rng.sample(pool, rng.randint(1, min(len(pool), 2 + 2 * n))), r)
print("signed lemmas:", ", ".join(f"{v} {k}" for k, v in count.items()), "| PASS")


# --- demands, patterns, designs and lower degrees ------------------------------------------
for r in range(2, 9):
    for q in range(r + 1, r + 12):
        eta = Fr(1, comb(r * q, r))
        lo = 1 - 9 * eta / 10
        for ell, w in itertools.product((lo, (1 + lo) / 2, Fr(1)),
                                        (1 - eta / 10, 1 - eta / 20, Fr(1))):
            assert 1 - eta <= lo * w / ell <= 1 and ell * (lo * w / ell) / lo == w
patterns = 0
for r, q in ((2, 4), (3, 4), (3, 5)):
    E = list(itertools.combinations(range(q), r))
    masks = range(1, 1 << len(E)) if len(E) <= 6 else (rng.randrange(1, 1 << 10) for _ in range(40))
    perms = list(itertools.permutations(range(q)))
    for mask in masks:
        load = dict.fromkeys(E, 0)
        F = [e for j, e in enumerate(E) if mask >> j & 1]
        for s in perms:
            for e in F:
                load[tuple(sorted(s[i] for i in e))] += 1
        assert set(load.values()) == {len(F) * factorial(r) * factorial(q - r)}
        patterns += 1
for r in range(3, 7):
    for q in range(r + 1, r + 6):
        for sigma, c1 in itertools.product((Fr(1, 10), Fr(1, 2)), (Fr(1, 10 ** 6), Fr(1))):
            top = kappa(r) / q ** (r - 1)
            D = min((1 - sigma) * top, c1 / comb(q, r - 1))
            n = math.ceil(7 * r / D)
            blocks = (D * n - r + 1) // (q - r + 1)
            degree = n - (r - 1) - blocks * (q - r + 1)
            assert degree >= (1 - D) * n
            assert 1 - D >= 1 - top + sigma * top and 1 - D >= 1 - c1 / comb(q, r - 1)
            assert D >= min((1 - sigma) * kappa(r), c1) / q ** (r - 1)
for r in range(3, 60):  # with Henderson and Postle's stated constant, c_1 is the smaller term
    c1 = Fr(1, 2 ** (2 * r + 2) * 3 ** r * r ** (r + 1))
    assert c1 < min(base(r), kappa(r)) / 2
for r in range(3, 6):
    for n in range(r, 2 * r + 2):
        S = set(range(r - 1))
        G = [set(e) for e in itertools.combinations(range(n), r)
             if not S <= set(e) or max(e) == r - 1]
        assert sum(S <= e for e in G) == 1
        for d in range(1, r - 1):
            least = min(sum(set(x) <= e for e in G) for x in itertools.combinations(range(n), d))
            assert least >= comb(n - d, r - d) - (n - r)
print(f"extensions: demands, {patterns} patterns F, designs, lower degrees | PASS")
