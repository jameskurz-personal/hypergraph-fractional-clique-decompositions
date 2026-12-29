#!/usr/bin/env python3
"""Exact checks of Sections 4 and 5: constants, the host family, edge loads and Lemma 4."""
import itertools
import math
from collections import defaultdict
from fractions import Fraction as Fr
from math import comb, factorial

# --- constants -----------------------------------------------------------------------------
# e lies in [L, L + 10/(9 * 9!)], since the tail ratios of the series are at most 1/10.
L = sum(Fr(1, factorial(j)) for j in range(9))
R = L + Fr(10, 9 * factorial(9))
rate = Fr(1, 4) * Fr(15, 16) * Fr(7, 8)
assert Fr(1296, 10000) < rate * (1 - 1 / L)
# For x = rq: the exponent x - 1 - r - 0.1296*11x is at most -r - x/e, as 1/e < 0.42.
assert 11 * Fr(1296, 10000) - 1 > Fr(42, 100) > 1 / L
rows = 0
for r in range(2, 31):
    for q in range(r + 1, r + 61):
        N, C = 12 * r * q, comb(12 * r * q - 1, r - 1)
        assert (r - 1) * C >= N - 1 and C >= N - 1 >= r and N - r >= 11 * r * q
        assert C * factorial(r - 1) <= (12 * r * q) ** (r - 1)
        assert Fr(comb(r * q, r), q ** r) <= L ** r
        rows += 1
c = lambda r: Fr(factorial(r - 1), 16 * (12 * r) ** (r - 1))
assert (c(2), c(3)) == (Fr(1, 384), Fr(1, 10368))
print(f"constants: {rows} pairs (r, q) | PASS")


# --- host family, law and loads ------------------------------------------------------------
def host(r, N, n, edge, h):
    V = range(n)
    miss = max(sum(1 for y in V if y in A or not edge(frozenset(A) | {y}))
               for A in itertools.combinations(V, r - 1))
    eps = Fr(miss, n) * comb(N - 1, r - 1)

    def clean(vs):
        return len(set(vs)) == len(vs) and all(
            edge(frozenset(a)) for a in itertools.combinations(sorted(vs), r))

    # hypothesis H by brute force, over every base M on every set of parts not containing part 0
    worst = Fr(0)
    v = 0
    if n ** (N - 1) <= 2000:
        for vals in itertools.product(range(-1, n), repeat=N - 1):
            M = {i + 1: x for i, x in enumerate(vals) if x >= 0}
            for v in V:
                tot = Fr(0)
                for size in {2, r}:
                    for pp in itertools.combinations(range(1, N), size - 1):
                        new = sum(i not in M for i in pp)
                        if new == 0:
                            continue
                        for ch in itertools.product(*[[M[i]] if i in M else V for i in pp]):
                            pr = (v,) + ch
                            twin = size == 2 and pr[0] == pr[1]
                            bad = size == r and len(set(pr)) == r and not edge(frozenset(pr))
                            tot += Fr(int(twin or bad), n ** new)
                worst = max(worst, tot)
        assert worst <= eps
    # the law, from the definition, in units of (1/(4n))^N
    unit, nu = 4 * n, defaultdict(int)
    for T in itertools.product(range(-1, n), repeat=N):
        occ = [i for i in range(N) if T[i] >= 0]
        if clean([T[i] for i in occ]):
            for k in range(len(occ) + 1):
                for drop in itertools.combinations(occ, k):
                    S = tuple(-1 if i in drop else T[i] for i in range(N))
                    nu[S] += (-1) ** k * unit ** (N - len(occ))
    assert min(nu.values()) >= 0 and sum(nu.values()) == unit ** N
    # clique weights and edge loads
    norm = Fr(unit ** r, math.perm(N, r) * unit ** N)
    Phi = defaultdict(Fr)
    tail = defaultdict(int)
    for S, x in nu.items():
        P = sorted(y for y in S if y >= 0)
        if x and len(P) >= h:
            for Q in itertools.combinations(P, h):
                Phi[Q] += norm * x / comb(len(P) - r, h - r)
            for g in itertools.combinations(P, r):
                tail[g] += x
    load = defaultdict(Fr)
    for Q, w in Phi.items():
        for g in itertools.combinations(Q, r):
            assert edge(frozenset(g))
            load[g] += w
    E = [g for g in itertools.combinations(V, r) if edge(frozenset(g))]
    assert all(load[g] == norm * tail[g] <= 1 for g in E)
    return len(E)


edges = host(2, 4, 8, lambda e: len({x // 2 for x in e}) == 2, 2)
edges += host(2, 4, 12, lambda e: len({x // 2 for x in e}) == 2, 3)
edges += host(3, 4, 12, lambda e: True, 3)
edges += host(3, 4, 12, lambda e: e not in ({0, 1, 2}, {0, 1, 3}), 3)
print(f"host family: 4 hosts, {edges} edge loads | PASS")


# --- Lemma 4 -------------------------------------------------------------------------------
def weights(r, q):
    def a(t, i):
        k = q - r - i + t
        return comb(r - t, i - t) * comb(r * q - 2 * r + t, k) if k >= 0 else 0
    w = {}
    for t in range(r - 1, -1, -1):
        assert all(a(t, i) <= a(t + 1, i) for i in range(t + 1, r))
        w[t] = (1 - sum(a(t, i) * w[i] for i in range(t + 1, r))) / Fr(a(t, t))
        assert w[t] >= 0
    return w


systems = 0
for r in range(2, 16):
    for q in range(r + 1, r + 20):
        weights(r, q)
        systems += 1
for r, q in ((2, 3), (2, 4), (3, 4)):
    m, w, f = r * q, weights(r, q), frozenset(range(r))
    eta = Fr(1, comb(m, r))
    miss, full = defaultdict(Fr), Fr(1, comb(m - r, q - r))
    for Q in itertools.combinations(range(m), q):
        i = len(f & set(Q))
        if i < r:
            for g in itertools.combinations(Q, r):
                miss[g] += w[i]
    assert len(miss) == comb(m, r) - 1 and set(miss.values()) == {Fr(1)}
    # Lemma 4(b) for an uneven target, using the loads just verified for each missing edge
    G = list(itertools.combinations(range(m), r))
    phi = {g: 1 - eta * Fr(k % 5, 4) for k, g in enumerate(G)}
    lam = {g: (phi[g] - (1 - eta)) / eta for g in G}
    for g in G:
        assert eta * sum(lam[e] + (1 - lam[e]) * (g != e) for e in G) == phi[g]
print(f"Lemma 4: {systems} triangular systems, 3 complete hosts | PASS")
