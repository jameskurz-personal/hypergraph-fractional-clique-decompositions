#!/usr/bin/env python3
"""Exact checks of Lemmas 1, 2 and 3 on small instances.

Z is computed only from its definition, as a sum over partial transversals. All arithmetic uses
fractions.Fraction. Every family is tested against the exact value of the hypothesis H.
"""
import itertools
import random
from fractions import Fraction as Fr

rng = random.Random(20261229)


def transversals(parts, n):
    parts = list(parts)
    return [frozenset((i, c) for i, c in zip(parts, ch) if c >= 0)
            for ch in itertools.product(range(-1, n), repeat=len(parts))]


def is_pt(S):
    return len({i for i, _ in S}) == len(S)


class Instance:
    def __init__(self, N, n, F, theta):
        self.N, self.n, self.F, self.p = N, n, list(F), Fr(theta) / n
        self.all = transversals(range(N), n)
        self.clean = {S for S in self.all if not any(f <= S for f in self.F)}
        self.byU, self.memo = {}, {}

    def Z(self, M, U, p=None):
        p = self.p if p is None else p
        key = (M, U, p)
        if key not in self.memo:
            if U not in self.byU:
                self.byU[U] = transversals(sorted(U), self.n)
            self.memo[key] = sum(((-p) ** len(T) for T in self.byU[U] if (M | T) in self.clean),
                                 Fr(0))
        return self.memo[key]


def H(N, n, F, bases):
    """The exact supremum in hypothesis H, over all bases M, clean or not, and all vertices v."""
    best = Fr(0)
    for v in itertools.product(range(N), range(n)):
        Fv = [e for e in F if v in e]
        for M in bases if Fv else ():
            if any(i == v[0] for i, _ in M):
                continue
            Mv = M | {v}
            best = max(best, sum((Fr(1, n ** len(e - Mv)) for e in Fv
                                  if is_pt(M | e) and not e <= Mv), Fr(0)))
    return best


count = dict(families=0, lemma1=0, lemma2=0, lemma3=0)


def check(N, n, F, theta, eps):
    I = Instance(N, n, F, theta)
    count["families"] += 1
    parts = frozenset(range(N))
    for M in I.clean:
        free = parts - {i for i, _ in M}
        for k in range(len(free) + 1):
            for U in map(frozenset, itertools.combinations(sorted(free), k)):
                z = I.Z(M, U)
                assert z > 0
                for i in U:
                    assert 2 * z >= I.Z(M, U - {i})
                    count["lemma1"] += 1
                for i in free - U:
                    for c in range(n):
                        w = I.Z(M | {(i, c)}, U)
                        assert 0 <= w <= 2 * z
                        if M | {(i, c)} in I.clean:
                            assert abs(w - z) <= 2 * eps * z
                        count["lemma1"] += 1
    nu = {S: I.p ** len(S) * I.Z(S, parts - {i for i, _ in S}) for S in I.all}
    assert all(x >= 0 for x in nu.values())
    for T in I.all:
        assert sum((x for S, x in nu.items() if T <= S), Fr(0)) == \
            (I.p ** len(T) if T in I.clean else 0)
        count["lemma2"] += 1
    # Lemma 3 with exp(-x) replaced by the smaller quantity (1 - x)^(N - r)
    for g in I.clean:
        r = len(g)
        outside = parts - {i for i, _ in g}
        rho = max([Fr(sum((g | {(i, c)}) not in I.clean for c in range(n)), n)
                   for i in outside] or [Fr(0)])
        for z in (Fr(1, 5), Fr(1, 2), Fr(9, 10)):
            f = 1 - (1 - z) * theta * (1 - rho) * (1 - 2 * eps)
            for h in range(1, N + 2):
                tail = sum((x for S, x in nu.items() if g <= S and len(S) < h), Fr(0))
                assert tail <= I.p ** r * z ** (r - h + 1) * f ** (N - r)
                count["lemma3"] += 1


def random_family(N, n, sizes):
    """Greedy random family with H at most 1/2, grown until several additions fail."""
    bases = transversals(range(N), n)
    cand = [S for S in bases if len(S) in sizes]
    rng.shuffle(cand)
    F, fails = [], 0
    for e in cand:
        if H(N, n, F + [e], bases) <= Fr(1, 2):
            F.append(e)
        else:
            fails += 1
            if fails > 8:
                break
    return F, H(N, n, F, bases)


SHAPES = [(3, 2, (2, 3)), (3, 3, (2, 3)), (4, 2, (2, 3, 4)), (4, 2, (3,)), (3, 4, (2,)),
          (3, 3, (3,)), (3, 4, (2, 3)), (5, 2, (2, 3)), (4, 3, (3, 4)), (5, 2, (3, 4, 5))]
for k in range(120):
    N, n, sizes = SHAPES[k % len(SHAPES)]
    F, h = random_family(N, n, sizes)
    check(N, n, F, (Fr(1, 4), Fr(1, 7))[k % 3 == 2], h)
    sub = [e for e in F if rng.random() < 0.6]
    if n ** N <= 32:
        check(N, n, sub, Fr(1, 4), h)  # the hypothesis passes to subfamilies

# Negative controls: without H the conclusions fail, so the checks above can fail.
pairs = [frozenset({(i, 0), (j, 0)}) for i, j in itertools.combinations(range(5), 2)]
assert Instance(5, 1, pairs, Fr(1, 4)).Z(frozenset(), frozenset(range(5))) < 0
star = [frozenset({(0, 0), (j, d)}) for j in range(1, 4) for d in range(2)]
I = Instance(4, 2, star, Fr(1, 4))
U = frozenset({1, 2, 3})
assert I.Z(frozenset({(0, 0)}), U) > 2 * I.Z(frozenset(), U)
print("Lemmas 1-3:", ", ".join(f"{v} {k}" for k, v in count.items()), "| 2 controls | PASS")
