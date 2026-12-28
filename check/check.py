"""Small finite checks. All comparisons use integers or rational numbers."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def subsets(n):
    for mask in range(1, 2**n):
        yield [i for i in range(n) if mask >> i & 1]


def cyclic():
    tested = small = 0
    for n in range(1, 9):
        for A in subsets(n):
            sums = {(x+y) % n for x in A for y in A}
            if 2*len(sums) >= 3*len(A):
                continue
            H = {(x-y) % n for x in A for y in A}
            assert {(x-y) % n for x in H for y in H} == H
            assert len(H) == len(sums)
            small += 1
            for a, b in product(range(-4, 5), repeat=2):
                assert len({(a*x+b*y) % n for x in A for y in A}) <= len(H)
                tested += 1
    print(f"Small doubling in cyclic groups: {small} sets, {tested} signed pairs")


def images():
    cases = 0
    for n in range(1, 10):
        for step in range(1, n+1):
            if n % step:
                continue
            H = range(0, n, step)
            for x, y in product(range(n), repeat=2):
                def size(d):
                    return len({(x*i+y*j+h) % n for h in H
                                for i in range(-d, d+1)
                                for j in range(-d+abs(i), d-abs(i)+1)})
                base = size(1)
                for d in range(1, 5):
                    assert size(d) <= (2*d)**2 * base
                    cases += 1
    print(f"Enlarged diamond images including collisions: {cases}")


def digits():
    cases = 0
    for m, s in [(2, 3), (3, 2), (4, 2), (5, 2)]:
        q = m*m
        Q = q*s**3+1
        def block(base):
            return [sum(x*base**j for j, x in enumerate(v))
                    for v in product(range(m), repeat=s)]
        U, Y = block(Q), block(q)
        assert {x+m*y for x in Y for y in Y} == set(range(q**s))
        assert len({x+q*y for x in Y for y in Y}) == m*m*(2*m-1)**(s-1)
        for length in [1, 3]:
            A = [u+Q**s*(y+q**s*v) for u in U for y in Y for v in range(length)]
            assert len(set(A)) == len(A)
            assert len({x+y for x in A for y in A}) == (2*m-1)**(2*s)*(2*length-1)
            # A single residue class modulo q makes the divided differences integral.
            T = [y for y in Y if y % q == 0]
            reps = [u+Q**s*(Y[(u+v) % len(Y)]+q**s*v) for u in U for v in range(length)]
            triples = {Q**s*((y+m*z)//q)+x for y in T for z in T for x in reps}
            assert len(triples) == len(T)**2*len(reps)
            cases += 1
    print(f"Two-block digit and residue identities: {cases} boxes")


def entropy():
    # For an integer histogram w with mass N, exp(N h(w)) is rational.
    def power(w):
        n = sum(w.values())
        return Fraction(n**n, prod(v**v for v in w.values()))
    def add(p, q, a=1):
        out = Counter()
        for x, u in p.items():
            for y, v in q.items():
                out[(x+a*y) % n] += u*v
        return out
    cases = 0
    for n in range(2, 7):
        for A in subsets(n):
            p = Counter(A)
            neg, pos = add(p, p, -1), add(p, p)
            assert power(pos)*power(p)**(2*len(A)) <= power(neg)**3
            for a, b in product(range(-4, 5), repeat=2):
                law = Counter((a*x+b*y) % n for x in A for y in A)
                # log |S| <= 2 log K + h(aU+bU').
                assert Fraction(len(law)*len(A)**2, len(pos)**2)**(len(A)**2) <= power(law)
                cases += 1
        for weights in product(range(3), repeat=n):
            if not sum(weights):
                continue
            w = Counter({i: v for i, v in enumerate(weights) if v})
            for sign in [-1, 1]:
                z = add(w, w, sign)
                assert sum(z[(x+sign*y) % n]*w[y] for x in w for y in w) <= sum(weights)**3
    print(f"Entropy of signed sums: {cases} pairs, plus triangle and mass checks")


if __name__ == "__main__":
    cyclic()
    images()
    digits()
    entropy()
