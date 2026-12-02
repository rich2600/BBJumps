"""Re-verify the A281189 witness table against the literal definition.

A composite m qualifies in base b when the multiset of nonzero base-b digits of m equals the sum of
those multisets over the prime factors of m, with multiplicity (OEIS A281189, lefttosolve statement
OMA.S_oeis_a281189). Usage: python a281189_check.py a281189_witnesses.txt   (needs sympy)
Part of BBJumps (Binary Equation Paths + baseNJumper).
"""
import sys
from collections import Counter
from sympy import factorint

def nz(b, m):
    c = Counter()
    while m:
        m, d = divmod(m, b)
        if d:
            c[d] += 1
    return c

def qualifies(b, m):
    f = factorint(m)
    if sum(f.values()) < 2:
        return False
    s = Counter()
    for p, e in f.items():
        for _ in range(e):
            s += nz(b, p)
    return s == nz(b, m)

bad = 0
rows = 0
for line in open(sys.argv[1] if len(sys.argv) > 1 else 'a281189_witnesses.txt'):
    if not line.strip() or line.startswith('#'):
        continue
    n, b, m = line.split()[:3]
    n, b, m = int(n), int(b), int(m)
    rows += 1
    if b != 2 * n or not qualifies(b, m):
        bad += 1
        print('FAIL', n, b, m)
print(f'{rows} witnesses checked, {bad} failures')
