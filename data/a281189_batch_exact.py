"""Batch exact A281189 search for n = 76..150 with one shared prime sieve.
For each base b = 2n: search exhaustively up to B = min(witness, CAP). If anything qualifies, the least hit
is a(n) exactly; if nothing qualifies and witness <= CAP, then a(n) = witness; otherwise CAP < a(n) <= witness.
Same algorithm as data/a281189_exact_search.py (large-prime lemma + cofactor enumeration)."""
import sys, time
import numpy as np
CAP = int(float(sys.argv[2])) if len(sys.argv) > 2 else 500_000_000
rows = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
Pmax = CAP // 2
sieve = np.ones(Pmax + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(Pmax ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0].astype(np.int64); del sieve
Cmax_all = CAP // 152
spf = np.zeros(Cmax_all + 1, dtype=np.int64)
for p in primes[primes <= int(Cmax_all ** 0.5) + 1]:
    s = spf[p * p::p]; s[s == 0] = p
spf_l = spf.tolist()
def search(b, N):
    D = 1
    while b ** D <= N:
        D += 1
    def nzd(x):
        out = []
        while x:
            x, d = divmod(x, b)
            if d: out.append(d)
        return out
    def dm(arr, nd):
        cols = []
        for _ in range(nd):
            cols.append(arr % b); arr = arr // b
        return np.stack(cols, axis=1)
    best = None
    for c in range(2, N // b + 1):
        fs = []; x = c
        while x > 1:
            p = spf_l[x] or x
            fs.append(p); x //= p
        F = []
        for p in fs:
            F += nzd(p)
            if len(F) > D - 1: break
        if len(F) > D - 1: continue
        lo = max(b, max(fs)); hi = N // c
        if best is not None: hi = min(hi, (best - 1) // c)
        if lo > hi: continue
        i0 = np.searchsorted(primes, lo); i1 = np.searchsorted(primes, hi, side='right')
        if i0 >= i1: continue
        P = primes[i0:i1]; m = P * c
        A = dm(m, D)
        B = np.hstack([dm(P, D), np.tile(np.array(F, dtype=np.int64), (len(P), 1))]) if F else dm(P, D)
        f = B.shape[1] - D
        Apad = np.hstack([np.zeros((len(P), f), dtype=np.int64), A])
        ok = np.all(np.sort(Apad, axis=1) == np.sort(B, axis=1), axis=1)
        if ok.any():
            v = int(m[ok].min())
            best = v if best is None else min(best, v)
    return best
for r in rows:
    n, b, w = int(r[0]), int(r[1]), int(r[2])
    t = time.time()
    B = min(w, CAP)
    best = search(b, B)
    if best is not None:
        res = f'EXACT a({n}) = {best}' + ('' if best == w else f'  (smaller than witness {w})')
    elif w <= CAP:
        res = f'EXACT a({n}) = {w}  (witness is least)'
    else:
        res = f'BOUND {CAP} < a({n}) <= {w}'
    print(f'{n} {b} {res}  [{time.time()-t:.0f}s]', flush=True)
