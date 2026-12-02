"""Exact a(n) search for OEIS A281189 in base b, up to bound N (inclusive).

Lemma (re-checked): a qualifying composite m has a prime factor >= b. (If every prime factor were < b,
the nonzero base-b digits of m would be exactly its prime factors, so m = product of its nonzero digits,
but that product is < m for m >= b; and m < b is a single digit, contradicting compositeness.)
So m = c * P with P the largest prime factor, P >= b, and c >= 2 built from primes <= P.
Since m <= N < b^D, m has at most D nonzero digits, so the prime factors of c contribute at most D-1.
Each cofactor c is checked against all primes P in [max(b, gpf(c)), N // c] in one vectorized pass.
Part of BBJumps (Binary Equation Paths + baseNJumper).
"""
import sys
import numpy as np

def run(b, N):
    D = 1
    while b ** D <= N:
        D += 1
    Pmax = N // 2
    sieve = np.ones(Pmax + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(Pmax ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0].astype(np.int64)
    del sieve
    Cmax = N // b
    spf = np.zeros(Cmax + 1, dtype=np.int64)
    for p in primes[primes <= int(Cmax ** 0.5) + 1]:
        s = spf[p * p::p]; s[s == 0] = p
    spf_l = spf.tolist()
    def nzd(x):
        out = []
        while x:
            x, d = divmod(x, b)
            if d:
                out.append(d)
        return out
    def digits_mat(arr, nd):
        cols = []
        for _ in range(nd):
            cols.append(arr % b); arr = arr // b
        return np.stack(cols, axis=1)
    found = []
    for c in range(2, Cmax + 1):
        fs = []; x = c
        while x > 1:
            p = spf_l[x] or x
            fs.append(p); x //= p
        F = []
        for p in fs:
            F += nzd(p)
            if len(F) > D - 1:
                break
        if len(F) > D - 1:
            continue
        lo = max(b, max(fs)); hi = N // c
        if lo > hi:
            continue
        i0 = np.searchsorted(primes, lo); i1 = np.searchsorted(primes, hi, side='right')
        if i0 >= i1:
            continue
        P = primes[i0:i1]
        m = P * c
        A = digits_mat(m, D)
        B = np.hstack([digits_mat(P, D), np.tile(np.array(F, dtype=np.int64), (len(P), 1))]) if F else digits_mat(P, D)
        f = B.shape[1] - D
        Apad = np.hstack([np.zeros((len(P), f), dtype=np.int64), A])
        ok = np.all(np.sort(Apad, axis=1) == np.sort(B, axis=1), axis=1)
        for v in m[ok].tolist():
            found.append(v)
    return sorted(set(found)), D

if __name__ == '__main__':
    b, N = int(sys.argv[1]), int(sys.argv[2])
    res, D = run(b, N)
    print(f'base {b}, bound {N} (at most {D} digits): {len(res)} qualifying composites; least = {res[0] if res else None}')
    print('first few:', res[:8])
