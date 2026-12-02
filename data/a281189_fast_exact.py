"""Fast exact A281189 search (numba). Finds every qualifying composite m <= N in base b.

Split by the largest prime factor P of m, at T = b^2 (lemma: P >= b):
  regime A, P > T: m = c * P with c <= N / T, P >= max(T + 1, gpf(c)). Equal nonzero-digit multisets give equal
    digit sums, and a digit sum is congruent to the number mod (b - 1), so (c - 1) * P == S_c (mod b - 1), where S_c is
    the total digit sum of c's prime factors. P runs through that progression (odd terms only); digits are compared
    first, and survivors are checked for primality and full qualification afterwards.
  regime B, P <= T: m is T-smooth, and m has at most D prime factors (D = number of base-b digits of N), since each
    contributes at least one nonzero digit. A depth-first enumeration of prime multisets (nonincreasing) with
    product <= N and digit budget <= D covers it exhaustively.
Every reported m is re-verified with sympy (factorint) against the literal definition.
Part of BBJumps (Binary Equation Paths + baseNJumper).
"""
import sys, time
import numpy as np
import numba as nb
from sympy import isprime, factorint
from collections import Counter


@nb.njit(cache=True)
def nzdig(x, b, out, off):
    k = 0
    while x > 0:
        d = x % b
        x //= b
        if d != 0:
            out[off + k] = d
            k += 1
    return k


@nb.njit(cache=True)
def sort_small(a, n):
    for i in range(1, n):
        v = a[i]
        j = i - 1
        while j >= 0 and a[j] > v:
            a[j + 1] = a[j]
            j -= 1
        a[j + 1] = v


@nb.njit(cache=True)
def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


@nb.njit(cache=True)
def inv_mod(a, m):
    # modular inverse of a mod m (gcd(a,m)=1), m >= 1
    if m == 1:
        return 0
    t, nt, r, nr = 0, 1, m, a % m
    while nr != 0:
        q = r // nr
        t, nt = nt, t - q * nt
        r, nr = nr, r - q * nr
    if t < 0:
        t += m
    return t


@nb.njit(cache=True)
def regime_a(b, N, D, T, spf, out_m, maxout):
    Cmax = N // (T + 1)
    q = b - 1
    nout = 0
    md = np.empty(64, np.int64)
    pd = np.empty(64, np.int64)
    fd = np.empty(64, np.int64)
    for c in range(2, Cmax + 1):
        # factor c, collect nonzero digits of its prime factors
        x = c
        f = 0
        S = 0
        g_pf = 1
        bad = False
        while x > 1:
            p = spf[x]
            if p == 0:
                p = x
            x //= p
            if p > g_pf:
                g_pf = p
            k = nzdig(p, b, fd, f)
            for t in range(k):
                S += fd[f + t]
            f += k
            if f > D - 1:
                bad = True
                break
        if bad:
            continue
        lo = T + 1
        if g_pf > lo:
            lo = g_pf
        hi = N // c
        if lo > hi:
            continue
        a = (c - 1) % q
        g = gcd(a, q) if a != 0 else q
        if S % g != 0:
            continue
        mod = q // g
        if mod == 1:
            r = 0
        else:
            r = ((S // g) % mod) * inv_mod((a // g) % mod, mod) % mod
        # combine with P odd
        if mod % 2 == 0:
            if r % 2 == 0:
                continue
            step = mod
            r0 = r
        else:
            step = 2 * mod
            r0 = r if r % 2 == 1 else r + mod
        start = lo + ((r0 - lo) % step)
        P = start
        while P <= hi:
            m = c * P
            km = nzdig(m, b, md, 0)
            kp = nzdig(P, b, pd, 0)
            if km == kp + f:
                for t in range(f):
                    pd[kp + t] = fd[t]
                sort_small(md, km)
                sort_small(pd, km)
                ok = True
                for t in range(km):
                    if md[t] != pd[t]:
                        ok = False
                        break
                if ok:
                    out_m[nout] = m
                    nout += 1
                    if nout >= maxout:
                        return nout
            P += step
    return nout


@nb.njit(cache=True)
def rec_b(maxidx, prod, used, hasbig, depth, primes, pdig, pcnt, b, N, D, buf, out_m, nout, maxout):
    # extend with primes of index <= maxidx (nonincreasing); first index with prod * p <= N
    lim = N // prod
    hi = maxidx
    # binary search largest i <= maxidx with primes[i] <= lim
    if primes[0] > lim:
        return nout
    lo_i = 0
    if primes[hi] > lim:
        l, r = 0, hi
        while l < r:
            mid = (l + r + 1) // 2
            if primes[mid] <= lim:
                l = mid
            else:
                r = mid - 1
        hi = l
    md = np.empty(64, np.int64)
    sb = np.empty(64, np.int64)
    for i in range(hi, lo_i - 1, -1):
        p = primes[i]
        c = pcnt[i]
        if used + c > D:
            continue
        for t in range(c):
            buf[used + t] = pdig[i, t]
        np2 = prod * p
        u2 = used + c
        hb = hasbig or p >= b
        if depth + 1 >= 2 and hb:
            km = nzdig(np2, b, md, 0)
            if km == u2:
                for t in range(u2):
                    sb[t] = buf[t]
                sort_small(md, km)
                sort_small(sb, km)
                ok = True
                for t in range(km):
                    if md[t] != sb[t]:
                        ok = False
                        break
                if ok:
                    out_m[nout] = np2
                    nout += 1
                    if nout >= maxout:
                        return nout
        nout = rec_b(i, np2, u2, hb, depth + 1, primes, pdig, pcnt, b, N, D, buf, out_m, nout, maxout)
        if nout >= maxout:
            return nout
    return nout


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


def search(b, N):
    D = 1
    while b ** D <= N:
        D += 1
    T = b * b
    Cmax = N // (T + 1)
    L = max(Cmax, T) + 1
    spf = np.zeros(L + 1, np.int64)
    for i in range(2, int(L ** 0.5) + 1):
        if spf[i] == 0:
            s = spf[i * i::i]
            s[s == 0] = i
    maxout = 1 << 20
    out = np.empty(maxout, np.int64)
    na = regime_a(b, N, D, T, spf, out, maxout)
    hits = set(int(v) for v in out[:na])
    primes = np.array([p for p in range(2, T + 1) if spf[p] == 0], np.int64)
    pdig = np.zeros((len(primes), 16), np.int64)
    pcnt = np.zeros(len(primes), np.int64)
    tmp = np.empty(64, np.int64)
    for i, p in enumerate(primes):
        k = 0
        x = int(p)
        while x:
            x, d = divmod(x, b)
            if d:
                pdig[i, k] = d
                k += 1
        pcnt[i] = k
    buf = np.empty(64, np.int64)
    out2 = np.empty(maxout, np.int64)
    nb_ = rec_b(len(primes) - 1, 1, 0, False, 0, primes, pdig, pcnt, b, N, D, buf, out2, 0, maxout)
    hits |= set(int(v) for v in out2[:nb_])
    good = sorted(m for m in hits if qualifies(b, m))
    return good, (na, nb_)


if __name__ == '__main__':
    b, N = int(sys.argv[1]), int(float(sys.argv[2]))
    t = time.time()
    good, (na, nbb) = search(b, N)
    print(f'base {b} bound {N}: {len(good)} qualifying; least = {good[0] if good else None}; '
          f'candidates A={na} B={nbb}; {time.time() - t:.0f}s', flush=True)
