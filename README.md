# BBJumps

**The carry calculus of base jumps and Binary Equation Paths**, with machine-checked lemmas in Lean 4.

BBJumps joins two earlier projects into one theory:

- **Binary Equation Paths (BEP)** ([bepCreator/ndd](https://github.com/bepCreator/ndd)): the floor walk
  `n ↦ ⌊n/2⌋`, the ceil walk `n ↦ ⌈n/2⌉`, and the orbital step `x ↦ x xor 2x`;
- **baseNJumper** ([rich2600/baseNJumper](https://github.com/rich2600/baseNJumper)): reading the base `B`
  digits of `n` in a smaller base `N`.

**What this is:** a unifying framework with proved lemmas, plus two counting principles that have already
carried complete machine-checked proofs of OEIS problems.
**What this is not:** a solution to any famous open problem. See "Limits" below.

## The idea: everything is about carries

Each of the three maps is an arithmetic operation with its carries either removed or made visible.

| Map | Plain arithmetic | Carry role |
|---|---|---|
| floor walk `f(n) = ⌊n/2⌋` | divide by 2 | none: it reads binary digits directly |
| ceil walk `g(n) = ⌈n/2⌉` | divide by 2, rounding up | the +1 carries through trailing 1 bits; `g` is `f` shifted by one |
| orbital `D(x) = x xor 2x` | `3x = x + 2x` | `D` is `3x` with every binary carry deleted |
| base jump `reinterpret B N` | `ofDigits N (digits B n)` | additive exactly when base `B` addition has no carries |
| Kummer | `C(n+k, k)` | `v_p` counts the base `p` carries of `n + k` |

## The principles (all proved in [`BBJumps.lean`](BBJumps.lean))

### 1. Walk-digit duality

The floor walk strips binary digits, and the ceil walk is the floor walk conjugated by `n ↦ n - 1`:

```
f^k(n) = ⌊n / 2^k⌋                         (floor_iter)
g(n)   = f(n - 1) + 1                      (ceil_conj)
g^k(n) = ⌊(n - 1) / 2^k⌋ + 1               (ceil_iter)
```

So the floor path of `n` reads the bits of `n` (`floor_parity`), and the ceil path of `n` reads the
**complemented bits of `n - 1`** (`ceil_parity`). The floor walk reaches 1 in exactly `⌊log₂ n⌋` steps
(`floor_reaches_one`), the ceil walk in exactly `⌈log₂ n⌉` steps (`ceil_reaches_one`). These are the BEP
step-count claims, now as Lean theorems.

### 2. The orbital carry law

Binary addition splits as `a + b = (a xor b) + 2 (a and b)` (`add_eq_xor_add_two_mul_and`). With `b = 2a`:

```
3x = D(x) + 2 (x and 2x)                   (three_mul_eq_orbital_add_carry)
D(x) = 3x  ⟺  x and 2x = 0                 (orbital_eq_three_mul_iff)
```

The orbital step is the `3x` of Collatz-type maps with the carries removed, and it agrees with `3x` exactly on
the **Fibbinary numbers** (no two adjacent 1 bits). This is the precise sense in which "the carries are the whole
problem" for `3x + 1`-type questions: the carry term `x and 2x` is the only nonlinear part.

### 3. The jump-carry bridge

Write `NoCarry B a b` when every base `B` digit sum of `a` and `b` stays below `B`. Then

```
reinterpret B N (a + b) = reinterpret B N a + reinterpret B N b      (reinterpret_add_of_noCarry)
```

and Kummer's theorem counts the carries that break this (`kummer_carries`, from Mathlib):

```
(p - 1) v_p(C(n+k, k)) = s_p(k) + s_p(n) - s_p(n + k)
```

Together with baseNJumper's `not_dvd_centralBinom_iff_digitsBelow`, this says: **a base jump is a ring map on
the carry-free world, and `p`-divisibility of binomials measures the distance from it.**

### 4. BEP locality

```
2^K ∣ x,  0 < i < 2^K   ⟹   v₂(x + i) = v₂(i)                       (v2_add)
```

The first run of the floor walk near a deep multiple of `2^K` looks exactly as it does near 0. Consequence used
in practice: every window of length `n` of a sequence defined by `v₂`-data recurs at a start below
`6 · 2^K` once `n + 2 ≤ 2^K` (only one deep multiple is visible, through its parity of `v₂` and whether it is a
power of 2). That turns statements about all windows into finite checks.

### 5. The halving recursion principle

```
F(2M) = F(M),  F(2M+1) = F(M)  for M ≥ 2
  ⟹  F(2^m + q) = F(2) if q < 2^(m-1), else F(3)                  (halving_recursion)
```

A count that is invariant under the floor walk on its argument is decided by the two leading bits.

### 6. Carry freezing (the jump hybrid)

Let `E` read the binary digits of `n` in base 3 (baseNJumper's `expand 3 2`) and `R` read base 3 digits in base 2
(`reinterpret 3 2`). Adding two `E`-images in base 3 never carries: a column with two 1 bits becomes the digit 2
and the carry is **frozen** in place. `R` then performs the carries:

```
E(a) + E(b) = E(a xor b) + 2 E(a and b)     (no base 3 carry)          (E_add)
R(E(a) + E(b)) = a + b                      (carry resolution)         (R_E_add)
R(E(a)) = a                                                            (R_E)
4 E(x) = E(D x) + 2 E(x and 2x)             (the orbital, frozen)      (E_orbital)
```

The binary carry law of principle 2 is the image of the frozen base 3 law under `R`: **a base jump down is a carry
resolution map, a base jump up is a carry-freezing embedding.** In the frozen world the orbital step is
multiplication by 4. This is the binary case of Kronecker substitution (numbers as digit polynomials evaluated at
a base), read through BEP.

### 7. The halving principle from any base

```
F(2M) = F(M) = F(2M+1) for M ≥ M₀   ⟹   F(L) = F(⌊L / 2^k⌋) whenever ⌊L / 2^k⌋ ≥ M₀      (halving_from)
```

### 8. Jump congruences, and what the maps say about primes

```
reinterpret B N n ≡ n                  (mod B - N)                    (reinterpret_modEq_sub)
reinterpret B N n ≡ s_B(n)             (mod N - 1)                    (reinterpret_modEq_digit_sum)
```

**Primes, measured.** For 60,000 primes and 40,000 odd composites in [10^6, 10^7] we asked how often the image
under each map is prime, against a prediction corrected for divisibility by every prime q ≤ 47 (Hardy-Littlewood
local factors). Ratio of observed to predicted:

| map | prime inputs | composite inputs |
|---|---|---|
| `E` (binary read in base 3) | 1.014 | 0.998 |
| orbital `D(n) = n xor 2n` | 1.000 | 1.018 |
| `reinterpret 10 9` | 1.000 | 0.991 |
| Gray code `n xor (n >> 1)` | 1.001 | 1.023 |
| BEP ceil complement (`2^L - n`) | 0.988 | 1.011 |
| minimal-base jump, inputs without a digit 9 | 0.993 | 0.978 |
| identity (control) | 1.963 | 0.000 |

Raw (uncorrected) rates do differ, sometimes by a factor of 4, but every difference is a jump congruence
(`E(n)` is never a multiple of 3 for odd `n`; `reinterpret 10 9` keeps the last digit mod 3; a number with a
digit 9 jumps to itself). Over GF(2) the orbital view gives the same verdict: the binary digit polynomial of a prime
is irreducible with probability 0.188, of a comparable composite 0.182 (within one standard error).
**Conclusion: after the jump congruences, primality of `n` and of its image are independent**, as the Cramér
and Hardy-Littlewood models predict. No separate prime theory was warranted.

**The structural link that does exist** is classical. The first run of the floor walk of `N` is `v₂(N + 1)` and
the first run of the ceil walk is `v₂(N - 1)`: they are the 2-parts used by the two families of primality
certificates. Ceil-heavy numbers `k·2^m + 1` (`k < 2^m`) are the Proth numbers (Pocklington, Pépin for Fermat
numbers); floor-heavy numbers `k·2^m - 1` are the Riesel and Mersenne numbers (Lucas-Lehmer, in Mathlib as
`LucasLehmer`). The open question MSE 4887134 (is `3·2^k + 1` prime iff `2^(N-1) ≡ 1 mod N`?) lives exactly in
the ceil-heavy family.

### 9. Cohn's irreducibility criterion (`Cohn.lean`)

```
digitPoly b n := ∑ dᵢ Xⁱ          where n = ∑ dᵢ bⁱ (base-b digits)
(digitPoly b n).eval N = reinterpret b N n                       (digitPoly_eval)
2 ≤ b, p prime, b ≤ p  →  Irreducible (digitPoly b p) in ℤ[X]     (cohn_all)
```

A baseNJumper jump is evaluation of the digit polynomial, and **a prime's digit polynomial
is irreducible** in every base `b ≥ 2`. So the jump images of a prime, `reinterpret b N p`, are all values
of one irreducible polynomial. This is A. Cohn's criterion (Pólya–Szegő), proved here along the lines
of M. Ram Murty, *Prime numbers and irreducible polynomials* (Amer. Math. Monthly 109, 2002):

1. Root bound (`sum_ne_zero`): if the coefficients are in `[0, b-1]`, every complex root `α` has `Re α < 0` or
   `|α| < b - 1`. The top two terms satisfy `|aₙz + aₙ₋₁| ≥ |z|` when `Re z ≥ 0`. The rest is a geometric
   sum below `|z|ⁿ - |z|`.
2. So `|b - α| > 1`, and a nonconstant factor `g` has `|g(b)| = |lc g| ∏ |b - α| > 1` (`factor_eval`).
3. `p = g(b) h(b)` is prime, so one factor is constant; it divides the leading digit `< p`, so it is `±1`.

The general form `irreducible_of_eval_prime` only needs coefficients in `[0, b-1]`, not actual digits.
**Base 2** (Brillhart–Filaseta–Odlyzko, `cohn_two`): with digits `0, 1` the roots may lie near `2`, so step 1
becomes `Re α < 3/2` (`two_sum_ne_zero`). For `Re z ≥ 3/2`, `|z² + az + c| ≥ (17/18)|z|²` comes from
`N²/18 + x² - y² = (N - 9)²/18 + 2x² - 9/2 ≥ 0` with `N = |z|²`, and `17 r² (r - 1) ≥ 18` controls the tail.
Then `|2 - α| > |1 - α|` for every root, so `|g(2)| > |g(1)| ≥ 1` (here `g(1)` divides `f(1)`, the count of
ones, which is not zero).
As far as we know, Cohn's criterion is not in Mathlib (checked against the Mathlib pinned in `lean-toolchain`).

## The Toeplitz complexity theorem (BEP form)

Call `c` a **σ-Toeplitz word** if `c(2k+1) = α` for `k ≥ 1` and `c(2k) = σ(c(k))` for a permutation `σ` of a finite
alphabet (optionally with marked letters at the powers of 2). Let `RS(L)` count the length `L` factors with two
different right extensions.

> **Theorem.** `RS(2M) = RS(2M+1) = RS(M)` for all `M ≥ M₀` (a small constant). Hence `RS(L)` is constant along
> BEP floor-walk orbits of `L` (principle 7), and the subword complexity `p(n)` is piecewise linear on dyadic
> blocks, with a closed form computed from finitely many base values.

Why: factors of length ≥ 4 know the parity of their start (odd positions carry the constant `α`); an even-start
factor of length `2M` decodes, through `σ⁻¹` on the even positions, to a factor of length `M`, an odd-start factor
of length `2M+1` likewise, and the other parity classes have a forced next letter `α`, so they are never right
special. Marked letters add a left partial letter and a right observation, which splits `RS` into four refined
counts with the same halving behaviour.

Status, stated precisely:

- **Proved in Lean** for the block word of A400826 (the marked word `c(j) = (v₂(j) mod 2, [j power of 2])`, four
  refined counts), as part of the complete A401524 proof in
  [`Applications/A401524.lean`](Applications/A401524.lean).
- **Verified numerically** (factors up to length 40 over 2^18 letters) for the period-doubling word (recovering its
  known complexity, OEIS A275202), for σ a 3-cycle or a 4-cycle, for σ a transposition, and for other choices of
  `α`. A general Lean proof for arbitrary σ follows the same four halving bijections and is future work.

## Applications

- [`Applications/A401524.lean`](Applications/A401524.lean): complete proof of the closed formula for **OEIS
  A401524**: `a(1..3) = 3, 7, 11`, and for `n = 2^m + q` (`m ≥ 2`, `q < 2^m`): `a(n) = 2^(m+2)` if `q = 0`,
  `2^(m+2) + 5q + 1` if `q < 2^(m-1)`, `5·2^m + 3q - 1` otherwise. Standalone (`import Mathlib`), no `sorry`,
  axioms `propext`, `Classical.choice`, `Quot.sound` only. (lefttosolve.com merged a different statement for this
  problem, so the proof is published here.)

## Where the principles were used

- **OEIS A401524** (subword complexity of A400826): complete Lean proof of the closed formula. The block
  sequence `c(j) = (v₂(j) mod 2, [j power of 2])` satisfies `c(2k+1) = (0,0)`, `c(2k) = flip c(k)`;
  windows of length ≥ 4 know their parity; the four refined right-special counts obey the halving recursion
  (principle 5) with bases checked by `decide` after BEP locality (principle 4) made them finite.
- **OEIS A006946**, step R2.H2.R1.H1 (independence numbers of de Bruijn graphs, orders 3 to 17): the orbital
  view (rotation orbits are odd cycles) plus a gap-counting identity, with Lichiardopol's forcing chain for the
  final `+1`. Submitted to lefttosolve.com as PR #173001.

## Limits

- The framework gives no handle on single-orbit digit problems (powers of 2 in base 3, Erdős 406, Graham's
  `C(2n, n)` coprime to 105). It states them cleanly; it does not prove them.
- It has no bearing on geometric or analytic problems such as Erdős 827, Erdős 402, or Poincaré.
- `reinterpret_add_of_noCarry` and the walk theorems are elementary; the value is in combining them, not in
  any single lemma.

## How it was checked

- One file, [`BBJumps.lean`](BBJumps.lean), `import Mathlib` only, no string literals, no `#` commands.
- Compiled with Lean `v4.33.1` against Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` (the revision
  pinned by google-deepmind/formal-conjectures at `9097e2f90e66`, used by lefttosolve.com).
- No `sorry`. `#print axioms` for the main theorems reports only `propext`, `Classical.choice`, `Quot.sound`.
- Limit: compiled as a single file in that environment; `lake build` from a fresh clone has not been run.

```
lake exe cache get
lake build
```

## Using it in a lefttosolve.com proof

Proof files there may import only their statement module and Mathlib, so copy the definitions and lemmas you need
into your proof file inside a namespace (keep the licence notice).

## Licence

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
