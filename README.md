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
