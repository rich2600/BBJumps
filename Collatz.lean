import Mathlib

/-!
# BBJumps and Collatz-type maps: what the carry calculus does and does not see

Copyright 2026 Rich Wagner. Licensed under the Apache License, Version 2.0.

Part of BBJumps. This file records, as theorems, the structure that the lefttosolve.com notes on the Collatz
family keep using, and the reason that structure cannot finish the problem.

For an odd constant `c`, the shortcut map is `T c n = n / 2` for even `n` and `(3 n + c) / 2` for odd `n`.
`c = 1` is the Collatz map; in BEP terms its odd step is `n + ⌈n/2⌉` (the ceil walk). `c = -1` is the `3n - 1`
map, whose odd step is `n + ⌊n/2⌋` (the floor walk).

* `odd_step_ceil`, `odd_step_floor` : the two odd steps are the BEP ceil and floor steps added to `n`
* `lift`          : **the 2-adic lift.** `T c^[k] (2^k q + r) = 3^(odds c k r) q + T c^[k] r`, for every odd `c`
* `parity_local`  : **locality.** The first `k` parities of the orbit of `n` depend only on `n mod 2^k`
* `dyadic_edge`   : `T c^[k+1] (2 n) = T c^[k] n` (the halving step used for stopping-time counts)
* `mirror`        : **the sign mirror.** `T (-c) (-n) = -(T c n)`: negation swaps the ceil and floor maps
* `floor_cycle`, `two_five_never_meet`, `floor_not_all_reach_one` : the floor map has the cycle `5 → 7 → 10 → 5`

Consequence, in words: `lift`, `parity_local` and `dyadic_edge` hold for `c = 1` and `c = -1` alike, and every
argument assembled only from them is true for both maps. Since the floor map has a second cycle, no such
argument can prove that every orbit of the ceil map reaches 1. The sign enters only through small cases.
-/

namespace BBJumps.Collatz

/-- The shortcut map with odd constant `c`: halve an even number, send an odd `n` to `(3 n + c) / 2`. -/
def T (c : ℤ) (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + c) / 2

/-- The number of odd terms among the first `k` terms of the orbit of `r`. -/
def odds (c : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, r => (if r % 2 = 0 then 0 else 1) + odds c k (T c r)

/-! ## The odd steps are the BEP walks -/

/-- The Collatz odd step is `n` plus one step of the BEP ceil walk. -/
theorem odd_step_ceil {n : ℕ} (h : n % 2 = 1) : (3 * n + 1) / 2 = n + (n + 1) / 2 := by omega

/-- The `3n - 1` odd step is `n` plus one step of the BEP floor walk. -/
theorem odd_step_floor {n : ℕ} (h : n % 2 = 1) : (3 * n - 1) / 2 = n + n / 2 := by omega

/-! ## The 2-adic lift -/

/-- One step on `2 m + r`: the multiple of 2 is halved on an even step and tripled-then-halved on an odd one. -/
theorem T_lift (c : ℤ) (hc : c % 2 = 1) (m r : ℤ) :
    T c (2 * m + r) = (if r % 2 = 0 then m else 3 * m) + T c r := by
  unfold T
  have e : (2 * m + r) % 2 = r % 2 := by omega
  rw [e]
  split_ifs with h
  · omega
  · omega

/-- **The 2-adic lift**: on the class `2^k q + r` the first `k` steps act affinely in `q`, with slope
`3^(number of odd steps)`. Holds for every odd `c`. -/
theorem lift (c : ℤ) (hc : c % 2 = 1) :
    ∀ (k : ℕ) (q r : ℤ), (T c)^[k] (2 ^ k * q + r) = 3 ^ (odds c k r) * q + (T c)^[k] r := by
  intro k
  induction k with
  | zero => intro q r; simp [odds]
  | succ k ih =>
    intro q r
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : (2 : ℤ) ^ (k + 1) * q + r = 2 * (2 ^ k * q) + r := by ring
    rw [e, T_lift c hc]
    by_cases h : r % 2 = 0
    · rw [if_pos h, ih]
      simp [odds, h]
    · rw [if_neg h, show 3 * ((2 : ℤ) ^ k * q) = 2 ^ k * (3 * q) by ring, ih]
      simp only [odds, if_neg h]
      ring

/-- **Locality**: for `j < k`, the parity of the `j`-th term of the orbit of `2^k q + r` is that of the
`j`-th term of the orbit of `r`. The first `k` parities depend only on the residue mod `2^k`. -/
theorem parity_local (c : ℤ) (hc : c % 2 = 1) {j k : ℕ} (hjk : j < k) (q r : ℤ) :
    (T c)^[j] (2 ^ k * q + r) % 2 = (T c)^[j] r % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + (d + 1) := ⟨k - j - 1, by omega⟩
  have e : (2 : ℤ) ^ (j + (d + 1)) * q + r = 2 ^ j * (2 ^ d * 2 * q) + r := by ring
  rw [e, lift c hc]
  have e2 : (3 : ℤ) ^ (odds c j r) * (2 ^ d * 2 * q) = 2 * (3 ^ (odds c j r) * 2 ^ d * q) := by ring
  rw [e2, add_comm, Int.add_mul_emod_self_left]

/-! ## The dyadic edge -/

/-- An even number is halved first: the orbit of `2 n` is the orbit of `n`, one step late. -/
theorem dyadic_edge (c : ℤ) (k : ℕ) (n : ℤ) : (T c)^[k + 1] (2 * n) = (T c)^[k] n := by
  rw [Function.iterate_succ_apply]
  congr 1
  unfold T
  have : (2 * n) % 2 = 0 := by omega
  rw [if_pos this]
  omega

/-- So `2 n` reaches a target exactly when `n` does, provided the target is not `2 n` itself. -/
theorem reach_double (c : ℤ) (n t : ℤ) (h : ∃ k, (T c)^[k] n = t) : ∃ k, (T c)^[k] (2 * n) = t := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [dyadic_edge, hk]⟩

/-! ## The sign mirror -/

/-- **The sign mirror**: negation carries the map with constant `c` to the map with constant `-c`. -/
theorem mirror (c : ℤ) (hc : c % 2 = 1) (n : ℤ) : T (-c) (-n) = -(T c n) := by
  unfold T
  have e : (-n) % 2 = n % 2 := by omega
  rw [e]
  split_ifs with h
  · omega
  · omega

theorem mirror_iter (c : ℤ) (hc : c % 2 = 1) (k : ℕ) (n : ℤ) :
    (T (-c))^[k] (-n) = -((T c)^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mirror c hc, ih]

/-! ## The floor map has a second cycle -/

/-- The cycle `5 → 7 → 10 → 5` of the `3n - 1` (floor) map. -/
theorem floor_cycle : T (-1) 5 = 7 ∧ T (-1) 7 = 10 ∧ T (-1) 10 = 5 := by
  refine ⟨by decide, by decide, by decide⟩

theorem floor_orbit_two (i : ℕ) : (T (-1))^[i] 2 = 2 ∨ (T (-1))^[i] 2 = 1 := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; decide
    · right; decide

theorem floor_orbit_five (j : ℕ) :
    (T (-1))^[j] 5 = 5 ∨ (T (-1))^[j] 5 = 7 ∨ (T (-1))^[j] 5 = 10 := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h]
    · right; left; decide
    · right; right; decide
    · left; decide

/-- Under the floor map the orbits of `2` and of `5 = 3 * 2 - 1` never meet. -/
theorem two_five_never_meet (i j : ℕ) : (T (-1))^[i] 2 ≠ (T (-1))^[j] 5 := by
  rcases floor_orbit_two i with h | h <;> rcases floor_orbit_five j with g | g | g <;>
    rw [h, g] <;> decide

/-- The floor map does not send every positive integer to 1. -/
theorem floor_not_all_reach_one : ¬ ∀ n : ℤ, 0 < n → ∃ k, (T (-1))^[k] n = 1 := by
  intro h
  obtain ⟨k, hk⟩ := h 5 (by norm_num)
  rcases floor_orbit_five k with g | g | g <;> rw [g] at hk <;> exact absurd hk (by decide)

/-- By the mirror, the Collatz map on the negative integers has the same second cycle:
the orbit of `-5` never reaches `-1`. -/
theorem collatz_neg_five (k : ℕ) : (T 1)^[k] (-5) ≠ -1 := by
  have h := mirror_iter (-1) (by decide) k 5
  simp only [neg_neg] at h
  rw [h]
  intro e
  rcases floor_orbit_five k with g | g | g <;> rw [g] at e <;> exact absurd e (by decide)

end BBJumps.Collatz
