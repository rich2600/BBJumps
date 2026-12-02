import Mathlib

/-!
# OEIS A281189 beyond the b-file: base 152 (n = 76) and base 278 (n = 139)

Part of BBJumps (Binary Equation Paths + baseNJumper). A281189(n) is the first composite whose nonzero
base-`2n` digits are those of its prime factors, with multiplicity; the conjecture is that it always
exists. The OEIS b-file stops at `n = 75` with "`a(76) > 2^27`".

* `case_76`: `m = 121705218051 = 3 * (76 * 152^4 + 1)`, base-152 digits `1, 76, 0, 0, 0, 3`
  (the construction `q (d b^k + 1)` with `d (q - 1) = b`).
* `case_139`: `m = 494323337 = 23 * 139 * 154621`, base-278 digits `23, 2, 53, 139`. Base 278 is the
  only even base up to 300 that the published constructions miss (exponents up to 30 tried).

`nz` and `SameDigits` are copied verbatim from the lefttosolve statement `OMA.S_oeis_a281189`.
Primality is proved by `norm_num` (no `native_decide`); axioms `propext`, `Classical.choice`,
`Quot.sound`. Witnesses for every `n = 76..150` are in `data/a281189_witnesses.txt`, re-checked by
`data/a281189_check.py`. These are upper bounds on `a(n)`, not necessarily the least values.
-/

namespace BBJumps.A281189

/-- The multiset of nonzero base-`b` digits of `m` (verbatim from the site statement). -/
def nz (b m : ℕ) : Multiset ℕ := ((Nat.digits b m).filter (· ≠ 0) : Multiset ℕ)

/-- Verbatim from the site statement. -/
def SameDigits (b m : ℕ) : Prop := nz b m = ((Nat.primeFactorsList m).map (nz b)).sum

set_option maxRecDepth 100000 in
lemma p_prime : Nat.Prime 40568406017 := by norm_num

lemma factors : List.Perm [3, 40568406017] (Nat.primeFactorsList 121705218051) :=
  Nat.primeFactorsList_unique (by norm_num) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Nat.prime_three
    · exact p_prime)

lemma digits_m : Nat.digits 152 121705218051 = [3, 0, 0, 0, 76, 1] := by norm_num
lemma digits_p : Nat.digits 152 40568406017 = [1, 0, 0, 0, 76] := by norm_num
lemma digits_3 : Nat.digits 152 3 = [3] := by norm_num

/-- **A281189 holds at `n = 76`**: a composite with the same nonzero base-152 digits as its prime
factors exists. -/
theorem case_76 : ∃ m : ℕ, 1 < m ∧ ¬ m.Prime ∧ SameDigits (2 * 76) m := by
  refine ⟨121705218051, by norm_num, ?_, ?_⟩
  · rw [show (121705218051 : ℕ) = 3 * 40568406017 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show 2 * 76 = 152 by rfl, SameDigits, ← (List.Perm.map (nz 152) factors).sum_eq]
    simp only [nz, digits_m, digits_p, digits_3, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    decide

/-! ## n = 139 (base 278): `494323337 = 23 * 139 * 154621`, base-278 digits `23, 2, 53, 139`;
`154621` has digits `2, 0, 53`. Found by a multiplier search (23·139 times a prime), after the
three published constructions failed in this base for all exponents tried. -/

lemma factors_139 : List.Perm [23, 139, 154621] (Nat.primeFactorsList 494323337) :=
  Nat.primeFactorsList_unique (by norm_num) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num)

theorem case_139 : ∃ m : ℕ, 1 < m ∧ ¬ m.Prime ∧ SameDigits (2 * 139) m := by
  refine ⟨494323337, by norm_num, ?_, ?_⟩
  · rw [show (494323337 : ℕ) = 23 * 21492319 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show 2 * 139 = 278 by rfl, SameDigits, ← (List.Perm.map (nz 278) factors_139).sum_eq]
    have h1 : Nat.digits 278 494323337 = [139, 53, 2, 23] := by norm_num
    have h2 : Nat.digits 278 154621 = [53, 0, 2] := by norm_num
    have h3 : Nat.digits 278 23 = [23] := by norm_num
    have h4 : Nat.digits 278 139 = [139] := by norm_num
    simp only [nz, h1, h2, h3, h4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    decide

end BBJumps.A281189
