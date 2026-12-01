/-
Copyright 2026 Rich Wagner. Licensed under the Apache License, Version 2.0.
Part of BBJumps.
-/
import Mathlib

/-!
# Carry freezing in any base, and for three summands

Generalises BBJumps principle 6 (`E_add`, stated there for base 3).

`Ed d n` reads the binary digits of `n` in base `d`.

* `Ed_add`        : `Ed d a + Ed d b = Ed d (a xor b) + 2 * Ed d (a and b)` for every `d`
* `Ed_add_three`  : the three-summand law
* `Ed_two`        : in base 2 nothing is frozen, `Ed 2 n = n`
* `Ed_disjoint`   : when `a and b = 0` the sum is again an image: `Ed d a + Ed d b = Ed d (a xor b)`

The identities hold for every `d`.  They describe an addition with no carry when the column sums fit in a digit:
`d ≥ 3` for two summands, `d ≥ 4` for three.
-/

namespace BBJumps.CarryFreezing

/-- Binary digits of `n` read in base `d`. -/
def Ed (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + d * Ed d ((n + 1) / 2)
decreasing_by omega

theorem Ed_digit (d m : ℕ) {x : ℕ} (hx : x < 2) : Ed d (2 * m + x) = x + d * Ed d m := by
  rcases Nat.eq_zero_or_pos (2 * m + x) with h | h
  · have hm : m = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hm hx0; simp [Ed]
  · obtain ⟨k, hk⟩ : ∃ k, 2 * m + x = k + 1 := ⟨2 * m + x - 1, by omega⟩
    rw [hk, Ed, ← hk, show (2 * m + x) % 2 = x by omega, show (2 * m + x) / 2 = m by omega]

/-- **Carry freezing, any base.** -/
theorem Ed_add (d : ℕ) : ∀ a b : ℕ, Ed d a + Ed d b = Ed d (a ^^^ b) + 2 * Ed d (a &&& b) := by
  intro a
  induction a using Nat.binaryRec with
  | zero => intro b; simp [Ed]
  | bit x m ih =>
    intro b
    induction b using Nat.binaryRec with
    | zero => simp [Ed]
    | bit y n _ =>
      rw [Nat.xor_bit, Nat.land_bit, Nat.bit_val, Nat.bit_val, Nat.bit_val, Nat.bit_val]
      have h := ih n
      cases x <;> cases y <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Bool.bne_false, Bool.bne_true, Bool.not_false,
          Bool.not_true, Bool.and_false, Bool.and_true] <;>
        rw [Ed_digit _ _ (by norm_num), Ed_digit _ _ (by norm_num), Ed_digit _ _ (by norm_num),
          Ed_digit _ _ (by norm_num)] <;> nlinarith [h]

/-- When the two numbers share no 1 bit, the sum of the images is the image of the sum. -/
theorem Ed_disjoint (d : ℕ) {a b : ℕ} (h : a &&& b = 0) : Ed d a + Ed d b = Ed d (a ^^^ b) := by
  have := Ed_add d a b
  rw [h] at this
  simpa [Ed] using this

/-- **Carry freezing for three summands.** -/
theorem Ed_add_three (d a b c : ℕ) :
    Ed d a + Ed d b + Ed d c =
      Ed d (a ^^^ b ^^^ c) + 2 * (Ed d ((a ^^^ b) &&& c) + Ed d (a &&& b)) := by
  have h1 := Ed_add d a b
  have h2 := Ed_add d (a ^^^ b) c
  omega

/-- In base 2 nothing is frozen. -/
theorem Ed_two : ∀ n : ℕ, Ed 2 n = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [Ed]
    · have e : n = 2 * (n / 2) + n % 2 := by omega
      rw [e, Ed_digit 2 (n / 2) (Nat.mod_lt _ (by norm_num)), ih (n / 2) (by omega)]
      omega

/-- The binary carry law is the base 2 case. -/
theorem add_eq_xor_add_two_mul_and (a b : ℕ) : a + b = (a ^^^ b) + 2 * (a &&& b) := by
  have := Ed_add 2 a b
  simpa [Ed_two] using this

end BBJumps.CarryFreezing
