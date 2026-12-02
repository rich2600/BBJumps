import Mathlib

/-!
# The Half-Fibonacci sequence (OEIS A120424): parity patterns and the run-length law

Copyright 2026 Rich Wagner. Licensed under the Apache License, Version 2.0.

Part of BBJumps. `f x = x / 2` for even `x` and `x` for odd `x`; `a 0 = 1`, `a 1 = 3`,
`a (n + 2) = f (a (n + 1)) + f (a n)`. These are the definitions of
`FormalConjectures/OEIS/120424.lean` (google-deepmind/formal-conjectures), repeated here so that the file
needs only Mathlib. The same proofs compile against the upstream module unchanged.

The open conjecture (A120424, conjecture 1) says the density of even terms is 1/2. This file proves:

* `no_two_mult_four`  : no two consecutive terms are both divisible by 4
* `no_odd_odd_odd`    : three consecutive odd terms never occur
* `no_even_odd_even`  : the pattern even, odd, even never occurs
* `even_count_lower`  : `n ≤ 3 * evens n + 2`, so at least a third of the terms are even
* `run_length`        : after two consecutive odd terms whose difference is exactly divisible by `2 ^ v`,
                        the next `v` terms are even and the one after is odd

So the parity word is a sequence of blocks `O O E^v` with `v = v₂(difference of the odd pair)`, and
density 1/2 is equivalent to the average of `v` along the orbit being 2. That average is not proved here.
The method is BEP locality run backwards: low binary digits determine the next low binary digits, and the
descent ends at the odd seed.
-/

namespace BBJumps.HalfFib

/-- Halve even numbers, leave odd numbers unchanged. -/
def f (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x

/-- The Half-Fibonacci sequence starting with 1, 3. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => f (a (n + 1)) + f (a n)

theorem f_even {x : ℕ} (h : x % 2 = 0) : f x = x / 2 := by
  unfold f; rw [if_pos h]

theorem f_odd {x : ℕ} (h : x % 2 = 1) : f x = x := by
  unfold f; rw [if_neg (by omega)]

theorem a_rec (n : ℕ) : a (n + 2) = f (a (n + 1)) + f (a n) := rfl

/-- No two consecutive terms are both divisible by 4. -/
theorem no_two_mult_four : ∀ i : ℕ, ¬ (a i % 4 = 0 ∧ a (i + 1) % 4 = 0) := by
  intro i
  induction i with
  | zero => rintro ⟨h, _⟩; simp [a] at h
  | succ i ih =>
    rintro ⟨h1, h2⟩
    apply ih
    refine ⟨?_, h1⟩
    have h2 : a (i + 2) % 4 = 0 := h2
    have hr : a (i + 2) = f (a (i + 1)) + f (a i) := a_rec i
    have e1 : f (a (i + 1)) = a (i + 1) / 2 := f_even (by omega)
    rw [e1] at hr
    rcases Nat.mod_two_eq_zero_or_one (a i) with h | h
    · rw [f_even h] at hr
      omega
    · rw [f_odd h] at hr
      omega

/-- Three consecutive odd terms never occur. -/
theorem no_odd_odd_odd (n : ℕ) : ¬ (a n % 2 = 1 ∧ a (n + 1) % 2 = 1 ∧ a (n + 2) % 2 = 1) := by
  rintro ⟨h0, h1, h2⟩
  have hr := a_rec n
  rw [f_odd h1, f_odd h0] at hr
  omega

/-- The pattern even, odd, even never occurs. -/
theorem no_even_odd_even (k : ℕ) : ¬ (a k % 2 = 0 ∧ a (k + 1) % 2 = 1 ∧ a (k + 2) % 2 = 0) := by
  rintro ⟨hE, hO, hE2⟩
  rcases k with _ | _ | j
  · simp [a] at hE
  · simp [a] at hE
  · -- w = a j, x = a (j+1), E = a (j+2), O = a (j+3), a (j+4) even
    have hE : a (j + 2) % 2 = 0 := hE
    have hO : a (j + 3) % 2 = 1 := hO
    have hE2 : a (j + 4) % 2 = 0 := hE2
    have r4 : a (j + 4) = f (a (j + 3)) + f (a (j + 2)) := a_rec (j + 2)
    have r3 : a (j + 3) = f (a (j + 2)) + f (a (j + 1)) := a_rec (j + 1)
    have r2 : a (j + 2) = f (a (j + 1)) + f (a j) := a_rec j
    rw [f_odd hO, f_even hE] at r4
    rw [f_even hE] at r3
    apply no_two_mult_four j
    rcases Nat.mod_two_eq_zero_or_one (a (j + 1)) with hx | hx
    · rw [f_even hx] at r3 r2
      rcases Nat.mod_two_eq_zero_or_one (a j) with hw | hw
      · rw [f_even hw] at r2
        constructor <;> omega
      · rw [f_odd hw] at r2
        omega
    · rw [f_odd hx] at r3
      omega

/-- The number of even terms among the first `n`. -/
def evens (n : ℕ) : ℕ := ((Finset.range n).filter (fun k => a k % 2 = 0)).card

theorem evens_mono {m n : ℕ} (h : m ≤ n) : evens m ≤ evens n := by
  unfold evens
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨by omega, hk.2⟩

/-- Every block of three consecutive terms contains an even one, so the first `3 m` terms contain at
least `m` even terms. -/
theorem evens_three_mul (m : ℕ) : m ≤ evens (3 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hex : ∃ j, 3 * m ≤ j ∧ j < 3 * m + 3 ∧ a j % 2 = 0 := by
      by_contra hc
      apply no_odd_odd_odd (3 * m)
      refine ⟨?_, ?_, ?_⟩
      · by_contra h; exact hc ⟨3 * m, by omega, by omega, by omega⟩
      · by_contra h; exact hc ⟨3 * m + 1, by omega, by omega, by omega⟩
      · by_contra h; exact hc ⟨3 * m + 2, by omega, by omega, by omega⟩
    obtain ⟨j, hj1, hj2, hj3⟩ := hex
    have hsub : insert j ((Finset.range (3 * m)).filter (fun k => a k % 2 = 0)) ⊆
        (Finset.range (3 * (m + 1))).filter (fun k => a k % 2 = 0) := by
      intro k hk
      rw [Finset.mem_insert] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hk with rfl | hk
      · exact ⟨by omega, hj3⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨by omega, hk.2⟩
    have hnot : j ∉ (Finset.range (3 * m)).filter (fun k => a k % 2 = 0) := by
      intro h
      rw [Finset.mem_filter, Finset.mem_range] at h
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    unfold evens at ih ⊢
    omega

/-- At least a third of the terms are even: `n ≤ 3 * evens n + 2`. -/
theorem even_count_lower (n : ℕ) : n ≤ 3 * evens n + 2 := by
  have h1 := evens_three_mul (n / 3)
  have h2 : evens (3 * (n / 3)) ≤ evens n := evens_mono (by omega)
  omega

/-! ## The run-length law -/

/-- The invariant along an even run, for any sequence obeying the Half-Fibonacci recurrence. -/
theorem run_invariant (g : ℕ → ℕ) (hg : ∀ k, g (k + 2) = f (g (k + 1)) + f (g k))
    (h0 : g 0 % 2 = 1) (h1 : g 1 % 2 = 1) (v : ℕ) (hv : (2 : ℤ) ^ v ∣ (g 1 : ℤ) - g 0) :
    ∀ k, k ≤ v → (∀ i, 1 ≤ i → i ≤ k → g (i + 1) % 2 = 0) ∧
      (2 : ℤ) ^ k * ((f (g (k + 1)) : ℤ) - (f (g k) : ℤ)) = (-1) ^ k * ((g 1 : ℤ) - g 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i h1' h2' => by omega, ?_⟩
    rw [f_odd h1, f_odd h0]
    simp
  | succ k ih =>
    intro hk
    obtain ⟨hev, hE⟩ := ih (by omega)
    have hrec := hg k
    -- 2^(k+1) divides the difference, hence 2 divides T1 - T0
    have hdiv : (2 : ℤ) ^ (k + 1) ∣ (g 1 : ℤ) - g 0 := dvd_trans (pow_dvd_pow 2 hk) hv
    have hdiv2 : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ k * ((f (g (k + 1)) : ℤ) - (f (g k) : ℤ)) := by
      rw [hE]
      exact Dvd.dvd.mul_left hdiv _
    have h2 : (2 : ℤ) ∣ (f (g (k + 1)) : ℤ) - (f (g k) : ℤ) := by
      rw [pow_succ] at hdiv2
      exact (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).mp hdiv2
    obtain ⟨c, hc⟩ := h2
    have hsum : ((g (k + 2) : ℕ) : ℤ) = (f (g (k + 1)) : ℤ) + (f (g k) : ℤ) := by
      rw [hrec]; push_cast; ring
    have heven : g (k + 2) % 2 = 0 := by omega
    refine ⟨?_, ?_⟩
    · intro i hi1 hi2
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact hev i hi1 (by omega)
      · have : i = k + 1 := by omega
        subst this
        exact heven
    · have hT2 : (2 : ℤ) * (f (g (k + 2)) : ℤ) = (f (g (k + 1)) : ℤ) + (f (g k) : ℤ) := by
        rw [f_even heven, ← hsum]
        omega
      have e1 : (2 : ℤ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have e2 : (-1 : ℤ) ^ (k + 1) = (-1) ^ k * (-1) := pow_succ (-1) k
      rw [e1, e2]
      linear_combination (2 : ℤ) ^ k * hT2 - hE

/-- The run-length law for any sequence obeying the recurrence. -/
theorem run_length_general (g : ℕ → ℕ) (hg : ∀ k, g (k + 2) = f (g (k + 1)) + f (g k))
    (h0 : g 0 % 2 = 1) (h1 : g 1 % 2 = 1) (v : ℕ) (hv : (2 : ℤ) ^ v ∣ (g 1 : ℤ) - g 0)
    (hv' : ¬ (2 : ℤ) ^ (v + 1) ∣ (g 1 : ℤ) - g 0) :
    (∀ i, 1 ≤ i → i ≤ v → g (i + 1) % 2 = 0) ∧ g (v + 2) % 2 = 1 := by
  obtain ⟨hev, hE⟩ := run_invariant g hg h0 h1 v hv v (le_refl v)
  refine ⟨hev, ?_⟩
  by_contra hodd
  have heven : g (v + 2) % 2 = 0 := by omega
  have hrec := hg v
  have hsum : ((g (v + 2) : ℕ) : ℤ) = (f (g (v + 1)) : ℤ) + (f (g v) : ℤ) := by
    rw [hrec]; push_cast; ring
  have h2 : (2 : ℤ) ∣ (f (g (v + 1)) : ℤ) - (f (g v) : ℤ) := by
    refine ⟨((g (v + 2) : ℕ) : ℤ) / 2 - (f (g v) : ℤ), ?_⟩
    omega
  apply hv'
  have hsq : ((-1 : ℤ)) ^ v * (-1) ^ v = 1 := by
    rw [← mul_pow]; norm_num
  have hD : (g 1 : ℤ) - g 0 = (-1) ^ v * ((2 : ℤ) ^ v * ((f (g (v + 1)) : ℤ) - (f (g v) : ℤ))) := by
    rw [hE, ← mul_assoc, hsq, one_mul]
  rw [hD, pow_succ]
  exact Dvd.dvd.mul_left (mul_dvd_mul_left _ h2) _

/-- **Run-length law for A120424.** After two consecutive odd terms whose difference is exactly divisible by
`2^v`, the next `v` terms are even and the one after is odd. -/
theorem run_length (n v : ℕ) (h0 : a n % 2 = 1) (h1 : a (n + 1) % 2 = 1)
    (hv : (2 : ℤ) ^ v ∣ (a (n + 1) : ℤ) - a n) (hv' : ¬ (2 : ℤ) ^ (v + 1) ∣ (a (n + 1) : ℤ) - a n) :
    (∀ i, 1 ≤ i → i ≤ v → a (n + (i + 1)) % 2 = 0) ∧ a (n + (v + 2)) % 2 = 1 :=
  run_length_general (fun k => a (n + k)) (fun _ => rfl) h0 h1 v hv hv'

end BBJumps.HalfFib
