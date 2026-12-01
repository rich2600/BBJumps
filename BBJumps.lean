import Mathlib

/-!
# BBJumps: the carry calculus of base jumps and Binary Equation Paths

Copyright 2026 Rich Wagner. Licensed under the Apache License, Version 2.0.

This file unifies three families of maps on natural numbers:

* the **BEP walks**: the floor walk `n ↦ ⌊n/2⌋` and the ceil walk `n ↦ ⌈n/2⌉`
  (Binary Equation Paths, https://github.com/bepCreator/ndd);
* the **BEP orbital** step `D x = x xor 2x` (multiplication by `1 + X` over GF(2));
* the **base jump** `reinterpret B N n` (baseNJumper, https://github.com/rich2600/baseNJumper):
  read the base `B` digits of `n` in base `N`.

The common thread is the **carry**. The floor walk reads binary digits with no carries; the ceil
walk is the floor walk conjugated by a shift of one; the orbital step is `3x` with its binary
carries removed; a base jump is additive exactly when the base `B` addition has no carries; and
Kummer counts carries with digit sums. Two counting principles used in machine-checked proofs
(OEIS A401524 and A006946) close the file: BEP locality and the halving (floor-walk) recursion.
-/

namespace BBJumps

/-! ## 1. Walk-digit duality -/

/-- The BEP floor walk step. -/
def floorStep (n : ℕ) : ℕ := n / 2

/-- The BEP ceil walk step. -/
def ceilStep (n : ℕ) : ℕ := (n + 1) / 2

/-- The floor walk strips binary digits: `f^k n = ⌊n / 2^k⌋`. -/
theorem floor_iter (k n : ℕ) : floorStep^[k] n = n / 2 ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, floorStep, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- The ceil walk is the floor walk conjugated by the shift `n ↦ n - 1`. -/
theorem ceil_conj {n : ℕ} (hn : 1 ≤ n) : ceilStep n = floorStep (n - 1) + 1 := by
  simp only [ceilStep, floorStep]; omega

/-- Closed form of the ceil walk: `g^k n = ⌊(n - 1) / 2^k⌋ + 1` for `n ≥ 1`. -/
theorem ceil_iter (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : ceilStep^[k] n = (n - 1) / 2 ^ k + 1 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ceilStep, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

/-- The floor path of `n` reads the binary digits of `n`. -/
theorem floor_parity (k n : ℕ) : floorStep^[k] n % 2 = n / 2 ^ k % 2 := by
  rw [floor_iter]

/-- The ceil path of `n` reads the complemented binary digits of `n - 1`. -/
theorem ceil_parity (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ceilStep^[k] n % 2 = 1 - (n - 1) / 2 ^ k % 2 := by
  rw [ceil_iter k hn]; omega

/-- The floor walk reaches `1` in exactly `⌊log₂ n⌋` steps. -/
theorem floor_reaches_one {n : ℕ} (hn : 1 ≤ n) : floorStep^[Nat.log 2 n] n = 1 := by
  rw [floor_iter]
  have h1 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [pow_succ] at h2
  have hp : 0 < 2 ^ Nat.log 2 n := by positivity
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  · exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

/-- The ceil walk reaches `1` in exactly `⌈log₂ n⌉` steps. -/
theorem ceil_reaches_one {n : ℕ} (hn : 1 ≤ n) : ceilStep^[Nat.clog 2 n] n = 1 := by
  rw [ceil_iter _ hn]
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) n
  have hp : 0 < 2 ^ Nat.clog 2 n := by positivity
  have : (n - 1) / 2 ^ Nat.clog 2 n = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-! ## 2. The orbital carry law -/

/-- The BEP orbital step: `x xor 2x`, multiplication by `1 + X` over GF(2). -/
def orbital (x : ℕ) : ℕ := x ^^^ (2 * x)

/-- Binary addition splits into a carry-free part and the carries. -/
theorem add_eq_xor_add_two_mul_and : ∀ a b : ℕ, a + b = (a ^^^ b) + 2 * (a &&& b) := by
  intro a
  induction a using Nat.binaryRec with
  | zero => intro b; simp
  | bit x m ih =>
    intro b
    induction b using Nat.binaryRec with
    | zero => simp
    | bit y n _ =>
      rw [Nat.xor_bit, Nat.land_bit, Nat.bit_val, Nat.bit_val, Nat.bit_val, Nat.bit_val]
      have := ih n
      cases x <;> cases y <;> simp <;> omega

/-- **Orbital carry law**: `3x` is the orbital step plus twice the carries of `x + 2x`. -/
theorem three_mul_eq_orbital_add_carry (x : ℕ) :
    3 * x = orbital x + 2 * (x &&& (2 * x)) := by
  have := add_eq_xor_add_two_mul_and x (2 * x)
  unfold orbital; omega

/-- The orbital step never exceeds `3x`. -/
theorem orbital_le_three_mul (x : ℕ) : orbital x ≤ 3 * x := by
  have := three_mul_eq_orbital_add_carry x; omega

/-- The orbital step equals `3x` exactly on the Fibbinary numbers (no two adjacent 1 bits). -/
theorem orbital_eq_three_mul_iff (x : ℕ) : orbital x = 3 * x ↔ x &&& (2 * x) = 0 := by
  have := three_mul_eq_orbital_add_carry x; omega

/-- The orbital step keeps the lowest bit. -/
theorem orbital_mod_two (x : ℕ) : orbital x % 2 = x % 2 := by
  unfold orbital; rw [Nat.xor_mod_two_eq]; omega

/-! ## 3. The jump-carry bridge -/

/-- Read the base `B` digits of `n` in base `N` (baseNJumper). -/
def reinterpret (B N n : ℕ) : ℕ := Nat.ofDigits N (Nat.digits B n)

theorem reinterpret_digit {B : ℕ} (hB : 1 < B) (N q r : ℕ) (hr : r < B) :
    reinterpret B N (B * q + r) = r + N * reinterpret B N q := by
  unfold reinterpret
  rcases Nat.eq_zero_or_pos (B * q + r) with h | h
  · have hq : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h' | h'
      · exact h'
      · have : 0 < B * q := Nat.mul_pos (by omega) h'; omega
    have hr0 : r = 0 := by omega
    subst hq hr0; simp
  · rw [Nat.digits_def' hB h]
    simp only [Nat.ofDigits_cons]
    congr 2
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

/-- No carries when adding `a` and `b` in base `B`: every digit sum stays below `B`. -/
def NoCarry (B a b : ℕ) : Prop := ∀ k : ℕ, a / B ^ k % B + b / B ^ k % B < B

theorem noCarry_shift {B a b : ℕ} (h : NoCarry B a b) : NoCarry B (a / B) (b / B) := by
  intro k
  have := h (k + 1)
  rwa [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this

/-- **Jump additivity**: a base jump is additive exactly when the base `B` sum has no carries. -/
theorem reinterpret_add_of_noCarry {B : ℕ} (hB : 1 < B) (N : ℕ) :
    ∀ a b : ℕ, NoCarry B a b →
      reinterpret B N (a + b) = reinterpret B N a + reinterpret B N b := by
  intro a b
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    intro h
    by_cases ha : a = 0
    · subst ha; simp [reinterpret]
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    have ea := Nat.div_add_mod a B
    have eb := Nat.div_add_mod b B
    have hsum : a + b = B * (a / B + b / B) + (a % B + b % B) := by
      rw [mul_add]; omega
    rw [hsum, reinterpret_digit hB _ _ _ h0,
      ih (a / B) (Nat.div_lt_self (by omega) hB) (b / B) (noCarry_shift h)]
    conv_rhs => rw [← ea, ← eb]
    rw [reinterpret_digit hB _ _ _ (Nat.mod_lt _ (by omega)),
      reinterpret_digit hB _ _ _ (Nat.mod_lt _ (by omega))]
    ring

/-- **Kummer's carry count** (Mathlib): `(p - 1) v_p(C(n+k, k))` is the digit-sum defect,
i.e. the number of carries in base `p` times `p - 1`. -/
theorem kummer_carries (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (p - 1) * padicValNat p (Nat.choose (n + k) k) =
      (p.digits k).sum + (p.digits n).sum - (p.digits (n + k)).sum :=
  sub_one_mul_padicValNat_choose_eq_sub_sum_digits'

/-! ## 4. BEP locality: the first run of the floor walk near a deep multiple of 2^K -/

theorem v2_lt {i K : ℕ} (hi0 : 0 < i) (hiK : i < 2 ^ K) : padicValNat 2 i < K := by
  have h := Nat.le_of_dvd hi0 (pow_padicValNat_dvd (p := 2) (n := i))
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h hiK)

/-- **BEP locality**: `v₂(x + i) = v₂(i)` when `2^K ∣ x` and `0 < i < 2^K`. The floor walk's
first run near a deep multiple of `2^K` looks exactly as it does near `0`. -/
theorem v2_add {x i K : ℕ} (hx : 2 ^ K ∣ x) (hi0 : 0 < i) (hiK : i < 2 ^ K) :
    padicValNat 2 (x + i) = padicValNat 2 i := by
  set v := padicValNat 2 i
  have hvK : v < K := v2_lt hi0 hiK
  have hdi : 2 ^ v ∣ i := pow_padicValNat_dvd
  have hndi : ¬ 2 ^ (v + 1) ∣ i := pow_succ_padicValNat_not_dvd hi0.ne'
  have hdx : 2 ^ (v + 1) ∣ x := (pow_dvd_pow 2 (by omega)).trans hx
  have hdx' : 2 ^ v ∣ x := (pow_dvd_pow 2 (by omega)).trans hx
  apply le_antisymm
  · by_contra hc
    exact hndi ((Nat.dvd_add_right hdx).mp
      ((padicValNat_dvd_iff_le (by omega)).mpr (by omega)))
  · exact (padicValNat_dvd_iff_le (by omega)).mp (dvd_add hdx' hdi)

/-! ## 5. The halving recursion principle -/

lemma pow_half {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- **Halving recursion principle**: a count that is invariant under the floor walk
`L ↦ ⌊L/2⌋` (for `L ≥ 4`) is decided by the two leading binary digits of `L`. This is the
shape of the right-special counts in the A401524 proof. -/
theorem halving_recursion (F : ℕ → ℕ) (heven : ∀ M, 2 ≤ M → F (2 * M) = F M)
    (hodd : ∀ M, 2 ≤ M → F (2 * M + 1) = F M) :
    ∀ m q : ℕ, 1 ≤ m → q < 2 ^ m → F (2 ^ m + q) = if q < 2 ^ (m - 1) then F 2 else F 3 := by
  intro m q hm hq
  induction m, hm using Nat.le_induction generalizing q with
  | base => interval_cases q <;> simp
  | succ m hm ih =>
    have hP : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hm1 := pow_half hm
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have hM : 2 ≤ 2 ^ m + q / 2 := by omega
    have := ih (q / 2) (by omega)
    rw [show m + 1 - 1 = m by omega]
    rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) by omega, heven _ hM, this]
      split_ifs <;> first | rfl | omega
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) + 1 by omega, hodd _ hM, this]
      split_ifs <;> first | rfl | omega

/-! ## 6. Carry freezing: base 3 stores what binary carries

`E n` reads the binary digits of `n` in base 3 (baseNJumper's `expand 3 2`), and `R n` reads base 3
digits in base 2 (baseNJumper's `reinterpret 3 2`). A base 3 sum of two `E`-images never carries:
a column holding two 1 bits becomes the digit 2 instead of carrying. `R` then performs the carries. -/

/-- Binary digits read in base 3. -/
def E : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + 3 * E ((n + 1) / 2)
decreasing_by omega

/-- Base 3 digits read in base 2. -/
def R : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 3 + 2 * R ((n + 1) / 3)
decreasing_by omega

theorem E_digit (m : ℕ) {x : ℕ} (hx : x < 2) : E (2 * m + x) = x + 3 * E m := by
  rcases Nat.eq_zero_or_pos (2 * m + x) with h | h
  · have hm : m = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hm hx0; simp [E]
  · obtain ⟨k, hk⟩ : ∃ k, 2 * m + x = k + 1 := ⟨2 * m + x - 1, by omega⟩
    rw [hk, E, ← hk, show (2 * m + x) % 2 = x by omega, show (2 * m + x) / 2 = m by omega]

theorem R_digit (q : ℕ) {r : ℕ} (hr : r < 3) : R (3 * q + r) = r + 2 * R q := by
  rcases Nat.eq_zero_or_pos (3 * q + r) with h | h
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq hr0; simp [R]
  · obtain ⟨k, hk⟩ : ∃ k, 3 * q + r = k + 1 := ⟨3 * q + r - 1, by omega⟩
    rw [hk, R, ← hk, show (3 * q + r) % 3 = r by omega, show (3 * q + r) / 3 = q by omega]

/-- **Carry freezing**: the base 3 sum of two binary images splits into the image of the
carry-free sum (xor) plus twice the image of the carries (and), with no base 3 carry at all. -/
theorem E_add : ∀ a b : ℕ, E a + E b = E (a ^^^ b) + 2 * E (a &&& b) := by
  intro a
  induction a using Nat.binaryRec with
  | zero => intro b; simp [E]
  | bit x m ih =>
    intro b
    induction b using Nat.binaryRec with
    | zero => simp [E]
    | bit y n _ =>
      rw [Nat.xor_bit, Nat.land_bit, Nat.bit_val, Nat.bit_val, Nat.bit_val, Nat.bit_val]
      have := ih n
      cases x <;> cases y <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Bool.bne_false, Bool.bne_true, Bool.not_false,
          Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_bne, Bool.true_bne] <;>
        rw [E_digit _ (by norm_num), E_digit _ (by norm_num), E_digit _ (by norm_num),
          E_digit _ (by norm_num)] <;> omega

/-- **Carry resolution**: reading the frozen base 3 sum back in base 2 performs the carries. -/
theorem R_E_add : ∀ a b : ℕ, R (E a + E b) = a + b := by
  intro a
  induction a using Nat.binaryRec with
  | zero =>
    intro b
    induction b using Nat.binaryRec with
    | zero => simp [E, R]
    | bit y n ih =>
      rw [Nat.bit_val]
      simp only [E] at ih
      rw [E_digit _ (by cases y <;> simp)]
      simp only [E, zero_add] at ih ⊢
      rw [show y.toNat + 3 * E n = 3 * E n + y.toNat by ring, R_digit _ (by cases y <;> simp), ih]
      ring
  | bit x m ih =>
    intro b
    induction b using Nat.binaryRec with
    | zero =>
      have := ih 0
      simp only [E, add_zero] at this ⊢
      rw [Nat.bit_val, E_digit _ (by cases x <;> simp),
        show x.toNat + 3 * E m = 3 * E m + x.toNat by ring, R_digit _ (by cases x <;> simp), this]
      ring
    | bit y n _ =>
      rw [Nat.bit_val, Nat.bit_val, E_digit _ (by cases x <;> simp), E_digit _ (by cases y <;> simp),
        show x.toNat + 3 * E m + (y.toNat + 3 * E n) = 3 * (E m + E n) + (x.toNat + y.toNat) by ring,
        R_digit _ (by cases x <;> cases y <;> simp), ih n]
      ring

/-- Reading back an image recovers the number: `R ∘ E = id`. -/
theorem R_E (a : ℕ) : R (E a) = a := by
  have := R_E_add a 0
  simpa [E] using this

/-- **The orbital in the frozen world**: `4 E(x) = E(D x) + 2 E(x and 2x)`. In base 3 the
orbital step is multiplication by 4 with its carries frozen into digit 2s. -/
theorem E_orbital (x : ℕ) : 4 * E x = E (orbital x) + 2 * E (x &&& (2 * x)) := by
  have h2 : E (2 * x) = 3 * E x := by simpa using E_digit x (x := 0) (by norm_num)
  have := E_add x (2 * x)
  unfold orbital; omega

/-! ## 7. The halving principle from any base -/

/-- **Halving principle, general base**: if a function is invariant under the floor walk on its
argument from `M₀` on, then it only depends on the floor-walk ancestor of its argument that lies
at or above `M₀`. -/
theorem halving_from (F : ℕ → ℕ) (M₀ : ℕ) (hM : 1 ≤ M₀)
    (h : ∀ M, M₀ ≤ M → F (2 * M) = F M ∧ F (2 * M + 1) = F M) :
    ∀ k L : ℕ, M₀ ≤ L / 2 ^ k → F L = F (L / 2 ^ k) := by
  intro k
  induction k with
  | zero => intro L _; simp
  | succ k ih =>
    intro L hL
    have e : L / 2 ^ (k + 1) = L / 2 ^ k / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e] at hL ⊢
    have hy : M₀ ≤ L / 2 ^ k := by omega
    rw [ih L hy]
    set y := L / 2 ^ k
    rcases Nat.mod_two_eq_zero_or_one y with hp | hp
    · rw [show y = 2 * (y / 2) by omega]; rw [(h _ hL).1]; congr 1; omega
    · rw [show y = 2 * (y / 2) + 1 by omega]; rw [(h _ hL).2]; congr 1; omega

/-! ## 8. The jump congruences: what a base jump remembers modulo small numbers

These two congruences are the complete explanation of every correlation between primality of `n`
and primality of `reinterpret B N n` observed numerically (see the README): after them, the
two primalities behave independently. -/

/-- **Jump congruence 1**: a jump from base `B` down to base `N` preserves `n` modulo `B - N`. -/
theorem reinterpret_modEq_sub {B N : ℕ} (hB : 1 < B) (hNB : N ≤ B) :
    ∀ n : ℕ, reinterpret B N n ≡ n [MOD (B - N)] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp [reinterpret, Nat.ModEq]
    have e := Nat.div_add_mod n B
    have hq := ih (n / B) (Nat.div_lt_self hpos hB)
    have hr := Nat.mod_lt n (by omega : 0 < B)
    have key : reinterpret B N n = n % B + N * reinterpret B N (n / B) := by
      conv_lhs => rw [← e]
      rw [reinterpret_digit hB _ _ _ hr]
    rw [key]
    conv_rhs => rw [← e]
    have hN : N ≡ B [MOD (B - N)] := by
      rw [Nat.modEq_iff_dvd' hNB]
    exact Nat.ModEq.add_left _ (Nat.ModEq.mul hN hq) |>.trans (by rw [add_comm])

/-- **Jump congruence 2**: a jump to base `N` is congruent to the base `B` digit sum modulo `N - 1`. -/
theorem reinterpret_modEq_digit_sum (B : ℕ) {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    reinterpret B N n ≡ (Nat.digits B n).sum [MOD (N - 1)] := by
  unfold reinterpret
  rcases Nat.eq_or_lt_of_le hN with h | h
  · subst h; exact Nat.modEq_one
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h1 : (M + 1) % M = 1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have := Nat.ofDigits_modEq (M + 1) M (Nat.digits B n)
    rw [h1, Nat.ofDigits_one] at this
    simpa using this

end BBJumps
