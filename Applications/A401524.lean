/-
Copyright 2026 Rich Wagner. Licensed under the Apache License, Version 2.0.

Complete proof of the closed formula for OEIS A401524 (subword complexity of A400826), found
with Binary Equation Paths (BEP, https://github.com/bepCreator/ndd) and the BBJumps principles:
BEP locality (finite window checks), parity recognizability, the block word
c(2k+1) = (0,0), c(2k) = flip c(k), and the halving recursion for four refined right-special
counts. Main theorem: A401524Link.main_full (a(1..3) = 3, 7, 11 and, for n = 2^m + q with
m >= 2, q < 2^m: a(n) = 2^(m+2) if q = 0; 2^(m+2) + 5q + 1 if q < 2^(m-1); 5*2^m + 3q - 1
otherwise). Standalone: import Mathlib only.
-/
import Mathlib

/-! Foundations for part (B) of the A401524 proof.
BEP locality: near a multiple of 2^K, the first run of the BEP floor walk (the 2-adic valuation)
of x ± i equals that of i. -/

namespace A401524Scratch

def g (n : ℕ) : ℕ :=
  if n = 1 then 0
  else if n % 2 = 1 then (if padicValNat 2 (n + 1) % 2 = 1 then 2 else 1)
  else if n = 2 ^ padicValNat 2 n then padicValNat 2 n % 2
  else 1 - padicValNat 2 n % 2

noncomputable def a (n : ℕ) : ℕ :=
  (Set.range fun i : ℕ => fun j : Fin n => g (i + 1 + j.val)).ncard

/-- The valuation of `i` is below `K` when `0 < i < 2^K`. -/
lemma v2_lt {i K : ℕ} (hi0 : 0 < i) (hiK : i < 2 ^ K) : padicValNat 2 i < K := by
  have h := Nat.le_of_dvd hi0 (pow_padicValNat_dvd (p := 2) (n := i))
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h hiK)

/-- Equality of valuations from divisibility by `2^v` and non-divisibility by `2^(v+1)`. -/
lemma v2_eq_of {y v : ℕ} (hy : y ≠ 0) (h1 : 2 ^ v ∣ y) (h2 : ¬ 2 ^ (v + 1) ∣ y) :
    padicValNat 2 y = v := by
  apply le_antisymm
  · by_contra hc
    exact h2 ((padicValNat_dvd_iff_le hy).mpr (by omega))
  · exact (padicValNat_dvd_iff_le hy).mp h1

/-- BEP locality, upward: `v2 (x + i) = v2 i` when `2^K ∣ x` and `0 < i < 2^K`. -/
lemma v2_add {x i K : ℕ} (hx : 2 ^ K ∣ x) (hi0 : 0 < i) (hiK : i < 2 ^ K) :
    padicValNat 2 (x + i) = padicValNat 2 i := by
  set v := padicValNat 2 i
  have hvK : v < K := v2_lt hi0 hiK
  have hdi : 2 ^ v ∣ i := pow_padicValNat_dvd
  have hndi : ¬ 2 ^ (v + 1) ∣ i := pow_succ_padicValNat_not_dvd hi0.ne'
  have hdx : 2 ^ (v + 1) ∣ x := (pow_dvd_pow 2 (by omega)).trans hx
  have hdx' : 2 ^ v ∣ x := (pow_dvd_pow 2 (by omega)).trans hx
  apply v2_eq_of (by omega) (dvd_add hdx' hdi)
  intro h
  exact hndi ((Nat.dvd_add_right hdx).mp h)

/-- BEP locality, downward: `v2 (x - i) = v2 i` when `2^K ∣ x`, `0 < x` and `0 < i < 2^K`. -/
lemma v2_sub {x i K : ℕ} (hx : 2 ^ K ∣ x) (hx0 : 0 < x) (hi0 : 0 < i) (hiK : i < 2 ^ K) :
    padicValNat 2 (x - i) = padicValNat 2 i := by
  have hle : 2 ^ K ≤ x := Nat.le_of_dvd hx0 hx
  set v := padicValNat 2 i
  have hvK : v < K := v2_lt hi0 hiK
  have hdi : 2 ^ v ∣ i := pow_padicValNat_dvd
  have hndi : ¬ 2 ^ (v + 1) ∣ i := pow_succ_padicValNat_not_dvd hi0.ne'
  have hdx : 2 ^ (v + 1) ∣ x := (pow_dvd_pow 2 (by omega)).trans hx
  have hdx' : 2 ^ v ∣ x := (pow_dvd_pow 2 (by omega)).trans hx
  apply v2_eq_of (by omega) (Nat.dvd_sub hdx' hdi)
  intro h
  apply hndi
  have : x - i + i = x := by omega
  rw [← this] at hdx
  exact (Nat.dvd_add_right h).mp hdx

/-! Letters: 0 sits only at position 1 or at even positions, 2 only at odd positions. -/

lemma g_le_two (n : ℕ) : g n ≤ 2 := by
  unfold g; split_ifs <;> omega

lemma g_odd_ne_zero {n : ℕ} (h1 : n ≠ 1) (ho : n % 2 = 1) : g n ≠ 0 := by
  unfold g; rw [if_neg h1, if_pos ho]; split_ifs <;> omega

lemma g_even_le_one {n : ℕ} (he : n % 2 = 0) : g n ≤ 1 := by
  unfold g
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> omega

/-! Small values of g. -/

lemma g_one : g 1 = 0 := by simp [g]

lemma g_two : g 2 = 1 := by
  have : padicValNat 2 2 = 1 := padicValNat.self (by norm_num)
  simp [g, this]

lemma g_five : g 5 = 2 := by
  have : padicValNat 2 6 = 1 := by
    rw [show (6:ℕ) = 2 ^ 1 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  simp [g, this]

/-- a(1) = 3. -/
theorem a_one : a 1 = 3 := by
  have hr : (Set.range fun i : ℕ => fun j : Fin 1 => g (i + 1 + j.val)) =
      (fun c : ℕ => fun _ : Fin 1 => c) '' ({0, 1, 2} : Set ℕ) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨g (i + 1), ?_, ?_⟩
      · have := g_le_two (i + 1)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · funext j; fin_cases j; simp
    · rintro ⟨c, hc, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨0, by funext j; fin_cases j; simp [g_one]⟩
      · exact ⟨1, by funext j; fin_cases j; simp [g_two]⟩
      · exact ⟨4, by funext j; fin_cases j; simp [g_five]⟩
  have hinj : Function.Injective (fun c : ℕ => fun _ : Fin 1 => c) := by
    intro c d h; exact congrFun h 0
  unfold a
  rw [hr, Set.ncard_image_of_injective _ hinj]
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_singleton]

/-! Unfolded forms of g at odd and even positions. -/

lemma g_odd_eq {n : ℕ} (h1 : n ≠ 1) (ho : n % 2 = 1) :
    g n = if padicValNat 2 (n + 1) % 2 = 1 then 2 else 1 := by
  unfold g; rw [if_neg h1, if_pos ho]

lemma g_even_eq {n : ℕ} (he : n % 2 = 0) :
    g n = if n = 2 ^ padicValNat 2 n then padicValNat 2 n % 2 else 1 - padicValNat 2 n % 2 := by
  unfold g; rw [if_neg (by omega), if_neg (by omega)]

/-- Past a positive multiple of 2^K, nothing within 2^K is a power of two. -/
lemma not_pow2 {x s K : ℕ} (hx : 2 ^ K ∣ x) (hx0 : 0 < x) (hs0 : 0 < s) (hsK : s < 2 ^ K) :
    x + s ≠ 2 ^ padicValNat 2 (x + s) := by
  rw [v2_add hx hs0 hsK]
  have h1 : 2 ^ padicValNat 2 s < 2 ^ K :=
    Nat.pow_lt_pow_right (by norm_num) (v2_lt hs0 hsK)
  have h2 : 2 ^ K ≤ x := Nat.le_of_dvd hx0 hx
  omega

/-- BEP locality for letters: g (x + s) = g (x' + s) when x, x' are positive multiples of 2^K
whose next multiple x + 2^K has the same first-run data (parity of v2, power of two or not). -/
lemma g_shift_eq {x x' s K : ℕ} (hK : 1 ≤ K) (hx : 2 ^ K ∣ x) (hx' : 2 ^ K ∣ x')
    (hx0 : 0 < x) (hx'0 : 0 < x')
    (hpar : padicValNat 2 (x + 2 ^ K) % 2 = padicValNat 2 (x' + 2 ^ K) % 2)
    (hpow : x + 2 ^ K = 2 ^ padicValNat 2 (x + 2 ^ K) ↔
      x' + 2 ^ K = 2 ^ padicValNat 2 (x' + 2 ^ K))
    (hs0 : 1 ≤ s) (hs : s + 1 < 2 ^ (K + 1)) : g (x + s) = g (x' + s) := by
  have hP : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  have h2 : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
  have hxe : x % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2.trans hx)
  have hx'e : x' % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2.trans hx')
  have hPK : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hy : 2 ^ K ∣ x + 2 ^ K := dvd_add hx dvd_rfl
  have hy' : 2 ^ K ∣ x' + 2 ^ K := dvd_add hx' dvd_rfl
  rcases Nat.mod_two_eq_zero_or_one s with hse | hso
  · -- even position
    rw [g_even_eq (by omega), g_even_eq (by omega)]
    rcases lt_trichotomy s (2 ^ K) with hlt | heq | hgt
    · rw [if_neg (not_pow2 hx hx0 (by omega) hlt), if_neg (not_pow2 hx' hx'0 (by omega) hlt),
        v2_add hx (by omega) hlt, v2_add hx' (by omega) hlt]
    · subst heq
      by_cases hp : x + 2 ^ K = 2 ^ padicValNat 2 (x + 2 ^ K)
      · rw [if_pos hp, if_pos (hpow.mp hp), hpar]
      · rw [if_neg hp, if_neg (fun h => hp (hpow.mpr h)), hpar]
    · have e : x + s = (x + 2 ^ K) + (s - 2 ^ K) := by omega
      have e' : x' + s = (x' + 2 ^ K) + (s - 2 ^ K) := by omega
      have hlt : s - 2 ^ K < 2 ^ K := by omega
      rw [e, e', if_neg (not_pow2 hy (by omega) (by omega) hlt),
        if_neg (not_pow2 hy' (by omega) (by omega) hlt),
        v2_add hy (by omega) hlt, v2_add hy' (by omega) hlt]
  · -- odd position
    rw [g_odd_eq (by omega) (by omega), g_odd_eq (by omega) (by omega)]
    suffices padicValNat 2 (x + s + 1) % 2 = padicValNat 2 (x' + s + 1) % 2 by rw [this]
    rcases lt_trichotomy (s + 1) (2 ^ K) with hlt | heq | hgt
    · rw [add_assoc, add_assoc, v2_add hx (by omega) hlt, v2_add hx' (by omega) hlt]
    · rw [add_assoc, add_assoc, heq, hpar]
    · have e : x + s + 1 = (x + 2 ^ K) + (s + 1 - 2 ^ K) := by omega
      have e' : x' + s + 1 = (x' + 2 ^ K) + (s + 1 - 2 ^ K) := by omega
      have hlt : s + 1 - 2 ^ K < 2 ^ K := by omega
      rw [e, e', v2_add hy (by omega) hlt, v2_add hy' (by omega) hlt]

lemma v2_two_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := padicValNat.prime_pow k

lemma v2_three_mul (k : ℕ) : padicValNat 2 (3 * 2 ^ k) = k := by
  rw [padicValNat.mul (by norm_num) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]
  ring

/-- Every window of length n (n + 2 ≤ 2^K) already occurs at a start below 6 * 2^K:
by BEP locality, a window far out only sees one deep multiple of 2^K, and only through
its first-run data, which one of four small multiples reproduces. -/
theorem window_rep (n K : ℕ) (hK : 1 ≤ K) (hn : n + 2 ≤ 2 ^ K) (i : ℕ) :
    ∃ i' < 6 * 2 ^ K, ∀ j < n, g (i + 1 + j) = g (i' + 1 + j) := by
  by_cases hi : i < 6 * 2 ^ K
  · exact ⟨i, hi, fun _ _ => rfl⟩
  set P := 2 ^ K with hPdef
  have hP0 : 0 < P := by positivity
  have hP1 : 2 ^ (K + 1) = 2 * P := by rw [pow_succ]; ring
  have hP2 : 2 ^ (K + 2) = 4 * P := by rw [pow_add]; ring
  have hdm := Nat.div_add_mod i P
  have hr : i % P < P := Nat.mod_lt _ hP0
  set r := i % P
  set x := P * (i / P)
  have hx : P ∣ x := dvd_mul_right _ _
  have hx0 : 0 < x := by omega
  have key : ∀ x', P ∣ x' → 0 < x' → x' + r < 6 * P →
      padicValNat 2 (x + P) % 2 = padicValNat 2 (x' + P) % 2 →
      (x + P = 2 ^ padicValNat 2 (x + P) ↔ x' + P = 2 ^ padicValNat 2 (x' + P)) →
      ∃ i' < 6 * P, ∀ j < n, g (i + 1 + j) = g (i' + 1 + j) := by
    intro x' hx' hx'0 hb hpar hpow
    refine ⟨x' + r, hb, fun j hj => ?_⟩
    rw [show i + 1 + j = x + (r + 1 + j) by omega, show x' + r + 1 + j = x' + (r + 1 + j) by omega]
    exact g_shift_eq hK hx hx' hx0 hx'0 hpar hpow (by omega) (by omega)
  have e1 : P + P = 2 ^ (K + 1) := by omega
  have e2 : 3 * P + P = 2 ^ (K + 2) := by omega
  have e3 : 2 * P + P = 3 * 2 ^ K := by omega
  have e4 : 5 * P + P = 3 * 2 ^ (K + 1) := by omega
  have n3 : ∀ k, 3 * 2 ^ k ≠ 2 ^ padicValNat 2 (3 * 2 ^ k) := by
    intro k; rw [v2_three_mul]; have : 0 < 2 ^ k := by positivity
    omega
  by_cases hp : x + P = 2 ^ padicValNat 2 (x + P)
  · rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (x + P)) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one K with hk | hk
    · exact key (3 * P) (dvd_mul_left _ _) (by omega) (by omega)
        (by rw [e2, v2_two_pow]; omega) (iff_of_true hp (by rw [e2, v2_two_pow]))
    · exact key P dvd_rfl hP0 (by omega)
        (by rw [e1, v2_two_pow]; omega) (iff_of_true hp (by rw [e1, v2_two_pow]))
    · exact key P dvd_rfl hP0 (by omega)
        (by rw [e1, v2_two_pow]; omega) (iff_of_true hp (by rw [e1, v2_two_pow]))
    · exact key (3 * P) (dvd_mul_left _ _) (by omega) (by omega)
        (by rw [e2, v2_two_pow]; omega) (iff_of_true hp (by rw [e2, v2_two_pow]))
  · rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (x + P)) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one K with hk | hk
    · exact key (2 * P) (dvd_mul_left _ _) (by omega) (by omega)
        (by rw [e3, v2_three_mul]; omega) (iff_of_false hp (by rw [e3]; exact n3 K))
    · exact key (5 * P) (dvd_mul_left _ _) (by omega) (by omega)
        (by rw [e4, v2_three_mul]; omega) (iff_of_false hp (by rw [e4]; exact n3 (K + 1)))
    · exact key (5 * P) (dvd_mul_left _ _) (by omega) (by omega)
        (by rw [e4, v2_three_mul]; omega) (iff_of_false hp (by rw [e4]; exact n3 (K + 1)))
    · exact key (2 * P) (dvd_mul_left _ _) (by omega) (by omega)
        (by rw [e3, v2_three_mul]; omega) (iff_of_false hp (by rw [e3]; exact n3 K))

/-! A computable twin of g (2-adic valuation by fuelled halving: the BEP floor walk). -/

def v2f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n ≠ 0 ∧ n % 2 = 0 then v2f f (n / 2) + 1 else 0

lemma v2f_eq : ∀ f n, n < f → v2f f n = padicValNat 2 n := by
  intro f
  induction f with
  | zero => intro n h; omega
  | succ f ih =>
    intro n hn
    simp only [v2f]
    split_ifs with h
    · rw [ih (n / 2) (by omega)]
      have e : n = 2 * (n / 2) := by omega
      conv_rhs => rw [e]
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      ring
    · by_cases h0 : n = 0
      · subst h0; simp
      · exact (padicValNat.eq_zero_of_not_dvd (by omega)).symm

def gc (n : ℕ) : ℕ :=
  if n = 1 then 0
  else if n % 2 = 1 then (if v2f (n + 2) (n + 1) % 2 = 1 then 2 else 1)
  else if n = 2 ^ v2f (n + 2) n then v2f (n + 2) n % 2
  else 1 - v2f (n + 2) n % 2

lemma g_eq_gc (n : ℕ) : g n = gc n := by
  unfold g gc
  rw [v2f_eq (n + 2) (n + 1) (by omega), v2f_eq (n + 2) n (by omega)]

/-- a n is the number of distinct windows with start below N, once every window recurs there. -/
lemma a_eq_card (n N : ℕ) (hrep : ∀ i, ∃ i' < N, ∀ j < n, g (i + 1 + j) = g (i' + 1 + j)) :
    a n = ((Finset.range N).image
      (fun i => List.ofFn (fun j : Fin n => gc (i + 1 + j.val)))).card := by
  have hset : (Set.range fun i : ℕ => fun j : Fin n => g (i + 1 + j.val)) =
      ↑((Finset.range N).image (fun i => fun j : Fin n => g (i + 1 + j.val))) := by
    ext w
    simp only [Set.mem_range, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨i', hi', h⟩ := hrep i
      exact ⟨i', hi', funext fun j => (h j j.isLt).symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  unfold a
  rw [hset, Set.ncard_coe_finset, ← Finset.card_image_of_injective _ List.ofFn_injective,
    Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro i _
  simp only [Function.comp_apply]
  congr 1
  funext j
  exact g_eq_gc _

theorem a_two : a 2 = 7 := by
  rw [a_eq_card 2 (6 * 2 ^ 2) (window_rep 2 2 (by norm_num) (by norm_num))]
  decide

theorem a_three : a 3 = 11 := by
  rw [a_eq_card 3 (6 * 2 ^ 3) (window_rep 3 3 (by norm_num) (by norm_num))]
  decide

theorem a_four : a 4 = 16 := by
  rw [a_eq_card 4 (6 * 2 ^ 3) (window_rep 4 3 (by norm_num) (by norm_num))]
  decide

/-! Part B1: BEP block form and parity recognizability. With t(j) = v2(j) mod 2 (the first
run of the BEP floor walk), g(2j) = t(j) xor [j power of 2] and g(2j+1) = 2 - t(j+1). -/

lemma v2_double {j : ℕ} (hj : 0 < j) : padicValNat 2 (2 * j) = padicValNat 2 j + 1 := by
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; ring

lemma v2_odd {j : ℕ} (h : j % 2 = 1) : padicValNat 2 j = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma g_even_j {j : ℕ} (hj : 1 ≤ j) :
    g (2 * j) = if j = 2 ^ padicValNat 2 j then 1 - padicValNat 2 j % 2
      else padicValNat 2 j % 2 := by
  rw [g_even_eq (by omega), v2_double (by omega)]
  have hp : (2 * j = 2 ^ (padicValNat 2 j + 1)) ↔ (j = 2 ^ padicValNat 2 j) := by
    rw [pow_succ]; omega
  by_cases h : j = 2 ^ padicValNat 2 j
  · rw [if_pos (hp.mpr h), if_pos h]; omega
  · rw [if_neg (fun e => h (hp.mp e)), if_neg h]; omega

lemma g_odd_j {j : ℕ} (hj : 1 ≤ j) :
    g (2 * j + 1) = if padicValNat 2 (j + 1) % 2 = 1 then 1 else 2 := by
  rw [g_odd_eq (by omega) (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
    v2_double (by omega)]
  split_ifs with h1 h2 h2 <;> omega

/-- A window of length 4 at an odd position never equals one at an even position. -/
lemma no_cross {j j' : ℕ}
    (hw : ∀ k < 4, g (2 * j + 1 + k) = g (2 * j' + 2 + k)) : False := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    have h3 := hw 3 (by norm_num)
    have : g (2 * j' + 2 + 3) ≠ 0 := g_odd_ne_zero (by omega) (by omega)
    rw [← h3] at this
    apply this
    have : 2 * 0 + 1 + 3 = 2 ^ 2 := by norm_num
    rw [this, g_even_eq (by norm_num), v2_two_pow]; norm_num
  · have e0 := hw 0 (by norm_num)
    have e2 := hw 2 (by norm_num)
    have a0 := g_even_le_one (n := 2 * j' + 2 + 0) (by omega)
    have a2 := g_even_le_one (n := 2 * j' + 2 + 2) (by omega)
    have b0 : g (2 * j + 1 + 0) ≠ 0 := g_odd_ne_zero (by omega) (by omega)
    have b2 : g (2 * j + 1 + 2) ≠ 0 := g_odd_ne_zero (by omega) (by omega)
    have c0 : g (2 * j + 1) = 1 := by simp only [Nat.add_zero] at e0 a0 b0; omega
    have c2 : g (2 * (j + 1) + 1) = 1 := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring]; omega
    rw [g_odd_j hpos] at c0
    rw [g_odd_j (by omega)] at c2
    split_ifs at c0 c2 with h1 h2 <;> try omega
    rcases Nat.mod_two_eq_zero_or_one (j + 1) with hp | hp
    · rw [v2_odd (by omega : (j + 1 + 1) % 2 = 1)] at h2; omega
    · rw [v2_odd hp] at h1; omega

/-- BEP parity recognizability: windows of length ≥ 4 fix the parity of their start. -/
theorem window_parity {i i' n : ℕ} (hn : 4 ≤ n)
    (hw : ∀ k < n, g (i + 1 + k) = g (i' + 1 + k)) : i % 2 = i' % 2 := by
  by_contra hne
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', i' = 2 * j' + 1 := ⟨i' / 2, by omega⟩
    exact no_cross (j := j) (j' := j') (fun k hk => by
      have := hw k (by omega); rw [show 2 * j' + 1 + 1 + k = 2 * j' + 2 + k by ring] at this
      exact this)
  · obtain ⟨j, rfl⟩ : ∃ j, i' = 2 * j := ⟨i' / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', i = 2 * j' + 1 := ⟨i / 2, by omega⟩
    exact no_cross (j := j) (j' := j') (fun k hk => by
      have := hw k (by omega); rw [show 2 * j' + 1 + 1 + k = 2 * j' + 2 + k by ring] at this
      exact this.symm)

/-! Part B0: a(n+1) = a(n) + #(right-special factors), counted on a window prefix. -/

/-- The length-n window at start i, as a list. -/
def W (n i : ℕ) : List ℕ := List.ofFn (fun j : Fin n => g (i + 1 + j.val))

lemma W_succ (n i : ℕ) : W (n + 1) i = W n i ++ [g (i + 1 + n)] := by
  simp only [W, List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last]

lemma W_eq_iff {n i i' : ℕ} : W n i = W n i' ↔ ∀ k < n, g (i + 1 + k) = g (i' + 1 + k) := by
  constructor
  · intro h k hk
    have := congrArg (fun l => l[k]?) h
    simpa [W, List.getElem?_ofFn, hk] using this
  · intro h
    simp only [W, List.ofFn_inj]
    funext j; exact h j.val j.isLt

/-- a n as the number of distinct windows with start below N (g version). -/
lemma a_eq_cardW (n N : ℕ) (hrep : ∀ i, ∃ i' < N, ∀ j < n, g (i + 1 + j) = g (i' + 1 + j)) :
    a n = ((Finset.range N).image (W n)).card := by
  rw [a_eq_card n N hrep]
  congr 1
  apply Finset.image_congr
  intro i _
  simp only [W]
  congr 1; funext j; exact (g_eq_gc _).symm

/-- Right-special windows: two occurrences below N with different next letters. -/
def RS (n N : ℕ) : Finset (List ℕ) :=
  ((Finset.range N).image (W n)).filter (fun w => ∃ i < N, ∃ i' < N, W n i = w ∧ W n i' = w ∧
    g (i + 1 + n) ≠ g (i' + 1 + n))

lemma fiber_sub {n N : ℕ} (hn : 4 ≤ n) (w : List ℕ) (i0 : ℕ) (hi0 : W n i0 = w) :
    ((Finset.range N).image (W (n + 1))).filter (fun t => t.dropLast = w) ⊆
      (if (i0 + 1 + n) % 2 = 0 then {w ++ [0], w ++ [1]} else {w ++ [1], w ++ [2]}) := by
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at ht
  obtain ⟨⟨i, hi, rfl⟩, hd⟩ := ht
  rw [W_succ, List.dropLast_concat] at hd
  rw [W_succ, hd]
  have hpar : i % 2 = i0 % 2 := window_parity hn (W_eq_iff.mp (hd.trans hi0.symm))
  have hle := g_le_two (i + 1 + n)
  split_ifs with h
  · have := g_even_le_one (n := i + 1 + n) (by omega)
    interval_cases hx : g (i + 1 + n) <;> simp
  · have := g_odd_ne_zero (n := i + 1 + n) (by omega) (by omega)
    interval_cases hx : g (i + 1 + n) <;> simp_all

theorem diff_eq_RS {n N : ℕ} (hn : 4 ≤ n)
    (hrep : ∀ i, ∃ i' < N, ∀ j < n + 1, g (i + 1 + j) = g (i' + 1 + j)) :
    a (n + 1) = a n + (RS n N).card := by
  classical
  have hrep' : ∀ i, ∃ i' < N, ∀ j < n, g (i + 1 + j) = g (i' + 1 + j) := fun i => by
    obtain ⟨i', h1, h2⟩ := hrep i; exact ⟨i', h1, fun j hj => h2 j (by omega)⟩
  rw [a_eq_cardW (n + 1) N hrep, a_eq_cardW n N hrep']
  set S := (Finset.range N).image (W n)
  set T := (Finset.range N).image (W (n + 1))
  have hmap : ∀ t ∈ T, t.dropLast ∈ S := by
    intro t ht
    simp only [T, S, Finset.mem_image, Finset.mem_range] at ht ⊢
    obtain ⟨i, hi, rfl⟩ := ht
    exact ⟨i, hi, by rw [W_succ, List.dropLast_concat]⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  -- each fiber has 1 or 2 elements, and 2 exactly on RS
  have hfib : ∀ w ∈ S, (T.filter (fun t => t.dropLast = w)).card =
      1 + (if w ∈ RS n N then 1 else 0) := by
    intro w hw
    obtain ⟨i0, hi0, hw0⟩ := Finset.mem_image.mp hw
    simp only [Finset.mem_range] at hi0
    have hsub := fiber_sub (N := N) hn w i0 hw0
    have hmem : ∀ i < N, W n i = w → w ++ [g (i + 1 + n)] ∈ T.filter (fun t => t.dropLast = w) := by
      intro i hi hwi
      simp only [Finset.mem_filter, T, Finset.mem_image, Finset.mem_range]
      exact ⟨⟨i, hi, by rw [W_succ, hwi]⟩, List.dropLast_concat⟩
    by_cases hR : w ∈ RS n N
    · rw [if_pos hR]
      obtain ⟨_, i, hi, i', hi', h1, h2, h3⟩ := Finset.mem_filter.mp hR
      have hc : (T.filter (fun t => t.dropLast = w)).card ≤ 2 := by
        refine (Finset.card_le_card hsub).trans ?_
        split_ifs <;> exact Finset.card_le_two
      have hc2 : 2 ≤ (T.filter (fun t => t.dropLast = w)).card := by
        have : ({w ++ [g (i + 1 + n)], w ++ [g (i' + 1 + n)]} : Finset (List ℕ)) ⊆
            T.filter (fun t => t.dropLast = w) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hmem i hi h1
          · exact hmem i' hi' h2
        have hne : w ++ [g (i + 1 + n)] ≠ w ++ [g (i' + 1 + n)] := by
          intro e; apply h3; simpa using e
        have := Finset.card_le_card this
        rwa [Finset.card_pair hne] at this
      omega
    · rw [if_neg hR]
      apply le_antisymm
      · rw [Finset.card_le_one]
        intro x hx y hy
        simp only [Finset.mem_filter, T, Finset.mem_image, Finset.mem_range] at hx hy
        obtain ⟨⟨i, hi, rfl⟩, hx2⟩ := hx
        obtain ⟨⟨i', hi', rfl⟩, hy2⟩ := hy
        rw [W_succ, List.dropLast_concat] at hx2 hy2
        rw [W_succ, W_succ, hx2, hy2]
        by_contra hne
        apply hR
        refine Finset.mem_filter.mpr ⟨hw, i, hi, i', hi', hx2, hy2, ?_⟩
        intro e; apply hne; rw [e]
      · exact Finset.card_pos.mpr ⟨_, hmem i0 hi0 hw0⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_boole]
  have hf : S.filter (fun w => w ∈ RS n N) = RS n N := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨(Finset.mem_filter.mp h).1, h⟩
  rw [hf]; rfl

end A401524Scratch

namespace A401524Scratch
/-- The closed formula of A401524 at n = 2^m + q. -/
def F (m q : ℕ) : ℕ :=
  if q = 0 then 2 ^ (m + 2)
  else if q < 2 ^ (m - 1) then 2 ^ (m + 2) + 5 * q + 1
  else 5 * 2 ^ m + 3 * q - 1

/-- The first difference a(n+1) - a(n) at n = 2^m + q. -/
def D (m q : ℕ) : ℕ :=
  if q = 0 then 6
  else if q + 1 < 2 ^ (m - 1) then 5
  else if q + 1 < 2 ^ m then 3
  else 4

lemma pow_split {m : ℕ} (hm : 2 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) ∧ 2 ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [show k + 2 - 1 = k + 1 by omega, pow_succ]; ring
  · rw [show k + 2 - 1 = k + 1 by omega, pow_succ]
    have := Nat.one_le_two_pow (n := k); omega

lemma step (m q : ℕ) (hm : 2 ≤ m) (hq : q + 1 < 2 ^ m) :
    F m q + D m q = F m (q + 1) := by
  obtain ⟨hP, hH⟩ := pow_split hm
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  set H := 2 ^ (m - 1)
  set P := 2 ^ m
  unfold F D
  by_cases h0 : q = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, if_neg (by norm_num), if_pos (by omega)]
  · rw [if_neg h0, if_neg h0, if_neg (Nat.succ_ne_zero q)]
    by_cases h1 : q + 1 < H
    · rw [if_pos (by omega), if_pos h1, if_pos h1]; omega
    · rw [if_neg h1, if_pos hq, if_neg h1]
      by_cases h2 : q < H
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega

/-- (A): a(4) = 16 and the difference law give the closed formula for all n ≥ 4. -/
theorem formula_of_diff (a : ℕ → ℕ) (h4 : a 4 = 16)
    (hd : ∀ m q : ℕ, 2 ≤ m → q < 2 ^ m → a (2 ^ m + q + 1) = a (2 ^ m + q) + D m q) :
    ∀ m q : ℕ, 2 ≤ m → q < 2 ^ m → a (2 ^ m + q) = F m q := by
  -- first the powers of two, then every q by induction
  have hq_all : ∀ m, 2 ≤ m → a (2 ^ m) = 2 ^ (m + 2) →
      ∀ q, q < 2 ^ m → a (2 ^ m + q) = F m q := by
    intro m hm hbase q
    induction q with
    | zero => intro _; simpa [F] using hbase
    | succ q ih =>
      intro hq
      rw [← add_assoc, hd m q hm (by omega), ih (by omega), step m q hm hq]
  have hpow : ∀ m, 2 ≤ m → a (2 ^ m) = 2 ^ (m + 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using h4
    | succ m hm ih =>
      obtain ⟨hP, hH⟩ := pow_split hm
      have hlast := hq_all m hm ih (2 ^ m - 1) (by omega)
      have hstep := hd m (2 ^ m - 1) hm (by omega)
      have e : 2 ^ m + (2 ^ m - 1) + 1 = 2 ^ (m + 1) := by rw [pow_succ]; omega
      rw [e] at hstep
      rw [hstep, hlast]
      have h4 : 2 ^ (m + 1 + 2) = 8 * 2 ^ m := by rw [pow_add, pow_succ]; ring
      unfold F D
      rw [h4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      omega
  exact fun m q hm hq => hq_all m hm (hpow m hm) q hq

end A401524Scratch


/-! A401524 part B, block sequence c (found with Binary Equation Paths, BEP).
c(j) = t(j) + 2 P(j) with t(j) = v2(j) mod 2 (first run of the BEP floor walk) and
P(j) = [j is a power of 2]. Halving recursion: c(2k+1) = 0 (k ≥ 1), c(2k) = c(k) xor 1. -/

namespace A401524C

def t (j : ℕ) : ℕ := padicValNat 2 j % 2
def P (j : ℕ) : ℕ := if j = 2 ^ padicValNat 2 j then 1 else 0
def c (j : ℕ) : ℕ := t j + 2 * P j

lemma v2_double {j : ℕ} (hj : 0 < j) : padicValNat 2 (2 * j) = padicValNat 2 j + 1 := by
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; ring

lemma v2_odd {j : ℕ} (h : j % 2 = 1) : padicValNat 2 j = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma c_odd {k : ℕ} (hk : 1 ≤ k) : c (2 * k + 1) = 0 := by
  have h0 : padicValNat 2 (2 * k + 1) = 0 := v2_odd (by omega)
  simp [c, t, P, h0]; omega

lemma c_one : c 1 = 2 := by simp [c, t, P]

lemma c_le (j : ℕ) : c j ≤ 3 := by
  simp only [c, t, P]; split_ifs <;> omega

/-- flipping the t bit is an involution on letters ≤ 3. -/
def fl (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

lemma fl_fl {x : ℕ} : fl (fl x) = x := by
  simp only [fl]; split_ifs <;> omega

lemma c_even' {k : ℕ} (hk : 1 ≤ k) : c (2 * k) = fl (c k) := by
  have hv := v2_double (j := k) (by omega)
  have hp : (2 * k = 2 ^ (padicValNat 2 k + 1)) ↔ (k = 2 ^ padicValNat 2 k) := by
    rw [pow_succ]; omega
  unfold c t P fl
  rw [hv]
  by_cases h : k = 2 ^ padicValNat 2 k
  · simp only [if_pos (hp.mpr h), if_pos h]; split_ifs <;> omega
  · simp only [if_neg (fun e => h (hp.mp e)), if_neg h]; split_ifs <;> omega

lemma c_even_ne_zero {k : ℕ} (hk : 1 ≤ k) (hk2 : k % 2 = 1) : c (2 * k) ≠ 0 := by
  rw [c_even' hk]
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h; simp [fl, c_one]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [c_odd (by omega)]; simp [fl]

/-! Windows of c and parity recognizability. -/

/-- The window of length L of c starting at position i + 1. -/
def Wc (L i : ℕ) : List ℕ := List.ofFn (fun j : Fin L => c (i + 1 + j.val))

lemma Wc_eq_iff {L i i' : ℕ} : Wc L i = Wc L i' ↔ ∀ k < L, c (i + 1 + k) = c (i' + 1 + k) := by
  constructor
  · intro h k hk
    have := congrArg (fun l => l[k]?) h
    simpa [Wc, List.getElem?_ofFn, hk] using this
  · intro h
    simp only [Wc, List.ofFn_inj]
    funext j; exact h j.val j.isLt

lemma c_one_two : c 2 = 3 := by
  rw [show (2 : ℕ) = 2 * 1 by norm_num, c_even' le_rfl, c_one]; rfl

/-- An even-start window of length 4 never equals an odd-start one. -/
lemma no_cross_c {k k' : ℕ} (hk : 1 ≤ k)
    (hw : ∀ j < 4, c (2 * k + j) = c (2 * k' + 1 + j)) : False := by
  rcases Nat.eq_zero_or_pos k' with h0 | hpos
  · subst h0
    have h1 := hw 1 (by norm_num)
    rw [c_odd hk] at h1
    simp only [Nat.mul_zero, Nat.zero_add] at h1
    rw [c_one_two] at h1; omega
  · have h0 := hw 0 (by norm_num)
    have h2 := hw 2 (by norm_num)
    rw [show 2 * k' + 1 + 0 = 2 * k' + 1 by ring, c_odd hpos] at h0
    rw [show 2 * k' + 1 + 2 = 2 * (k' + 1) + 1 by ring, c_odd (by omega)] at h2
    rcases Nat.mod_two_eq_zero_or_one k with hp | hp
    · have := c_even_ne_zero (k := k + 1) (by omega) (by omega)
      rw [show 2 * (k + 1) = 2 * k + 2 by ring] at this; exact this h2
    · exact c_even_ne_zero hk hp (by simpa using h0)

theorem c_parity {L i i' : ℕ} (hL : 4 ≤ L) (hw : Wc L i = Wc L i') : i % 2 = i' % 2 := by
  have hw' := Wc_eq_iff.mp hw
  by_contra hne
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · obtain ⟨k', rfl⟩ : ∃ k', i = 2 * k' := ⟨i / 2, by omega⟩
    obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ i' = 2 * k - 1 := ⟨(i' + 1) / 2, by omega, by omega⟩
    exact no_cross_c (k := k) (k' := k') hk1 (fun j hj => by
      have := hw' j (by omega)
      rw [show 2 * k - 1 + 1 + j = 2 * k + j by omega] at this
      exact this.symm)
  · obtain ⟨k', rfl⟩ : ∃ k', i' = 2 * k' := ⟨i' / 2, by omega⟩
    obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ i = 2 * k - 1 := ⟨(i + 1) / 2, by omega, by omega⟩
    exact no_cross_c (k := k) (k' := k') hk1 (fun j hj => by
      have := hw' j (by omega)
      rw [show 2 * k - 1 + 1 + j = 2 * k + j by omega] at this
      exact this)

/-! Right-special windows of c and the halving (BEP floor-walk) recursion. -/

def RSc (L : ℕ) : Set (List ℕ) :=
  {w | ∃ i i', Wc L i = w ∧ Wc L i' = w ∧ c (i + 1 + L) ≠ c (i' + 1 + L)}

lemma getD_Wc {L i j : ℕ} (hj : j < L) : (Wc L i).getD j 0 = c (i + 1 + j) := by
  simp [Wc, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj]

lemma fl_inj {x y : ℕ} (h : fl x = fl y) : x = y := by
  rw [← @fl_fl x, h, fl_fl]

lemma c_pos_odd {p : ℕ} (hp : p % 2 = 1) (h3 : 3 ≤ p) : c p = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  exact c_odd (by omega)

lemma c_pos_even {p : ℕ} (hp : p % 2 = 0) (h2 : 2 ≤ p) : c p = fl (c (p / 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k := ⟨p / 2, by omega⟩
  rw [c_even' (by omega)]; congr 2; omega

def phiE (M : ℕ) (w : List ℕ) : List ℕ := List.ofFn (fun j : Fin M => fl (w.getD (2 * j.val) 0))
def phiO (M : ℕ) (w : List ℕ) : List ℕ := List.ofFn (fun j : Fin M => fl (w.getD (2 * j.val + 1) 0))

/-- Long even-start window (start position 2k) as a function of the short window. -/
lemma Wc_even_start {M k : ℕ} (hk : 1 ≤ k) :
    phiE M (Wc (2 * M) (2 * k - 1)) = Wc M (k - 1) := by
  unfold phiE; conv_rhs => unfold Wc
  rw [List.ofFn_inj]; funext j
  rw [getD_Wc (by omega), c_pos_even (p := 2 * k - 1 + 1 + 2 * j.val) (by omega) (by omega),
    fl_fl]
  congr 1; omega

lemma Wc_odd_start {M k : ℕ} :
    phiO M (Wc (2 * M + 1) (2 * k)) = Wc M k := by
  unfold phiO; conv_rhs => unfold Wc
  rw [List.ofFn_inj]; funext j
  rw [getD_Wc (by omega), c_pos_even (p := 2 * k + 1 + (2 * j.val + 1)) (by omega) (by omega),
    fl_fl]
  congr 1; omega

/-- An even-start long window is determined by its short image. -/
lemma Wc_even_eq {M k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (h : Wc M (k - 1) = Wc M (k' - 1)) : Wc (2 * M) (2 * k - 1) = Wc (2 * M) (2 * k' - 1) := by
  rw [Wc_eq_iff] at h ⊢
  intro j hj
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · rw [c_pos_even (p := 2 * k - 1 + 1 + j) (by omega) (by omega),
      c_pos_even (p := 2 * k' - 1 + 1 + j) (by omega) (by omega)]
    have := h (j / 2) (by omega)
    rw [show k - 1 + 1 + j / 2 = (2 * k - 1 + 1 + j) / 2 by omega,
      show k' - 1 + 1 + j / 2 = (2 * k' - 1 + 1 + j) / 2 by omega] at this
    rw [this]
  · rw [c_pos_odd (p := 2 * k - 1 + 1 + j) (by omega) (by omega),
      c_pos_odd (p := 2 * k' - 1 + 1 + j) (by omega) (by omega)]

lemma Wc_odd_eq {M k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (h : Wc M k = Wc M k') : Wc (2 * M + 1) (2 * k) = Wc (2 * M + 1) (2 * k') := by
  rw [Wc_eq_iff] at h ⊢
  intro j hj
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · rw [c_pos_odd (p := 2 * k + 1 + j) (by omega) (by omega),
      c_pos_odd (p := 2 * k' + 1 + j) (by omega) (by omega)]
  · rw [c_pos_even (p := 2 * k + 1 + j) (by omega) (by omega),
      c_pos_even (p := 2 * k' + 1 + j) (by omega) (by omega)]
    have := h ((j - 1) / 2) (by omega)
    rw [show k + 1 + (j - 1) / 2 = (2 * k + 1 + j) / 2 by omega,
      show k' + 1 + (j - 1) / 2 = (2 * k' + 1 + j) / 2 by omega] at this
    rw [this]

/-- A window of length ≥ 2 starting at position 1 occurs only there. -/
lemma start_one_unique {M i : ℕ} (hM : 2 ≤ M) (h : Wc M i = Wc M 0) : i = 0 := by
  have h' := Wc_eq_iff.mp h
  have e0 := h' 0 (by omega)
  have e1 := h' 1 (by omega)
  simp only [Nat.zero_add, Nat.add_zero] at e0 e1
  rw [c_one] at e0
  rw [show (0 : ℕ) + 1 + 1 = 2 by norm_num, c_one_two] at e1
  by_contra hi
  rcases Nat.mod_two_eq_zero_or_one (i + 1) with hp | hp
  · rw [c_pos_odd (by omega) (by omega)] at e1; omega
  · rw [c_pos_odd hp (by omega)] at e0; omega

theorem RSc_even {M : ℕ} (hM : 2 ≤ M) : (RSc (2 * M)).ncard = (RSc M).ncard := by
  -- every occurrence of a word of RSc (2M) starts at an even position
  have even_start : ∀ w ∈ RSc (2 * M), ∃ k k', 1 ≤ k ∧ 1 ≤ k' ∧
      Wc (2 * M) (2 * k - 1) = w ∧ Wc (2 * M) (2 * k' - 1) = w ∧
      c (2 * k + 2 * M) ≠ c (2 * k' + 2 * M) := by
    rintro w ⟨i, i', h1, h2, h3⟩
    have hp := c_parity (by omega) (h1.trans h2.symm)
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exfalso; apply h3
      rw [c_pos_odd (p := i + 1 + 2 * M) (by omega) (by omega),
        c_pos_odd (p := i' + 1 + 2 * M) (by omega) (by omega)]
    · refine ⟨(i + 1) / 2, (i' + 1) / 2, by omega, by omega, ?_, ?_, ?_⟩
      · rw [show 2 * ((i + 1) / 2) - 1 = i by omega]; exact h1
      · rw [show 2 * ((i' + 1) / 2) - 1 = i' by omega]; exact h2
      · rw [show 2 * ((i + 1) / 2) + 2 * M = i + 1 + 2 * M by omega,
          show 2 * ((i' + 1) / 2) + 2 * M = i' + 1 + 2 * M by omega]; exact h3
  apply Set.ncard_congr (fun w _ => phiE M w)
  · intro w hw
    obtain ⟨k, k', hk, hk', h1, h2, h3⟩ := even_start w hw
    refine ⟨k - 1, k' - 1, ?_, ?_, ?_⟩
    · rw [← h1, Wc_even_start hk]
    · rw [← h2, Wc_even_start hk']
    · intro e; apply h3
      rw [c_pos_even (p := 2 * k + 2 * M) (by omega) (by omega),
        c_pos_even (p := 2 * k' + 2 * M) (by omega) (by omega)]
      rw [show (2 * k + 2 * M) / 2 = k - 1 + 1 + M by omega,
        show (2 * k' + 2 * M) / 2 = k' - 1 + 1 + M by omega, e]
  · intro w1 w2 hw1 hw2 he
    obtain ⟨k1, _, hk1, _, h1, _, _⟩ := even_start w1 hw1
    obtain ⟨k2, _, hk2, _, h2, _, _⟩ := even_start w2 hw2
    rw [← h1, ← h2] at he ⊢
    rw [Wc_even_start hk1, Wc_even_start hk2] at he
    exact Wc_even_eq hk1 hk2 he
  · rintro v ⟨i, i', h1, h2, h3⟩
    refine ⟨Wc (2 * M) (2 * (i + 1) - 1), ⟨2 * (i + 1) - 1, 2 * (i' + 1) - 1, rfl,
      ?_, ?_⟩, ?_⟩
    · apply Wc_even_eq (by omega) (by omega)
      rw [show i' + 1 - 1 = i' by omega, show i + 1 - 1 = i by omega, h2, h1]
    · rw [c_pos_even (p := 2 * (i + 1) - 1 + 1 + 2 * M) (by omega) (by omega),
        c_pos_even (p := 2 * (i' + 1) - 1 + 1 + 2 * M) (by omega) (by omega)]
      rw [show (2 * (i + 1) - 1 + 1 + 2 * M) / 2 = i + 1 + M by omega,
        show (2 * (i' + 1) - 1 + 1 + 2 * M) / 2 = i' + 1 + M by omega]
      exact fun e => h3 (fl_inj e)
    · rw [Wc_even_start (by omega), show i + 1 - 1 = i by omega, h1]

theorem RSc_odd {M : ℕ} (hM : 2 ≤ M) : (RSc (2 * M + 1)).ncard = (RSc M).ncard := by
  have odd_start : ∀ w ∈ RSc (2 * M + 1), ∃ k k', 1 ≤ k ∧ 1 ≤ k' ∧
      Wc (2 * M + 1) (2 * k) = w ∧ Wc (2 * M + 1) (2 * k') = w ∧
      c (2 * k + 1 + (2 * M + 1)) ≠ c (2 * k' + 1 + (2 * M + 1)) := by
    rintro w ⟨i, i', h1, h2, h3⟩
    have hp := c_parity (by omega) (h1.trans h2.symm)
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have hk : 1 ≤ i / 2 := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        have hi'0 : i' = 0 := by
          by_contra hne
          have := (Wc_eq_iff.mp (h2.trans h1.symm)) 0 (by omega)
          simp only [Nat.zero_add, Nat.add_zero] at this
          rw [c_one, c_pos_odd (by omega) (by omega)] at this; omega
        subst hi'0; exact h3 rfl
      have hk' : 1 ≤ i' / 2 := by
        by_contra h0
        have hi0 : i' = 0 := by omega
        subst hi0
        have := (Wc_eq_iff.mp (h1.trans h2.symm)) 0 (by omega)
        simp only [Nat.zero_add, Nat.add_zero] at this
        rw [c_one, c_pos_odd (by omega) (by omega)] at this; omega
      refine ⟨i / 2, i' / 2, hk, hk', ?_, ?_, ?_⟩
      · rw [show 2 * (i / 2) = i by omega]; exact h1
      · rw [show 2 * (i' / 2) = i' by omega]; exact h2
      · rw [show 2 * (i / 2) = i by omega, show 2 * (i' / 2) = i' by omega]; exact h3
    · exfalso; apply h3
      rw [c_pos_odd (p := i + 1 + (2 * M + 1)) (by omega) (by omega),
        c_pos_odd (p := i' + 1 + (2 * M + 1)) (by omega) (by omega)]
  apply Set.ncard_congr (fun w _ => phiO M w)
  · intro w hw
    obtain ⟨k, k', hk, hk', h1, h2, h3⟩ := odd_start w hw
    refine ⟨k, k', ?_, ?_, ?_⟩
    · rw [← h1, Wc_odd_start]
    · rw [← h2, Wc_odd_start]
    · intro e; apply h3
      rw [c_pos_even (p := 2 * k + 1 + (2 * M + 1)) (by omega) (by omega),
        c_pos_even (p := 2 * k' + 1 + (2 * M + 1)) (by omega) (by omega)]
      rw [show (2 * k + 1 + (2 * M + 1)) / 2 = k + 1 + M by omega,
        show (2 * k' + 1 + (2 * M + 1)) / 2 = k' + 1 + M by omega, e]
  · intro w1 w2 hw1 hw2 he
    obtain ⟨k1, _, hk1, _, h1, _, _⟩ := odd_start w1 hw1
    obtain ⟨k2, _, hk2, _, h2, _, _⟩ := odd_start w2 hw2
    rw [← h1, ← h2] at he ⊢
    rw [Wc_odd_start, Wc_odd_start] at he
    exact Wc_odd_eq hk1 hk2 he
  · rintro v ⟨i, i', h1, h2, h3⟩
    have hi : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      have := start_one_unique hM (h2.trans h1.symm)
      subst this; exact h3 rfl
    have hi' : 1 ≤ i' := by
      by_contra h0
      have hi0 : i' = 0 := by omega
      subst hi0
      have := start_one_unique hM (h1.trans h2.symm)
      subst this; exact h3 rfl
    refine ⟨Wc (2 * M + 1) (2 * i), ⟨2 * i, 2 * i', rfl, ?_, ?_⟩, ?_⟩
    · exact Wc_odd_eq hi' hi (h2.trans h1.symm)
    · rw [c_pos_even (p := 2 * i + 1 + (2 * M + 1)) (by omega) (by omega),
        c_pos_even (p := 2 * i' + 1 + (2 * M + 1)) (by omega) (by omega)]
      rw [show (2 * i + 1 + (2 * M + 1)) / 2 = i + 1 + M by omega,
        show (2 * i' + 1 + (2 * M + 1)) / 2 = i' + 1 + M by omega]
      exact fun e => h3 (fl_inj e)
    · rw [Wc_odd_start, h1]

/-! Base values via BEP locality: every window recurs below 6 * 2^K. -/

lemma v2_lt {i K : ℕ} (hi0 : 0 < i) (hiK : i < 2 ^ K) : padicValNat 2 i < K := by
  have h := Nat.le_of_dvd hi0 (pow_padicValNat_dvd (p := 2) (n := i))
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h hiK)

lemma v2_add {x i K : ℕ} (hx : 2 ^ K ∣ x) (hi0 : 0 < i) (hiK : i < 2 ^ K) :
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

lemma c_far {x s K : ℕ} (hx : 2 ^ K ∣ x) (hx0 : 0 < x) (hs0 : 0 < s) (hsK : s < 2 ^ K) :
    c (x + s) = t s := by
  have hv := v2_add hx hs0 hsK
  have hle : 2 ^ K ≤ x := Nat.le_of_dvd hx0 hx
  have h1 : 2 ^ padicValNat 2 s < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) (v2_lt hs0 hsK)
  simp only [c, t, P, hv]
  rw [if_neg (by omega)]; ring

lemma c_shift_eq {x x' s K : ℕ} (hx : 2 ^ K ∣ x) (hx' : 2 ^ K ∣ x') (hx0 : 0 < x) (hx'0 : 0 < x')
    (hy : c (x + 2 ^ K) = c (x' + 2 ^ K)) (hs0 : 1 ≤ s) (hs : s < 2 ^ (K + 1)) :
    c (x + s) = c (x' + s) := by
  have hP : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  rcases lt_trichotomy s (2 ^ K) with hlt | heq | hgt
  · rw [c_far hx hx0 (by omega) hlt, c_far hx' hx'0 (by omega) hlt]
  · rw [heq]; exact hy
  · have e : x + s = (x + 2 ^ K) + (s - 2 ^ K) := by omega
    have e' : x' + s = (x' + 2 ^ K) + (s - 2 ^ K) := by omega
    rw [e, e', c_far (dvd_add hx dvd_rfl) (by omega) (by omega) (by omega),
      c_far (dvd_add hx' dvd_rfl) (by omega) (by omega) (by omega)]

lemma c_two_pow (k : ℕ) : c (2 ^ k) = k % 2 + 2 := by
  simp [c, t, P, padicValNat.prime_pow]

lemma c_three_mul (k : ℕ) : c (3 * 2 ^ k) = k % 2 := by
  have hv : padicValNat 2 (3 * 2 ^ k) = k := by
    rw [padicValNat.mul (by norm_num) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]; ring
  have hpos : 0 < 2 ^ k := by positivity
  have : 3 * 2 ^ k ≠ 2 ^ k := by omega
  simp [c, t, P, hv, this]

/-- Every window of length L + 1 (L + 1 ≤ 2^K) recurs at a start below 6 * 2^K. -/
theorem c_rep (L K : ℕ) (hK : 1 ≤ K) (hL : L + 1 ≤ 2 ^ K) (i : ℕ) :
    ∃ i' < 6 * 2 ^ K, ∀ j < L + 1, c (i + 1 + j) = c (i' + 1 + j) := by
  by_cases hi : i < 6 * 2 ^ K
  · exact ⟨i, hi, fun _ _ => rfl⟩
  set Q := 2 ^ K with hQ
  have hQ0 : 0 < Q := by positivity
  have hdm := Nat.div_add_mod i Q
  have hr : i % Q < Q := Nat.mod_lt _ hQ0
  set r := i % Q
  set x := Q * (i / Q)
  have hx : Q ∣ x := dvd_mul_right _ _
  have hx0 : 0 < x := by omega
  have key : ∀ x', Q ∣ x' → 0 < x' → x' + r < 6 * Q → c (x + Q) = c (x' + Q) →
      ∃ i' < 6 * Q, ∀ j < L + 1, c (i + 1 + j) = c (i' + 1 + j) := by
    intro x' hx' hx'0 hb hy
    refine ⟨x' + r, hb, fun j hj => ?_⟩
    rw [show i + 1 + j = x + (r + 1 + j) by omega, show x' + r + 1 + j = x' + (r + 1 + j) by omega]
    have hP : 2 ^ (K + 1) = 2 * Q := by rw [pow_succ]; ring
    exact c_shift_eq hx hx' hx0 hx'0 hy (by omega) (by omega)
  have hc := c_le (x + Q)
  have e1 : Q + Q = 2 ^ (K + 1) := by rw [pow_succ]; omega
  have e2 : 3 * Q + Q = 2 ^ (K + 2) := by rw [pow_add]; omega
  have e3 : 2 * Q + Q = 3 * 2 ^ K := by omega
  have e4 : 5 * Q + Q = 3 * 2 ^ (K + 1) := by rw [pow_succ]; omega
  have p1 := c_two_pow (K + 1); have p2 := c_two_pow (K + 2)
  have p3 := c_three_mul K; have p4 := c_three_mul (K + 1)
  rw [← e1] at p1; rw [← e2] at p2; rw [← e3] at p3; rw [← e4] at p4
  have hK2 : (K + 1) % 2 ≠ K % 2 := by omega
  -- the value c (x + Q) is one of the four values met at the candidates
  have cases4 : c (x + Q) = c (Q + Q) ∨ c (x + Q) = c (3 * Q + Q) ∨
      c (x + Q) = c (2 * Q + Q) ∨ c (x + Q) = c (5 * Q + Q) := by
    rw [p1, p2, p3, p4]; omega
  rcases cases4 with h | h | h | h
  · exact key Q dvd_rfl hQ0 (by omega) h
  · exact key (3 * Q) (dvd_mul_left _ _) (by omega) (by omega) h
  · exact key (2 * Q) (dvd_mul_left _ _) (by omega) (by omega) h
  · exact key (5 * Q) (dvd_mul_left _ _) (by omega) (by omega) h

def v2f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n ≠ 0 ∧ n % 2 = 0 then v2f f (n / 2) + 1 else 0

lemma v2f_eq : ∀ f n, n < f → v2f f n = padicValNat 2 n := by
  intro f
  induction f with
  | zero => intro n h; omega
  | succ f ih =>
    intro n hn
    simp only [v2f]
    split_ifs with h
    · rw [ih (n / 2) (by omega)]
      have e : n = 2 * (n / 2) := by omega
      conv_rhs => rw [e]
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      ring
    · by_cases h0 : n = 0
      · subst h0; simp
      · exact (padicValNat.eq_zero_of_not_dvd (by omega)).symm

def cc (j : ℕ) : ℕ := v2f (j + 2) j % 2 + 2 * (if j = 2 ^ v2f (j + 2) j then 1 else 0)

lemma c_eq_cc (j : ℕ) : c j = cc j := by
  unfold c t P cc; rw [v2f_eq (j + 2) j (by omega)]

def Wcc (L i : ℕ) : List ℕ := List.ofFn (fun j : Fin L => cc (i + 1 + j.val))

lemma Wc_eq_Wcc (L i : ℕ) : Wc L i = Wcc L i := by
  simp only [Wc, Wcc]; congr 1; funext j; exact c_eq_cc _

def RScN (L N : ℕ) : Finset (List ℕ) :=
  ((Finset.range N).image (Wcc L)).filter (fun w => ∃ i ∈ Finset.range N, ∃ i' ∈ Finset.range N,
    Wcc L i = w ∧ Wcc L i' = w ∧ cc (i + 1 + L) ≠ cc (i' + 1 + L))

lemma RSc_eq_N {L N : ℕ} (hrep : ∀ i, ∃ i' < N, ∀ j < L + 1, c (i + 1 + j) = c (i' + 1 + j)) :
    RSc L = ↑(RScN L N) := by
  ext w
  simp only [RSc, RScN, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, i', h1, h2, h3⟩
    obtain ⟨j, hj, ej⟩ := hrep i
    obtain ⟨j', hj', ej'⟩ := hrep i'
    have w1 : Wc L j = w := by rw [← h1]; exact Wc_eq_iff.mpr (fun k hk => (ej k (by omega)).symm)
    have w2 : Wc L j' = w := by rw [← h2]; exact Wc_eq_iff.mpr (fun k hk => (ej' k (by omega)).symm)
    refine ⟨⟨j, hj, by rw [← Wc_eq_Wcc]; exact w1⟩, j, hj, j', hj', by rw [← Wc_eq_Wcc]; exact w1,
      by rw [← Wc_eq_Wcc]; exact w2, ?_⟩
    rw [← c_eq_cc, ← c_eq_cc, ← ej L (by omega), ← ej' L (by omega)]; exact h3
  · rintro ⟨_, i, _, i', _, h1, h2, h3⟩
    refine ⟨i, i', by rw [Wc_eq_Wcc]; exact h1, by rw [Wc_eq_Wcc]; exact h2, ?_⟩
    rw [c_eq_cc, c_eq_cc]; exact h3

theorem RSc_two : (RSc 2).ncard = 3 := by
  rw [RSc_eq_N (c_rep 2 2 (by norm_num) (by norm_num)), Set.ncard_coe_finset]
  decide

theorem RSc_three : (RSc 3).ncard = 1 := by
  rw [RSc_eq_N (c_rep 3 2 (by norm_num) (by norm_num)), Set.ncard_coe_finset]
  decide

/-- Closed form, by the BEP floor walk L ↦ ⌊L/2⌋ down to 2 or 3. -/
theorem RSc_formula : ∀ m q : ℕ, 1 ≤ m → q < 2 ^ m →
    (RSc (2 ^ m + q)).ncard = if q < 2 ^ (m - 1) then 3 else 1 := by
  intro m q hm hq
  induction m, hm using Nat.le_induction generalizing q with
  | base =>
    interval_cases q
    · simpa using RSc_two
    · simpa using RSc_three
  | succ m hm ih =>
    have hP : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hM : 2 ≤ 2 ^ m + q / 2 := by omega
    have := ih (q / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) by omega, RSc_even hM, this,
        show m + 1 - 1 = m by omega]
      by_cases h : q / 2 < 2 ^ (m - 1) <;> simp only [h, if_true, if_false] <;>
        split_ifs <;> omega
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) + 1 by omega, RSc_odd hM, this,
        show m + 1 - 1 = m by omega]
      by_cases h : q / 2 < 2 ^ (m - 1) <;> simp only [h, if_true, if_false] <;>
        split_ifs <;> omega

/-! Refined right-special counts: an optional left partial letter lam (c i), the window,
a right observation rho of the next letter, and right-special when nu of the next letter differs.
These carry the partial blocks of g at the window ends. -/

def keyF (lft : Bool) (lam rho : ℕ → Bool) (L i : ℕ) : Bool × List ℕ × Bool :=
  (if lft then lam (c i) else false, Wc L i, rho (c (i + 1 + L)))

def RSF (lft : Bool) (lam rho nu : ℕ → Bool) (L : ℕ) : Set (Bool × List ℕ × Bool) :=
  {x | ∃ i i', (lft = true → 1 ≤ i ∧ 1 ≤ i') ∧ keyF lft lam rho L i = x ∧
    keyF lft lam rho L i' = x ∧ nu (c (i + 1 + L)) ≠ nu (c (i' + 1 + L))}

def inv (σ : Bool → Bool) (b : Bool) : Bool := decide (σ true = b)

lemma inv_apply {σ : Bool → Bool} (hσ : Function.Injective σ) (x : Bool) : inv σ (σ x) = x := by
  cases x
  · simp only [inv, decide_eq_false_iff_not]; intro h; exact Bool.noConfusion (hσ h)
  · simp [inv]

structure Compat (lam rho nu : ℕ → Bool) where
  sl : Bool → Bool
  sr : Bool → Bool
  sl_inj : Function.Injective sl
  sr_inj : Function.Injective sr
  hl : ∀ x, lam (fl x) = sl (lam x)
  hr : ∀ x, rho (fl x) = sr (rho x)
  hn : ∀ x y, nu (fl x) = nu (fl y) ↔ nu x = nu y

section halving
variable {lam rho nu : ℕ → Bool} (H : Compat lam rho nu)
include H

/-- No left letter, even length: halving bijection. -/
theorem RSF_even0 {M : ℕ} (hM : 2 ≤ M) :
    (RSF false lam rho nu (2 * M)).ncard = (RSF false lam rho nu M).ncard := by
  have even_start : ∀ x ∈ RSF false lam rho nu (2 * M), ∃ k k', 1 ≤ k ∧ 1 ≤ k' ∧
      keyF false lam rho (2 * M) (2 * k - 1) = x ∧ keyF false lam rho (2 * M) (2 * k' - 1) = x ∧
      nu (c (k + M)) ≠ nu (c (k' + M)) := by
    rintro x ⟨i, i', -, h1, h2, h3⟩
    have hp := c_parity (by omega) ((congrArg (fun y => y.2.1) h1).trans
      (congrArg (fun y => y.2.1) h2).symm)
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exfalso; apply h3
      rw [c_pos_odd (p := i + 1 + 2 * M) (by omega) (by omega),
        c_pos_odd (p := i' + 1 + 2 * M) (by omega) (by omega)]
    · refine ⟨(i + 1) / 2, (i' + 1) / 2, by omega, by omega, ?_, ?_, ?_⟩
      · rw [show 2 * ((i + 1) / 2) - 1 = i by omega]; exact h1
      · rw [show 2 * ((i' + 1) / 2) - 1 = i' by omega]; exact h2
      · intro e; apply h3
        rw [c_pos_even (p := i + 1 + 2 * M) (by omega) (by omega),
          c_pos_even (p := i' + 1 + 2 * M) (by omega) (by omega), H.hn,
          show (i + 1 + 2 * M) / 2 = (i + 1) / 2 + M by omega,
          show (i' + 1 + 2 * M) / 2 = (i' + 1) / 2 + M by omega]
        exact e
  have nxt : ∀ k, 1 ≤ k → c (2 * k - 1 + 1 + 2 * M) = fl (c (k - 1 + 1 + M)) := by
    intro k hk
    rw [c_pos_even (p := 2 * k - 1 + 1 + 2 * M) (by omega) (by omega)]
    congr 2; omega
  have kmap : ∀ k, 1 ≤ k → (fun y : Bool × List ℕ × Bool => (y.1, phiE M y.2.1, inv H.sr y.2.2))
      (keyF false lam rho (2 * M) (2 * k - 1)) = keyF false lam rho M (k - 1) := by
    intro k hk
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    refine ⟨Wc_even_start hk, ?_⟩
    rw [nxt k hk, H.hr, inv_apply H.sr_inj]
  apply Set.ncard_congr (fun y _ => (y.1, phiE M y.2.1, inv H.sr y.2.2))
  · intro x hx
    obtain ⟨k, k', hk, hk', h1, h2, h3⟩ := even_start x hx
    refine ⟨k - 1, k' - 1, by simp, ?_, ?_, ?_⟩
    · rw [← kmap k hk, h1]
    · rw [← kmap k' hk', h2]
    · rw [show k - 1 + 1 + M = k + M by omega, show k' - 1 + 1 + M = k' + M by omega]; exact h3
  · intro x1 x2 hx1 hx2 he
    obtain ⟨k1, _, hk1, _, h1, _, _⟩ := even_start x1 hx1
    obtain ⟨k2, _, hk2, _, h2, _, _⟩ := even_start x2 hx2
    rw [← h1, ← h2] at he ⊢
    have e1 := kmap k1 hk1
    have e2 := kmap k2 hk2
    simp only at e1 e2 he
    rw [e1, e2] at he
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at he ⊢
    refine ⟨Wc_even_eq hk1 hk2 he.1, ?_⟩
    rw [nxt k1 hk1, nxt k2 hk2, H.hr, H.hr, he.2]
  · rintro y ⟨i, i', -, h1, h2, h3⟩
    refine ⟨keyF false lam rho (2 * M) (2 * (i + 1) - 1), ⟨2 * (i + 1) - 1, 2 * (i' + 1) - 1,
      by simp, rfl, ?_, ?_⟩, ?_⟩
    · simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
      have hw : Wc M i' = Wc M i := (congrArg (fun y => y.2.1) h2).trans
        (congrArg (fun y => y.2.1) h1).symm
      have hb : rho (c (i' + 1 + M)) = rho (c (i + 1 + M)) := (congrArg (fun y => y.2.2) h2).trans
        (congrArg (fun y => y.2.2) h1).symm
      refine ⟨Wc_even_eq (by omega) (by omega) (by simpa using hw), ?_⟩
      rw [nxt (i' + 1) (by omega), nxt (i + 1) (by omega), H.hr, H.hr]
      simp only [Nat.add_sub_cancel]; rw [hb]
    · rw [nxt (i + 1) (by omega), nxt (i' + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [Ne, H.hn]; exact h3
    · have := kmap (i + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [this, h1]

/-- No left letter, odd length. -/
theorem RSF_odd0 {M : ℕ} (hM : 2 ≤ M) :
    (RSF false lam rho nu (2 * M + 1)).ncard = (RSF false lam rho nu M).ncard := by
  have nxt : ∀ k, c (2 * k + 1 + (2 * M + 1)) = fl (c (k + 1 + M)) := by
    intro k
    rw [c_pos_even (p := 2 * k + 1 + (2 * M + 1)) (by omega) (by omega)]
    congr 2; omega
  have odd_start : ∀ x ∈ RSF false lam rho nu (2 * M + 1), ∃ k k', 1 ≤ k ∧ 1 ≤ k' ∧
      keyF false lam rho (2 * M + 1) (2 * k) = x ∧ keyF false lam rho (2 * M + 1) (2 * k') = x ∧
      nu (c (k + 1 + M)) ≠ nu (c (k' + 1 + M)) := by
    rintro x ⟨i, i', -, h1, h2, h3⟩
    have hw : Wc (2 * M + 1) i = Wc (2 * M + 1) i' :=
      (congrArg (fun y => y.2.1) h1).trans (congrArg (fun y => y.2.1) h2).symm
    have hp := c_parity (by omega) hw
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have first : ∀ a b : ℕ, b % 2 = 0 →
          Wc (2 * M + 1) a = Wc (2 * M + 1) b → a = 0 → b = 0 := by
        intro a b hb hab ha0
        subst ha0
        by_contra hb0
        have := (Wc_eq_iff.mp hab.symm) 0 (by omega)
        simp only [Nat.zero_add, Nat.add_zero] at this
        rw [c_one, c_pos_odd (by omega) (by omega)] at this; omega
      have hk : 1 ≤ i / 2 := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have := first i i' (by omega) hw hi0
        subst hi0; subst this; exact h3 rfl
      have hk' : 1 ≤ i' / 2 := by
        by_contra h0
        have hi0 : i' = 0 := by omega
        have := first i' i hi hw.symm hi0
        subst hi0; subst this; exact h3 rfl
      refine ⟨i / 2, i' / 2, hk, hk', ?_, ?_, ?_⟩
      · rw [show 2 * (i / 2) = i by omega]; exact h1
      · rw [show 2 * (i' / 2) = i' by omega]; exact h2
      · intro e; apply h3
        rw [show i = 2 * (i / 2) by omega, show i' = 2 * (i' / 2) by omega, nxt, nxt, H.hn]
        exact e
    · exfalso; apply h3
      rw [c_pos_odd (p := i + 1 + (2 * M + 1)) (by omega) (by omega),
        c_pos_odd (p := i' + 1 + (2 * M + 1)) (by omega) (by omega)]
  have kmap : ∀ k, (fun y : Bool × List ℕ × Bool => (y.1, phiO M y.2.1, inv H.sr y.2.2))
      (keyF false lam rho (2 * M + 1) (2 * k)) = keyF false lam rho M k := by
    intro k
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    refine ⟨Wc_odd_start, ?_⟩
    rw [nxt k, H.hr, inv_apply H.sr_inj]
  apply Set.ncard_congr (fun y _ => (y.1, phiO M y.2.1, inv H.sr y.2.2))
  · intro x hx
    obtain ⟨k, k', hk, hk', h1, h2, h3⟩ := odd_start x hx
    exact ⟨k, k', by simp, by rw [← kmap k, h1], by rw [← kmap k', h2], h3⟩
  · intro x1 x2 hx1 hx2 he
    obtain ⟨k1, _, hk1, _, h1, _, _⟩ := odd_start x1 hx1
    obtain ⟨k2, _, hk2, _, h2, _, _⟩ := odd_start x2 hx2
    rw [← h1, ← h2] at he ⊢
    have e1 := kmap k1
    have e2 := kmap k2
    simp only at e1 e2 he
    rw [e1, e2] at he
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at he ⊢
    refine ⟨Wc_odd_eq hk1 hk2 he.1, ?_⟩
    rw [nxt k1, nxt k2, H.hr, H.hr, he.2]
  · rintro y ⟨i, i', -, h1, h2, h3⟩
    have hw : Wc M i' = Wc M i := (congrArg (fun y => y.2.1) h2).trans
      (congrArg (fun y => y.2.1) h1).symm
    have hb : rho (c (i' + 1 + M)) = rho (c (i + 1 + M)) := (congrArg (fun y => y.2.2) h2).trans
      (congrArg (fun y => y.2.2) h1).symm
    have hi : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      have := start_one_unique hM hw
      subst this; exact h3 rfl
    have hi' : 1 ≤ i' := by
      by_contra h0
      have hi0 : i' = 0 := by omega
      subst hi0
      have := start_one_unique hM hw.symm
      subst this; exact h3 rfl
    refine ⟨keyF false lam rho (2 * M + 1) (2 * i), ⟨2 * i, 2 * i', by simp, rfl, ?_, ?_⟩, ?_⟩
    · simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
      refine ⟨Wc_odd_eq hi' hi hw, ?_⟩
      rw [nxt, nxt, H.hr, H.hr, hb]
    · rw [nxt, nxt, Ne, H.hn]; exact h3
    · exact (kmap i).trans h1

/-- Left letter, even length: reduces to no left letter at half length. -/
theorem RSF_even1 {M : ℕ} (hM : 2 ≤ M) :
    (RSF true lam rho nu (2 * M)).ncard = (RSF false lam rho nu M).ncard := by
  have nxt : ∀ k, 1 ≤ k → c (2 * k - 1 + 1 + 2 * M) = fl (c (k - 1 + 1 + M)) := by
    intro k hk
    rw [c_pos_even (p := 2 * k - 1 + 1 + 2 * M) (by omega) (by omega)]
    congr 2; omega
  have even_start : ∀ x ∈ RSF true lam rho nu (2 * M), ∃ k k', 2 ≤ k ∧ 2 ≤ k' ∧
      keyF true lam rho (2 * M) (2 * k - 1) = x ∧ keyF true lam rho (2 * M) (2 * k' - 1) = x ∧
      nu (c (k + M)) ≠ nu (c (k' + M)) := by
    rintro x ⟨i, i', hpos, h1, h2, h3⟩
    obtain ⟨hi1, hi1'⟩ := hpos rfl
    have hw : Wc (2 * M) i = Wc (2 * M) i' :=
      (congrArg (fun y => y.2.1) h1).trans (congrArg (fun y => y.2.1) h2).symm
    have hp := c_parity (by omega) hw
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exfalso; apply h3
      rw [c_pos_odd (p := i + 1 + 2 * M) (by omega) (by omega),
        c_pos_odd (p := i' + 1 + 2 * M) (by omega) (by omega)]
    · have half : Wc M ((i + 1) / 2 - 1) = Wc M ((i' + 1) / 2 - 1) := by
        rw [← Wc_even_start (M := M) (k := (i + 1) / 2) (by omega),
          ← Wc_even_start (M := M) (k := (i' + 1) / 2) (by omega),
          show 2 * ((i + 1) / 2) - 1 = i by omega,
          show 2 * ((i' + 1) / 2) - 1 = i' by omega, hw]
      have hk : 2 ≤ (i + 1) / 2 := by
        by_contra h0
        have e : (i + 1) / 2 - 1 = 0 := by omega
        rw [e] at half
        have := start_one_unique hM half.symm
        have hii : i = i' := by omega
        subst hii; exact h3 rfl
      have hk' : 2 ≤ (i' + 1) / 2 := by
        by_contra h0
        have e : (i' + 1) / 2 - 1 = 0 := by omega
        rw [e] at half
        have := start_one_unique hM half
        have hii : i = i' := by omega
        subst hii; exact h3 rfl
      refine ⟨(i + 1) / 2, (i' + 1) / 2, hk, hk', ?_, ?_, ?_⟩
      · rw [show 2 * ((i + 1) / 2) - 1 = i by omega]; exact h1
      · rw [show 2 * ((i' + 1) / 2) - 1 = i' by omega]; exact h2
      · intro e; apply h3
        rw [c_pos_even (p := i + 1 + 2 * M) (by omega) (by omega),
          c_pos_even (p := i' + 1 + 2 * M) (by omega) (by omega), H.hn,
          show (i + 1 + 2 * M) / 2 = (i + 1) / 2 + M by omega,
          show (i' + 1 + 2 * M) / 2 = (i' + 1) / 2 + M by omega]
        exact e
  have kmap : ∀ k, 1 ≤ k → (fun y : Bool × List ℕ × Bool => (false, phiE M y.2.1, inv H.sr y.2.2))
      (keyF true lam rho (2 * M) (2 * k - 1)) = keyF false lam rho M (k - 1) := by
    intro k hk
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    refine ⟨Wc_even_start hk, ?_⟩
    rw [nxt k hk, H.hr, inv_apply H.sr_inj]
  have left0 : ∀ k, 2 ≤ k → c (2 * k - 1) = 0 := fun k hk => c_pos_odd (by omega) (by omega)
  apply Set.ncard_congr (fun y _ => (false, phiE M y.2.1, inv H.sr y.2.2))
  · intro x hx
    obtain ⟨k, k', hk, hk', h1, h2, h3⟩ := even_start x hx
    refine ⟨k - 1, k' - 1, by simp, ?_, ?_, ?_⟩
    · rw [← kmap k (by omega), h1]
    · rw [← kmap k' (by omega), h2]
    · rw [show k - 1 + 1 + M = k + M by omega, show k' - 1 + 1 + M = k' + M by omega]; exact h3
  · intro x1 x2 hx1 hx2 he
    obtain ⟨k1, _, hk1, _, h1, _, _⟩ := even_start x1 hx1
    obtain ⟨k2, _, hk2, _, h2, _, _⟩ := even_start x2 hx2
    rw [← h1, ← h2] at he ⊢
    have e1 := kmap k1 (by omega)
    have e2 := kmap k2 (by omega)
    simp only at e1 e2 he
    rw [e1, e2] at he
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at he ⊢
    refine ⟨by rw [left0 k1 hk1, left0 k2 hk2], Wc_even_eq (by omega) (by omega) he.1, ?_⟩
    rw [nxt k1 (by omega), nxt k2 (by omega), H.hr, H.hr, he.2]
  · rintro y ⟨i, i', -, h1, h2, h3⟩
    have hw : Wc M i' = Wc M i := (congrArg (fun y => y.2.1) h2).trans
      (congrArg (fun y => y.2.1) h1).symm
    have hb : rho (c (i' + 1 + M)) = rho (c (i + 1 + M)) := (congrArg (fun y => y.2.2) h2).trans
      (congrArg (fun y => y.2.2) h1).symm
    have hi : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      have := start_one_unique hM hw
      subst this; exact h3 rfl
    have hi' : 1 ≤ i' := by
      by_contra h0
      have hi0 : i' = 0 := by omega
      subst hi0
      have := start_one_unique hM hw.symm
      subst this; exact h3 rfl
    refine ⟨keyF true lam rho (2 * M) (2 * (i + 1) - 1), ⟨2 * (i + 1) - 1, 2 * (i' + 1) - 1,
      fun _ => ⟨by omega, by omega⟩, rfl, ?_, ?_⟩, ?_⟩
    · simp only [keyF, ↓reduceIte, Prod.mk.injEq]
      refine ⟨by rw [left0 (i' + 1) (by omega), left0 (i + 1) (by omega)],
        Wc_even_eq (by omega) (by omega) (by simpa using hw), ?_⟩
      rw [nxt (i' + 1) (by omega), nxt (i + 1) (by omega), H.hr, H.hr]
      simp only [Nat.add_sub_cancel]; rw [hb]
    · rw [nxt (i + 1) (by omega), nxt (i' + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [Ne, H.hn]; exact h3
    · have := kmap (i + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [this, h1]

/-- Left letter, odd length: halving keeps the left letter. -/
theorem RSF_odd1 {M : ℕ} (hM : 2 ≤ M) :
    (RSF true lam rho nu (2 * M + 1)).ncard = (RSF true lam rho nu M).ncard := by
  have nxt : ∀ k, c (2 * k + 1 + (2 * M + 1)) = fl (c (k + 1 + M)) := by
    intro k
    rw [c_pos_even (p := 2 * k + 1 + (2 * M + 1)) (by omega) (by omega)]
    congr 2; omega
  have odd_start : ∀ x ∈ RSF true lam rho nu (2 * M + 1), ∃ k k', 1 ≤ k ∧ 1 ≤ k' ∧
      keyF true lam rho (2 * M + 1) (2 * k) = x ∧ keyF true lam rho (2 * M + 1) (2 * k') = x ∧
      nu (c (k + 1 + M)) ≠ nu (c (k' + 1 + M)) := by
    rintro x ⟨i, i', hpos, h1, h2, h3⟩
    obtain ⟨hi1, hi1'⟩ := hpos rfl
    have hw : Wc (2 * M + 1) i = Wc (2 * M + 1) i' :=
      (congrArg (fun y => y.2.1) h1).trans (congrArg (fun y => y.2.1) h2).symm
    have hp := c_parity (by omega) hw
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · refine ⟨i / 2, i' / 2, by omega, by omega, ?_, ?_, ?_⟩
      · rw [show 2 * (i / 2) = i by omega]; exact h1
      · rw [show 2 * (i' / 2) = i' by omega]; exact h2
      · intro e; apply h3
        rw [show i = 2 * (i / 2) by omega, show i' = 2 * (i' / 2) by omega, nxt, nxt, H.hn]
        exact e
    · exfalso; apply h3
      rw [c_pos_odd (p := i + 1 + (2 * M + 1)) (by omega) (by omega),
        c_pos_odd (p := i' + 1 + (2 * M + 1)) (by omega) (by omega)]
  have kmap : ∀ k, 1 ≤ k → (fun y : Bool × List ℕ × Bool =>
      (inv H.sl y.1, phiO M y.2.1, inv H.sr y.2.2))
      (keyF true lam rho (2 * M + 1) (2 * k)) = keyF true lam rho M k := by
    intro k hk
    simp only [keyF, ↓reduceIte, Prod.mk.injEq]
    refine ⟨?_, Wc_odd_start, ?_⟩
    · rw [c_even' hk, H.hl, inv_apply H.sl_inj]
    · rw [nxt k, H.hr, inv_apply H.sr_inj]
  apply Set.ncard_congr (fun y _ => (inv H.sl y.1, phiO M y.2.1, inv H.sr y.2.2))
  · intro x hx
    obtain ⟨k, k', hk, hk', h1, h2, h3⟩ := odd_start x hx
    exact ⟨k, k', fun _ => ⟨hk, hk'⟩, by rw [← kmap k hk, h1], by rw [← kmap k' hk', h2], h3⟩
  · intro x1 x2 hx1 hx2 he
    obtain ⟨k1, _, hk1, _, h1, _, _⟩ := odd_start x1 hx1
    obtain ⟨k2, _, hk2, _, h2, _, _⟩ := odd_start x2 hx2
    rw [← h1, ← h2] at he ⊢
    have e1 := kmap k1 hk1
    have e2 := kmap k2 hk2
    simp only at e1 e2 he
    rw [e1, e2] at he
    simp only [keyF, ↓reduceIte, Prod.mk.injEq] at he ⊢
    refine ⟨?_, Wc_odd_eq hk1 hk2 he.2.1, ?_⟩
    · rw [c_even' hk1, c_even' hk2, H.hl, H.hl, he.1]
    · rw [nxt k1, nxt k2, H.hr, H.hr, he.2.2]
  · rintro y ⟨i, i', hpos, h1, h2, h3⟩
    obtain ⟨hi, hi'⟩ := hpos rfl
    have hw : Wc M i' = Wc M i := (congrArg (fun y => y.2.1) h2).trans
      (congrArg (fun y => y.2.1) h1).symm
    have hb : rho (c (i' + 1 + M)) = rho (c (i + 1 + M)) := (congrArg (fun y => y.2.2) h2).trans
      (congrArg (fun y => y.2.2) h1).symm
    have ha : lam (c i') = lam (c i) := by
      have := (congrArg (fun y => y.1) h2).trans (congrArg (fun y => y.1) h1).symm
      simpa [keyF] using this
    refine ⟨keyF true lam rho (2 * M + 1) (2 * i), ⟨2 * i, 2 * i', fun _ => ⟨by omega, by omega⟩,
      rfl, ?_, ?_⟩, ?_⟩
    · simp only [keyF, ↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, Wc_odd_eq hi' hi hw, ?_⟩
      · rw [c_even' hi', c_even' hi, H.hl, H.hl, ha]
      · rw [nxt, nxt, H.hr, H.hr, hb]
    · rw [nxt, nxt, Ne, H.hn]; exact h3
    · exact (kmap i hi).trans h1

end halving

/-! The four families: t bit, P bit, and t xor P. -/

def Tb (x : ℕ) : Bool := decide (x % 2 = 1)
def Pb (x : ℕ) : Bool := decide (2 ≤ x)
def TPb (x : ℕ) : Bool := xor (Tb x) (Pb x)
def Kb (_ : ℕ) : Bool := false

lemma Tb_fl (x : ℕ) : Tb (fl x) = !(Tb x) := by
  unfold Tb fl
  by_cases h : x % 2 = 0
  · rw [if_pos h]
    have h1 : (x + 1) % 2 = 1 := by omega
    simp [h1, h]
  · rw [if_neg h]
    have h1 : (x - 1) % 2 = 0 := by omega
    have h2 : x % 2 = 1 := by omega
    simp [h1, h2]

lemma Pb_fl (x : ℕ) : Pb (fl x) = Pb x := by
  unfold Pb fl
  by_cases h : x % 2 = 0
  · rw [if_pos h]; exact decide_eq_decide.mpr (by omega)
  · rw [if_neg h]; exact decide_eq_decide.mpr (by omega)

lemma TPb_fl (x : ℕ) : TPb (fl x) = !(TPb x) := by
  simp only [TPb, Tb_fl, Pb_fl]; cases Tb x <;> cases Pb x <;> rfl

def cT : Compat Kb Kb Tb where
  sl := id
  sr := id
  sl_inj := Function.injective_id
  sr_inj := Function.injective_id
  hl := fun _ => rfl
  hr := fun _ => rfl
  hn := fun x y => by rw [Tb_fl, Tb_fl]; cases Tb x <;> cases Tb y <;> simp

def cP : Compat Kb Tb Pb where
  sl := id
  sr := not
  sl_inj := Function.injective_id
  sr_inj := fun a b h => by simpa using h
  hl := fun _ => rfl
  hr := Tb_fl
  hn := fun x y => by rw [Pb_fl, Pb_fl]

def cTL : Compat TPb Kb Tb where
  sl := not
  sr := id
  sl_inj := fun a b h => by simpa using h
  sr_inj := Function.injective_id
  hl := TPb_fl
  hr := fun _ => rfl
  hn := fun x y => by rw [Tb_fl, Tb_fl]; cases Tb x <;> cases Tb y <;> simp

def cPL : Compat TPb Tb Pb where
  sl := not
  sr := not
  sl_inj := fun a b h => by simpa using h
  sr_inj := fun a b h => by simpa using h
  hl := TPb_fl
  hr := Tb_fl
  hn := fun x y => by rw [Pb_fl, Pb_fl]

lemma RSF_false_lam (lam lam' rho nu : ℕ → Bool) (L : ℕ) :
    RSF false lam rho nu L = RSF false lam' rho nu L := by
  ext x; simp [RSF, keyF]

/-- F1: odd-start g windows of even length. F2: odd length. F3, F4: even starts. -/
noncomputable def F1 (L : ℕ) : ℕ := (RSF false Kb Kb Tb L).ncard
noncomputable def F2 (L : ℕ) : ℕ := (RSF false Kb Tb Pb L).ncard
noncomputable def F3 (L : ℕ) : ℕ := (RSF true TPb Kb Tb L).ncard
noncomputable def F4 (L : ℕ) : ℕ := (RSF true TPb Tb Pb L).ncard

lemma F1_even {M : ℕ} (hM : 2 ≤ M) : F1 (2 * M) = F1 M := RSF_even0 cT hM
lemma F1_odd {M : ℕ} (hM : 2 ≤ M) : F1 (2 * M + 1) = F1 M := RSF_odd0 cT hM
lemma F2_even {M : ℕ} (hM : 2 ≤ M) : F2 (2 * M) = F2 M := RSF_even0 cP hM
lemma F2_odd {M : ℕ} (hM : 2 ≤ M) : F2 (2 * M + 1) = F2 M := RSF_odd0 cP hM
lemma F3_even {M : ℕ} (hM : 2 ≤ M) : F3 (2 * M) = F1 M := by
  rw [F3, RSF_even1 cTL hM, F1, RSF_false_lam TPb Kb]
lemma F3_odd {M : ℕ} (hM : 2 ≤ M) : F3 (2 * M + 1) = F3 M := RSF_odd1 cTL hM
lemma F4_even {M : ℕ} (hM : 2 ≤ M) : F4 (2 * M) = F2 M := by
  rw [F4, RSF_even1 cPL hM, F2, RSF_false_lam TPb Kb]
lemma F4_odd {M : ℕ} (hM : 2 ≤ M) : F4 (2 * M + 1) = F4 M := RSF_odd1 cPL hM

/-! Base values by finite computation. -/

def keyFc (lft : Bool) (lam rho : ℕ → Bool) (L i : ℕ) : Bool × List ℕ × Bool :=
  (if lft then lam (cc i) else false, Wcc L i, rho (cc (i + 1 + L)))

lemma keyF_eq (lft : Bool) (lam rho : ℕ → Bool) (L i : ℕ) :
    keyF lft lam rho L i = keyFc lft lam rho L i := by
  simp only [keyF, keyFc, Wc_eq_Wcc, c_eq_cc]

def RSFN (lft : Bool) (lam rho nu : ℕ → Bool) (L N : ℕ) : Finset (Bool × List ℕ × Bool) :=
  ((Finset.range N).image (keyFc lft lam rho L)).filter (fun x =>
    ∃ i ∈ Finset.range N, ∃ i' ∈ Finset.range N, (lft = true → 1 ≤ i ∧ 1 ≤ i') ∧
      keyFc lft lam rho L i = x ∧ keyFc lft lam rho L i' = x ∧
      nu (cc (i + 1 + L)) ≠ nu (cc (i' + 1 + L)))

lemma keyF_congr {lft : Bool} {lam rho : ℕ → Bool} {L i i' : ℕ}
    (h : ∀ j < L + 2, c (i + j) = c (i' + j)) :
    keyF lft lam rho L i = keyF lft lam rho L i' := by
  simp only [keyF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by omega); simp only [Nat.add_zero] at this; rw [this]
  · apply Wc_eq_iff.mpr; intro k hk
    have := h (k + 1) (by omega)
    rw [show i + 1 + k = i + (k + 1) by ring, show i' + 1 + k = i' + (k + 1) by ring]; exact this
  · have := h (L + 1) (by omega)
    rw [show i + 1 + L = i + (L + 1) by ring, show i' + 1 + L = i' + (L + 1) by ring, this]

theorem RSF_eq_N {lft : Bool} {lam rho nu : ℕ → Bool} {L N : ℕ}
    (hrep : ∀ i, 1 ≤ i → ∃ i' < N, 1 ≤ i' ∧ ∀ j < L + 2, c (i + j) = c (i' + j))
    (hrep0 : lft = false → ∀ i, ∃ i' < N, ∀ j < L + 2, c (i + j) = c (i' + j) ∨ j = 0) :
    RSF lft lam rho nu L = ↑(RSFN lft lam rho nu L N) := by
  -- move any occurrence below N, keeping key and next letter
  have mv : ∀ i, (lft = true → 1 ≤ i) → ∃ i' < N, (lft = true → 1 ≤ i') ∧
      keyF lft lam rho L i = keyF lft lam rho L i' ∧ c (i + 1 + L) = c (i' + 1 + L) := by
    intro i hi
    cases hl : lft
    · obtain ⟨i', hi', hj⟩ := hrep0 hl i
      refine ⟨i', hi', by simp, ?_, ?_⟩
      · simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        refine ⟨Wc_eq_iff.mpr fun k hk => ?_, ?_⟩
        · rcases hj (k + 1) (by omega) with e | e
          · rw [show i + 1 + k = i + (k + 1) by ring, show i' + 1 + k = i' + (k + 1) by ring]
            exact e
          · omega
        · rcases hj (L + 1) (by omega) with e | e
          · rw [show i + 1 + L = i + (L + 1) by ring, show i' + 1 + L = i' + (L + 1) by ring, e]
          · omega
      · rcases hj (L + 1) (by omega) with e | e
        · rw [show i + 1 + L = i + (L + 1) by ring, show i' + 1 + L = i' + (L + 1) by ring, e]
        · omega
    · obtain ⟨i', hi', h1, hj⟩ := hrep i (hi hl)
      refine ⟨i', hi', fun _ => h1, keyF_congr hj, ?_⟩
      have := hj (L + 1) (by omega)
      rw [show i + 1 + L = i + (L + 1) by ring, show i' + 1 + L = i' + (L + 1) by ring, this]
  ext x
  simp only [RSF, RSFN, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, i', hpos, h1, h2, h3⟩
    obtain ⟨j, hj, hjp, ek, en⟩ := mv i (fun h => (hpos h).1)
    obtain ⟨j', hj', hjp', ek', en'⟩ := mv i' (fun h => (hpos h).2)
    simp only [keyF_eq] at ek ek' h1 h2
    refine ⟨⟨j, hj, by rw [← ek, h1]⟩, j, hj, j', hj', fun h => ⟨hjp h, hjp' h⟩,
      by rw [← ek, h1], by rw [← ek', h2], ?_⟩
    rw [← c_eq_cc, ← c_eq_cc, ← en, ← en']; exact h3
  · rintro ⟨_, i, _, i', _, hpos, h1, h2, h3⟩
    refine ⟨i, i', hpos, by rw [keyF_eq]; exact h1, by rw [keyF_eq]; exact h2, ?_⟩
    rw [c_eq_cc, c_eq_cc]; exact h3

lemma hrep1 (L K : ℕ) (hK : 1 ≤ K) (hL : L + 2 ≤ 2 ^ K) :
    ∀ i, 1 ≤ i → ∃ i' < 6 * 2 ^ K + 1, 1 ≤ i' ∧ ∀ j < L + 2, c (i + j) = c (i' + j) := by
  intro i hi
  obtain ⟨i'', hi'', h⟩ := c_rep (L + 1) K hK (by omega) (i - 1)
  refine ⟨i'' + 1, by omega, by omega, fun j hj => ?_⟩
  have := h j (by omega)
  rw [show i - 1 + 1 + j = i + j by omega] at this
  rw [this]

lemma hrep0' (L K : ℕ) (hK : 1 ≤ K) (hL : L + 2 ≤ 2 ^ K) (lft : Bool) :
    lft = false → ∀ i, ∃ i' < 6 * 2 ^ K + 1, ∀ j < L + 2, c (i + j) = c (i' + j) ∨ j = 0 := by
  intro _ i
  obtain ⟨i', hi', h⟩ := c_rep L K hK (by omega) i
  refine ⟨i', by omega, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · right; exact h0
  · left
    have := h (j - 1) (by omega)
    rw [show i + 1 + (j - 1) = i + j by omega, show i' + 1 + (j - 1) = i' + j by omega] at this
    exact this

theorem F1_two : F1 2 = 3 := by
  rw [F1, RSF_eq_N (hrep1 2 2 (by norm_num) (by norm_num)) (hrep0' 2 2 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide
theorem F1_three : F1 3 = 1 := by
  rw [F1, RSF_eq_N (hrep1 3 3 (by norm_num) (by norm_num)) (hrep0' 3 3 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide
theorem F2_two : F2 2 = 2 := by
  rw [F2, RSF_eq_N (hrep1 2 2 (by norm_num) (by norm_num)) (hrep0' 2 2 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide
theorem F2_three : F2 3 = 2 := by
  rw [F2, RSF_eq_N (hrep1 3 3 (by norm_num) (by norm_num)) (hrep0' 3 3 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide
theorem F3_two : F3 2 = 1 := by
  rw [F3, RSF_eq_N (hrep1 2 2 (by norm_num) (by norm_num)) (hrep0' 2 2 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide
theorem F3_three : F3 3 = 2 := by
  rw [F3, RSF_eq_N (hrep1 3 3 (by norm_num) (by norm_num)) (hrep0' 3 3 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide
theorem F4_two : F4 2 = 2 := by
  rw [F4, RSF_eq_N (hrep1 2 2 (by norm_num) (by norm_num)) (hrep0' 2 2 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide
theorem F4_three : F4 3 = 3 := by
  rw [F4, RSF_eq_N (hrep1 3 3 (by norm_num) (by norm_num)) (hrep0' 3 3 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide

theorem F4_one : F4 1 = 3 := by
  rw [F4, RSF_eq_N (hrep1 1 2 (by norm_num) (by norm_num)) (hrep0' 1 2 (by norm_num) (by norm_num) _),
    Set.ncard_coe_finset]; decide

/-! Closed forms, each by the BEP floor walk L ↦ ⌊L/2⌋. -/

lemma pow_half {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem F1_formula : ∀ m q : ℕ, 1 ≤ m → q < 2 ^ m →
    F1 (2 ^ m + q) = if q < 2 ^ (m - 1) then 3 else 1 := by
  intro m q hm hq
  induction m, hm using Nat.le_induction generalizing q with
  | base =>
    interval_cases q
    · simpa using F1_two
    · simpa using F1_three
  | succ m hm ih =>
    have hP : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hm1 := pow_half hm
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have hM : 2 ≤ 2 ^ m + q / 2 := by omega
    have := ih (q / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) by omega, F1_even hM, this,
        show m + 1 - 1 = m by omega]
      split_ifs <;> omega
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) + 1 by omega, F1_odd hM, this,
        show m + 1 - 1 = m by omega]
      split_ifs <;> omega

theorem F2_formula : ∀ L : ℕ, 2 ≤ L → F2 L = 2 := by
  intro L hL
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.lt_or_ge L 4 with h | h
    · interval_cases L
      · exact F2_two
      · exact F2_three
    · rcases Nat.mod_two_eq_zero_or_one L with hp | hp
      · rw [show L = 2 * (L / 2) by omega, F2_even (by omega)]; exact ih _ (by omega) (by omega)
      · rw [show L = 2 * (L / 2) + 1 by omega, F2_odd (by omega)]; exact ih _ (by omega) (by omega)

theorem F4_formula : ∀ m q : ℕ, 1 ≤ m → q < 2 ^ m →
    F4 (2 ^ m + q) = if q = 2 ^ m - 1 then 3 else 2 := by
  intro m q hm hq
  induction m, hm using Nat.le_induction generalizing q with
  | base =>
    interval_cases q
    · simpa using F4_two
    · simpa using F4_three
  | succ m hm ih =>
    have hP : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hM : 2 ≤ 2 ^ m + q / 2 := by have := pow_half hm; omega
    rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) by omega, F4_even hM,
        F2_formula _ hM]
      split_ifs <;> omega
    · rw [show 2 ^ (m + 1) + q = 2 * (2 ^ m + q / 2) + 1 by omega, F4_odd hM,
        ih (q / 2) (by omega)]
      split_ifs <;> omega

theorem F3_formula : ∀ m r : ℕ, 1 ≤ m → r < 2 ^ m →
    F3 (2 ^ m + r) = if r + 1 < 2 ^ (m - 1) then 3 else if r = 2 ^ m - 1 then 2 else 1 := by
  intro m r hm hr
  induction m, hm using Nat.le_induction generalizing r with
  | base =>
    interval_cases r
    · simpa using F3_two
    · simpa using F3_three
  | succ m hm ih =>
    have hP : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hm1 := pow_half hm
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have hM : 2 ≤ 2 ^ m + r / 2 := by omega
    rw [show m + 1 - 1 = m by omega]
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
    · rw [show 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) by omega, F3_even hM,
        F1_formula m (r / 2) hm (by omega)]
      split_ifs <;> omega
    · rw [show 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) + 1 by omega, F3_odd hM,
        ih (r / 2) (by omega)]
      split_ifs <;> omega

end A401524C

/-! Link: g windows are codings of c windows (block j of g is β(c j)). -/

namespace A401524Link

open A401524C

def b2n (b : Bool) : ℕ := if b then 1 else 0

lemma Tb_c (x : ℕ) : Tb (c x) = decide (padicValNat 2 x % 2 = 1) := by
  unfold Tb c t; exact decide_eq_decide.mpr (by omega)

lemma Pb_c (x : ℕ) : Pb (c x) = decide (x = 2 ^ padicValNat 2 x) := by
  unfold Pb c t P
  split_ifs with h
  · exact decide_eq_decide.mpr ⟨fun _ => h, fun _ => by omega⟩
  · exact decide_eq_decide.mpr ⟨fun hh => by omega, fun hh => absurd hh h⟩

lemma g_even_c {j : ℕ} (hj : 1 ≤ j) : A401524Scratch.g (2 * j) = b2n (TPb (c j)) := by
  rw [A401524Scratch.g_even_j hj, TPb, Tb_c, Pb_c]
  by_cases hp : j = 2 ^ padicValNat 2 j
  · rw [if_pos hp, decide_eq_true hp]
    rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 j) with h | h
    · rw [decide_eq_false (by omega), h]; rfl
    · rw [decide_eq_true h, h]; rfl
  · rw [if_neg hp, decide_eq_false hp]
    rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 j) with h | h
    · rw [decide_eq_false (by omega), h]; rfl
    · rw [decide_eq_true h, h]; rfl

lemma g_odd_c {j : ℕ} (hj : 1 ≤ j) : A401524Scratch.g (2 * j + 1) = 2 - b2n (Tb (c (j + 1))) := by
  rw [A401524Scratch.g_odd_j hj]
  simp only [Tb_c, b2n]
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (j + 1)) with h | h <;> simp [h]

/-- g at an even position 2J + k (J ≥ 1). -/
lemma g_even_start {J k : ℕ} (hJ : 1 ≤ J) :
    A401524Scratch.g (2 * J + k) = if k % 2 = 0 then b2n (TPb (c (J + k / 2)))
      else 2 - b2n (Tb (c (J + (k + 1) / 2))) := by
  split_ifs with h
  · rw [show 2 * J + k = 2 * (J + k / 2) by omega, g_even_c (by omega)]
  · rw [show 2 * J + k = 2 * (J + k / 2) + 1 by omega, g_odd_c (by omega),
      show J + k / 2 + 1 = J + (k + 1) / 2 by omega]

/-- g at an odd position 2J + 1 + k (J ≥ 1). -/
lemma g_odd_start {J k : ℕ} (hJ : 1 ≤ J) :
    A401524Scratch.g (2 * J + 1 + k) = if k % 2 = 0 then 2 - b2n (Tb (c (J + k / 2 + 1)))
      else b2n (TPb (c (J + (k + 1) / 2))) := by
  split_ifs with h
  · rw [show 2 * J + 1 + k = 2 * (J + k / 2) + 1 by omega, g_odd_c (by omega)]
  · rw [show 2 * J + 1 + k = 2 * (J + (k + 1) / 2) by omega, g_even_c (by omega)]

lemma c_decomp (x : ℕ) : c x = b2n (Tb (c x)) + 2 * b2n (Pb (c x)) := by
  have h := c_le x
  generalize c x = y at *
  interval_cases y <;> rfl

/-- Decoding one g block back into the c letter. -/
def dec (u v : ℕ) : ℕ :=
  b2n (decide (u = 1)) + 2 * b2n (xor (decide (u = 1)) (decide (v = 1)))

lemma dec_block (x : ℕ) : dec (2 - b2n (Tb (c x))) (b2n (TPb (c x))) = c x := by
  have h := c_le x
  generalize c x = y at *
  interval_cases y <;> rfl

lemma b2n_inj {a b : Bool} (h : b2n a = b2n b) : a = b := by
  cases a <;> cases b <;> simp_all [b2n]

lemma two_sub_b2n_inj {a b : Bool} (h : 2 - b2n a = 2 - b2n b) : a = b := by
  cases a <;> cases b <;> simp_all [b2n]

open A401524Scratch (W W_eq_iff)

lemma getD_W {n i k : ℕ} (hk : k < n) : (W n i).getD k 0 = A401524Scratch.g (i + 1 + k) := by
  simp [W, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk]

lemma Wodd_congr {n J J' : ℕ} (hJ : 1 ≤ J) (hJ' : 1 ≤ J')
    (hT : ∀ k < n, k % 2 = 0 → Tb (c (J + k / 2 + 1)) = Tb (c (J' + k / 2 + 1)))
    (hP : ∀ k < n, k % 2 = 1 → TPb (c (J + (k + 1) / 2)) = TPb (c (J' + (k + 1) / 2))) :
    W n (2 * J) = W n (2 * J') := by
  apply W_eq_iff.mpr
  intro k hk
  rw [g_odd_start hJ, g_odd_start hJ']
  split_ifs with h
  · rw [hT k hk h]
  · rw [hP k hk (by omega)]

lemma Weven_congr {n J J' : ℕ} (hJ : 1 ≤ J) (hJ' : 1 ≤ J')
    (hP : ∀ k < n, k % 2 = 0 → TPb (c (J + k / 2)) = TPb (c (J' + k / 2)))
    (hT : ∀ k < n, k % 2 = 1 → Tb (c (J + (k + 1) / 2)) = Tb (c (J' + (k + 1) / 2))) :
    W n (2 * J - 1) = W n (2 * J' - 1) := by
  apply W_eq_iff.mpr
  intro k hk
  rw [show 2 * J - 1 + 1 + k = 2 * J + k by omega, show 2 * J' - 1 + 1 + k = 2 * J' + k by omega,
    g_even_start hJ, g_even_start hJ']
  split_ifs with h
  · rw [hP k hk h]
  · rw [hT k hk (by omega)]

/-- Right-special g windows with occurrences of start parity p. -/
def RSgp (n p : ℕ) : Set (List ℕ) :=
  {w | ∃ i i', i % 2 = p ∧ i' % 2 = p ∧ W n i = w ∧ W n i' = w ∧
    A401524Scratch.g (i + 1 + n) ≠ A401524Scratch.g (i' + 1 + n)}

def decW (L : ℕ) (w : List ℕ) (off : ℕ) : List ℕ :=
  List.ofFn (fun a : Fin L => dec (w.getD (off + 2 * a.val) 0) (w.getD (off + 2 * a.val + 1) 0))

lemma decW_odd {n L J : ℕ} (hJ : 1 ≤ J) (hn : 2 * L ≤ n) : decW L (W n (2 * J)) 0 = Wc L J := by
  unfold decW; conv_rhs => unfold Wc
  rw [List.ofFn_inj]; funext a
  rw [getD_W (by omega), getD_W (by omega), show 2 * J + 1 + (0 + 2 * a.val) = 2 * J + 1 + 2 * a.val
    by ring, g_odd_start hJ, g_odd_start hJ, if_pos (by omega), if_neg (by omega),
    show J + 2 * a.val / 2 + 1 = J + 1 + a.val by omega,
    show J + (0 + 2 * a.val + 1 + 1) / 2 = J + 1 + a.val by omega, dec_block]

lemma decW_even {n L J : ℕ} (hJ : 1 ≤ J) (hn : 2 * L + 1 ≤ n) :
    decW L (W n (2 * J - 1)) 1 = Wc L J := by
  unfold decW; conv_rhs => unfold Wc
  rw [List.ofFn_inj]; funext a
  rw [getD_W (by omega), getD_W (by omega), show 2 * J - 1 + 1 + (1 + 2 * a.val) = 2 * J + (1 + 2 * a.val)
    by omega, show 2 * J - 1 + 1 + (1 + 2 * a.val + 1) = 2 * J + (1 + 2 * a.val + 1) by omega,
    g_even_start hJ, g_even_start hJ, if_neg (by omega), if_pos (by omega),
    show J + (1 + 2 * a.val + 1) / 2 = J + 1 + a.val by omega, dec_block]

/-- Odd-start right-special windows never start at position 1. -/
lemma odd_start_pos {n i i' : ℕ} (hn : 1 ≤ n) (hi : i % 2 = 0) (hi' : i' % 2 = 0)
    (hw : W n i = W n i') (hne : i ≠ i') : 1 ≤ i / 2 ∧ 1 ≤ i' / 2 := by
  have e := (W_eq_iff.mp hw) 0 hn
  simp only [Nat.add_zero] at e
  constructor
  · by_contra h0
    have : i = 0 := by omega
    subst this
    rw [A401524Scratch.g_one] at e
    exact A401524Scratch.g_odd_ne_zero (n := i' + 1) (by omega) (by omega) e.symm
  · by_contra h0
    have : i' = 0 := by omega
    subst this
    rw [A401524Scratch.g_one] at e
    exact A401524Scratch.g_odd_ne_zero (n := i + 1) (by omega) (by omega) e

theorem corr1 {L : ℕ} (hL : 2 ≤ L) : (RSgp (2 * L) 0).ncard = F1 L := by
  unfold F1
  have occ : ∀ w ∈ RSgp (2 * L) 0, ∃ J J', 1 ≤ J ∧ 1 ≤ J' ∧ W (2 * L) (2 * J) = w ∧
      W (2 * L) (2 * J') = w ∧ Tb (c (J + 1 + L)) ≠ Tb (c (J' + 1 + L)) := by
    rintro w ⟨i, i', hi, hi', h1, h2, h3⟩
    have hne : i ≠ i' := by rintro rfl; exact h3 rfl
    obtain ⟨hJ, hJ'⟩ := odd_start_pos (by omega) hi hi' (h1.trans h2.symm) hne
    refine ⟨i / 2, i' / 2, hJ, hJ', by rw [show 2 * (i / 2) = i by omega]; exact h1,
      by rw [show 2 * (i' / 2) = i' by omega]; exact h2, ?_⟩
    intro e; apply h3
    rw [show i + 1 + 2 * L = 2 * (i / 2) + 1 + 2 * L by omega,
      show i' + 1 + 2 * L = 2 * (i' / 2) + 1 + 2 * L by omega, g_odd_start hJ, g_odd_start hJ',
      if_pos (by omega), if_pos (by omega), show i / 2 + 2 * L / 2 + 1 = i / 2 + 1 + L by omega,
      show i' / 2 + 2 * L / 2 + 1 = i' / 2 + 1 + L by omega, e]
  apply Set.ncard_congr (fun w _ => ((false, decW L w 0, false) : Bool × List ℕ × Bool))
  · intro w hw
    obtain ⟨J, J', hJ, hJ', h1, h2, h3⟩ := occ w hw
    refine ⟨J, J', by simp, ?_, ?_, h3⟩
    · simp only [keyF, Bool.false_eq_true, ↓reduceIte, Kb, Prod.mk.injEq, true_and, and_true]
      rw [← h1, decW_odd hJ le_rfl]
    · simp only [keyF, Bool.false_eq_true, ↓reduceIte, Kb, Prod.mk.injEq, true_and, and_true]
      rw [← h2, decW_odd hJ' le_rfl]
  · intro w1 w2 hw1 hw2 he
    obtain ⟨J1, _, hJ1, _, h1, _, _⟩ := occ w1 hw1
    obtain ⟨J2, _, hJ2, _, h2, _, _⟩ := occ w2 hw2
    simp only [Prod.mk.injEq, true_and, and_true] at he
    rw [← h1, ← h2] at he ⊢
    rw [decW_odd hJ1 le_rfl, decW_odd hJ2 le_rfl] at he
    have hc := Wc_eq_iff.mp he
    apply Wodd_congr hJ1 hJ2
    · intro k hk _
      rw [show J1 + k / 2 + 1 = J1 + 1 + k / 2 by ring, show J2 + k / 2 + 1 = J2 + 1 + k / 2 by ring,
        hc (k / 2) (by omega)]
    · intro k hk _
      rw [show J1 + (k + 1) / 2 = J1 + 1 + (k - 1) / 2 by omega,
        show J2 + (k + 1) / 2 = J2 + 1 + (k - 1) / 2 by omega, hc ((k - 1) / 2) (by omega)]
  · rintro y ⟨i, i', -, h1, h2, h3⟩
    have hw : Wc L i' = Wc L i := (congrArg (fun y => y.2.1) h2).trans
      (congrArg (fun y => y.2.1) h1).symm
    have hi : 1 ≤ i := by
      by_contra h0
      have : i = 0 := by omega
      subst this
      have := start_one_unique hL hw
      subst this; exact h3 rfl
    have hi' : 1 ≤ i' := by
      by_contra h0
      have : i' = 0 := by omega
      subst this
      have := start_one_unique hL hw.symm
      subst this; exact h3 rfl
    refine ⟨W (2 * L) (2 * i), ⟨2 * i, 2 * i', by omega, by omega, rfl, ?_, ?_⟩, ?_⟩
    · have hc := Wc_eq_iff.mp hw
      apply Wodd_congr hi' hi
      · intro k hk _
        rw [show i' + k / 2 + 1 = i' + 1 + k / 2 by ring, show i + k / 2 + 1 = i + 1 + k / 2 by ring,
          hc (k / 2) (by omega)]
      · intro k hk _
        rw [show i' + (k + 1) / 2 = i' + 1 + (k - 1) / 2 by omega,
          show i + (k + 1) / 2 = i + 1 + (k - 1) / 2 by omega, hc ((k - 1) / 2) (by omega)]
    · rw [g_odd_start hi, g_odd_start hi', if_pos (by omega), if_pos (by omega),
        show i + 2 * L / 2 + 1 = i + 1 + L by omega, show i' + 2 * L / 2 + 1 = i' + 1 + L by omega]
      intro e; exact h3 (two_sub_b2n_inj e)
    · rw [← h1]
      simp only [keyF, Bool.false_eq_true, ↓reduceIte, Kb, decW_odd hi le_rfl]

lemma dec_two_sub (b : Bool) : decide (2 - b2n b = 1) = b := by cases b <;> rfl
lemma dec_b2n (b : Bool) : decide (b2n b = 1) = b := by cases b <;> rfl

lemma TPb_ne_iff {x y : ℕ} (h : Tb x = Tb y) : TPb x ≠ TPb y ↔ Pb x ≠ Pb y := by
  simp only [TPb, h]; cases Tb y <;> cases Pb x <;> cases Pb y <;> simp

theorem corr2 {L : ℕ} (hL : 2 ≤ L) : (RSgp (2 * L + 1) 0).ncard = F2 L := by
  unfold F2
  have last : ∀ J, 1 ≤ J → (W (2 * L + 1) (2 * J)).getD (2 * L) 0 = 2 - b2n (Tb (c (J + 1 + L))) := by
    intro J hJ
    rw [getD_W (by omega), g_odd_start hJ, if_pos (by omega),
      show J + 2 * L / 2 + 1 = J + 1 + L by omega]
  have nxt : ∀ J, 1 ≤ J → A401524Scratch.g (2 * J + 1 + (2 * L + 1)) = b2n (TPb (c (J + 1 + L))) := by
    intro J hJ
    rw [g_odd_start hJ, if_neg (by omega), show J + (2 * L + 1 + 1) / 2 = J + 1 + L by omega]
  have occ : ∀ w ∈ RSgp (2 * L + 1) 0, ∃ J J', 1 ≤ J ∧ 1 ≤ J' ∧ W (2 * L + 1) (2 * J) = w ∧
      W (2 * L + 1) (2 * J') = w ∧ Pb (c (J + 1 + L)) ≠ Pb (c (J' + 1 + L)) := by
    rintro w ⟨i, i', hi, hi', h1, h2, h3⟩
    have hne : i ≠ i' := by rintro rfl; exact h3 rfl
    obtain ⟨hJ, hJ'⟩ := odd_start_pos (by omega) hi hi' (h1.trans h2.symm) hne
    have e1 : W (2 * L + 1) (2 * (i / 2)) = w := by rw [show 2 * (i / 2) = i by omega]; exact h1
    have e2 : W (2 * L + 1) (2 * (i' / 2)) = w := by rw [show 2 * (i' / 2) = i' by omega]; exact h2
    have hT : Tb (c (i / 2 + 1 + L)) = Tb (c (i' / 2 + 1 + L)) := by
      have := last (i / 2) hJ; rw [e1, ← e2, last (i' / 2) hJ'] at this
      exact (two_sub_b2n_inj this).symm
    refine ⟨i / 2, i' / 2, hJ, hJ', e1, e2, ?_⟩
    rw [← TPb_ne_iff hT]
    intro e; apply h3
    rw [show i + 1 + (2 * L + 1) = 2 * (i / 2) + 1 + (2 * L + 1) by omega,
      show i' + 1 + (2 * L + 1) = 2 * (i' / 2) + 1 + (2 * L + 1) by omega, nxt _ hJ, nxt _ hJ', e]
  have keyeq : ∀ J, 1 ≤ J → keyF false Kb Tb L J =
      ((false, decW L (W (2 * L + 1) (2 * J)) 0, decide ((W (2 * L + 1) (2 * J)).getD (2 * L) 0 = 1)) :
        Bool × List ℕ × Bool) := by
    intro J hJ
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    exact ⟨(decW_odd hJ (by omega)).symm, by rw [last J hJ, dec_two_sub]⟩
  have congrW : ∀ J J', 1 ≤ J → 1 ≤ J' → Wc L J = Wc L J' →
      Tb (c (J + 1 + L)) = Tb (c (J' + 1 + L)) → W (2 * L + 1) (2 * J) = W (2 * L + 1) (2 * J') := by
    intro J J' hJ hJ' hw ht
    have hc := Wc_eq_iff.mp hw
    apply Wodd_congr hJ hJ'
    · intro k hk _
      rcases Nat.lt_or_ge k (2 * L) with hk2 | hk2
      · rw [show J + k / 2 + 1 = J + 1 + k / 2 by ring, show J' + k / 2 + 1 = J' + 1 + k / 2 by ring,
          hc (k / 2) (by omega)]
      · rw [show J + k / 2 + 1 = J + 1 + L by omega, show J' + k / 2 + 1 = J' + 1 + L by omega, ht]
    · intro k hk _
      rw [show J + (k + 1) / 2 = J + 1 + (k - 1) / 2 by omega,
        show J' + (k + 1) / 2 = J' + 1 + (k - 1) / 2 by omega, hc ((k - 1) / 2) (by omega)]
  apply Set.ncard_congr (fun w _ => ((false, decW L w 0, decide (w.getD (2 * L) 0 = 1)) :
    Bool × List ℕ × Bool))
  · intro w hw
    obtain ⟨J, J', hJ, hJ', h1, h2, h3⟩ := occ w hw
    exact ⟨J, J', by simp, by rw [keyeq J hJ, h1], by rw [keyeq J' hJ', h2], h3⟩
  · intro w1 w2 hw1 hw2 he
    obtain ⟨J1, _, hJ1, _, h1, _, _⟩ := occ w1 hw1
    obtain ⟨J2, _, hJ2, _, h2, _, _⟩ := occ w2 hw2
    rw [← h1, ← h2] at he ⊢
    rw [← keyeq J1 hJ1, ← keyeq J2 hJ2] at he
    simp only [keyF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at he
    exact congrW J1 J2 hJ1 hJ2 he.1 he.2
  · rintro y ⟨i, i', -, h1, h2, h3⟩
    have hw : Wc L i' = Wc L i := (congrArg (fun y => y.2.1) h2).trans
      (congrArg (fun y => y.2.1) h1).symm
    have hb : Tb (c (i' + 1 + L)) = Tb (c (i + 1 + L)) := by
      have := (congrArg (fun y => y.2.2) h2).trans (congrArg (fun y => y.2.2) h1).symm
      simpa [keyF] using this
    have hi : 1 ≤ i := by
      by_contra h0
      have : i = 0 := by omega
      subst this
      have := start_one_unique hL hw
      subst this; exact h3 rfl
    have hi' : 1 ≤ i' := by
      by_contra h0
      have : i' = 0 := by omega
      subst this
      have := start_one_unique hL hw.symm
      subst this; exact h3 rfl
    refine ⟨W (2 * L + 1) (2 * i), ⟨2 * i, 2 * i', by omega, by omega, rfl,
      congrW i' i hi' hi hw hb, ?_⟩, ?_⟩
    · rw [nxt i hi, nxt i' hi']
      intro e; exact ((TPb_ne_iff hb.symm).mpr h3) (b2n_inj e)
    · rw [← h1, keyeq i hi]

theorem corr3 {L : ℕ} (hL : 2 ≤ L) : (RSgp (2 * L + 1) 1).ncard = F3 L := by
  unfold F3
  have nxt : ∀ J, 1 ≤ J → A401524Scratch.g (2 * J - 1 + 1 + (2 * L + 1)) =
      2 - b2n (Tb (c (J + 1 + L))) := by
    intro J hJ
    rw [show 2 * J - 1 + 1 + (2 * L + 1) = 2 * J + (2 * L + 1) by omega, g_even_start hJ,
      if_neg (by omega), show J + (2 * L + 1 + 1) / 2 = J + 1 + L by omega]
  have first : ∀ J, 1 ≤ J → (W (2 * L + 1) (2 * J - 1)).getD 0 0 = b2n (TPb (c J)) := by
    intro J hJ
    rw [getD_W (by omega), show 2 * J - 1 + 1 + 0 = 2 * J + 0 by omega, g_even_start hJ,
      if_pos (by omega), Nat.zero_div, Nat.add_zero]
  have occ : ∀ w ∈ RSgp (2 * L + 1) 1, ∃ J J', 1 ≤ J ∧ 1 ≤ J' ∧ W (2 * L + 1) (2 * J - 1) = w ∧
      W (2 * L + 1) (2 * J' - 1) = w ∧ Tb (c (J + 1 + L)) ≠ Tb (c (J' + 1 + L)) := by
    rintro w ⟨i, i', hi, hi', h1, h2, h3⟩
    refine ⟨(i + 1) / 2, (i' + 1) / 2, by omega, by omega,
      by rw [show 2 * ((i + 1) / 2) - 1 = i by omega]; exact h1,
      by rw [show 2 * ((i' + 1) / 2) - 1 = i' by omega]; exact h2, ?_⟩
    intro e; apply h3
    rw [show i = 2 * ((i + 1) / 2) - 1 by omega, show i' = 2 * ((i' + 1) / 2) - 1 by omega,
      nxt _ (by omega), nxt _ (by omega), e]
  have keyeq : ∀ J, 1 ≤ J → keyF true TPb Kb L J =
      ((decide ((W (2 * L + 1) (2 * J - 1)).getD 0 0 = 1), decW L (W (2 * L + 1) (2 * J - 1)) 1, false) :
        Bool × List ℕ × Bool) := by
    intro J hJ
    simp only [keyF, ↓reduceIte, Kb, Prod.mk.injEq, and_true]
    exact ⟨by rw [first J hJ, dec_b2n], (decW_even hJ (by omega)).symm⟩
  have congrW : ∀ J J', 1 ≤ J → 1 ≤ J' → TPb (c J) = TPb (c J') → Wc L J = Wc L J' →
      W (2 * L + 1) (2 * J - 1) = W (2 * L + 1) (2 * J' - 1) := by
    intro J J' hJ hJ' hl hw
    have hc := Wc_eq_iff.mp hw
    apply Weven_congr hJ hJ'
    · intro k hk _
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simpa using hl
      · rw [show J + k / 2 = J + 1 + (k / 2 - 1) by omega,
          show J' + k / 2 = J' + 1 + (k / 2 - 1) by omega, hc (k / 2 - 1) (by omega)]
    · intro k hk _
      rw [show J + (k + 1) / 2 = J + 1 + (k - 1) / 2 by omega,
        show J' + (k + 1) / 2 = J' + 1 + (k - 1) / 2 by omega, hc ((k - 1) / 2) (by omega)]
  apply Set.ncard_congr (fun w _ => ((decide (w.getD 0 0 = 1), decW L w 1, false) :
    Bool × List ℕ × Bool))
  · intro w hw
    obtain ⟨J, J', hJ, hJ', h1, h2, h3⟩ := occ w hw
    exact ⟨J, J', fun _ => ⟨hJ, hJ'⟩, by rw [keyeq J hJ, h1], by rw [keyeq J' hJ', h2], h3⟩
  · intro w1 w2 hw1 hw2 he
    obtain ⟨J1, _, hJ1, _, h1, _, _⟩ := occ w1 hw1
    obtain ⟨J2, _, hJ2, _, h2, _, _⟩ := occ w2 hw2
    rw [← h1, ← h2] at he ⊢
    rw [← keyeq J1 hJ1, ← keyeq J2 hJ2] at he
    simp only [keyF, ↓reduceIte, Kb, Prod.mk.injEq, and_true] at he
    exact congrW J1 J2 hJ1 hJ2 he.1 he.2
  · rintro y ⟨i, i', hpos, h1, h2, h3⟩
    obtain ⟨hi, hi'⟩ := hpos rfl
    have hw : Wc L i' = Wc L i := (congrArg (fun y => y.2.1) h2).trans
      (congrArg (fun y => y.2.1) h1).symm
    have hl : TPb (c i') = TPb (c i) := by
      have := (congrArg (fun y => y.1) h2).trans (congrArg (fun y => y.1) h1).symm
      simpa [keyF] using this
    refine ⟨W (2 * L + 1) (2 * i - 1), ⟨2 * i - 1, 2 * i' - 1, by omega, by omega, rfl,
      congrW i' i hi' hi hl hw, ?_⟩, ?_⟩
    · rw [nxt i hi, nxt i' hi']
      intro e; exact h3 (two_sub_b2n_inj e)
    · rw [← h1, keyeq i hi]

theorem corr4 {L : ℕ} (hL : 2 ≤ L) : (RSgp (2 * L) 1).ncard = F4 (L - 1) := by
  unfold F4
  have nxt : ∀ J, 1 ≤ J → A401524Scratch.g (2 * J - 1 + 1 + 2 * L) = b2n (TPb (c (J + 1 + (L - 1)))) := by
    intro J hJ
    rw [show 2 * J - 1 + 1 + 2 * L = 2 * J + 2 * L by omega, g_even_start hJ, if_pos (by omega),
      show J + 2 * L / 2 = J + 1 + (L - 1) by omega]
  have first : ∀ J, 1 ≤ J → (W (2 * L) (2 * J - 1)).getD 0 0 = b2n (TPb (c J)) := by
    intro J hJ
    rw [getD_W (by omega), show 2 * J - 1 + 1 + 0 = 2 * J + 0 by omega, g_even_start hJ,
      if_pos (by omega), Nat.zero_div, Nat.add_zero]
  have last : ∀ J, 1 ≤ J → (W (2 * L) (2 * J - 1)).getD (2 * L - 1) 0 =
      2 - b2n (Tb (c (J + 1 + (L - 1)))) := by
    intro J hJ
    rw [getD_W (by omega), show 2 * J - 1 + 1 + (2 * L - 1) = 2 * J + (2 * L - 1) by omega,
      g_even_start hJ, if_neg (by omega), show J + (2 * L - 1 + 1) / 2 = J + 1 + (L - 1) by omega]
  have occ : ∀ w ∈ RSgp (2 * L) 1, ∃ J J', 1 ≤ J ∧ 1 ≤ J' ∧ W (2 * L) (2 * J - 1) = w ∧
      W (2 * L) (2 * J' - 1) = w ∧ Pb (c (J + 1 + (L - 1))) ≠ Pb (c (J' + 1 + (L - 1))) := by
    rintro w ⟨i, i', hi, hi', h1, h2, h3⟩
    have e1 : W (2 * L) (2 * ((i + 1) / 2) - 1) = w := by
      rw [show 2 * ((i + 1) / 2) - 1 = i by omega]; exact h1
    have e2 : W (2 * L) (2 * ((i' + 1) / 2) - 1) = w := by
      rw [show 2 * ((i' + 1) / 2) - 1 = i' by omega]; exact h2
    have hT : Tb (c ((i + 1) / 2 + 1 + (L - 1))) = Tb (c ((i' + 1) / 2 + 1 + (L - 1))) := by
      have := last ((i + 1) / 2) (by omega); rw [e1, ← e2, last _ (by omega)] at this
      exact (two_sub_b2n_inj this).symm
    refine ⟨(i + 1) / 2, (i' + 1) / 2, by omega, by omega, e1, e2, ?_⟩
    rw [← TPb_ne_iff hT]
    intro e; apply h3
    rw [show i = 2 * ((i + 1) / 2) - 1 by omega, show i' = 2 * ((i' + 1) / 2) - 1 by omega,
      nxt _ (by omega), nxt _ (by omega), e]
  have keyeq : ∀ J, 1 ≤ J → keyF true TPb Tb (L - 1) J =
      ((decide ((W (2 * L) (2 * J - 1)).getD 0 0 = 1), decW (L - 1) (W (2 * L) (2 * J - 1)) 1,
        decide ((W (2 * L) (2 * J - 1)).getD (2 * L - 1) 0 = 1)) : Bool × List ℕ × Bool) := by
    intro J hJ
    simp only [keyF, ↓reduceIte, Prod.mk.injEq]
    exact ⟨by rw [first J hJ, dec_b2n], (decW_even hJ (by omega)).symm,
      by rw [last J hJ, dec_two_sub]⟩
  have congrW : ∀ J J', 1 ≤ J → 1 ≤ J' → TPb (c J) = TPb (c J') → Wc (L - 1) J = Wc (L - 1) J' →
      Tb (c (J + 1 + (L - 1))) = Tb (c (J' + 1 + (L - 1))) →
      W (2 * L) (2 * J - 1) = W (2 * L) (2 * J' - 1) := by
    intro J J' hJ hJ' hl hw ht
    have hc := Wc_eq_iff.mp hw
    apply Weven_congr hJ hJ'
    · intro k hk _
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simpa using hl
      · rw [show J + k / 2 = J + 1 + (k / 2 - 1) by omega,
          show J' + k / 2 = J' + 1 + (k / 2 - 1) by omega, hc (k / 2 - 1) (by omega)]
    · intro k hk _
      rcases Nat.lt_or_ge k (2 * L - 1) with hk2 | hk2
      · rw [show J + (k + 1) / 2 = J + 1 + (k - 1) / 2 by omega,
          show J' + (k + 1) / 2 = J' + 1 + (k - 1) / 2 by omega, hc ((k - 1) / 2) (by omega)]
      · rw [show J + (k + 1) / 2 = J + 1 + (L - 1) by omega,
          show J' + (k + 1) / 2 = J' + 1 + (L - 1) by omega, ht]
  apply Set.ncard_congr (fun w _ => ((decide (w.getD 0 0 = 1), decW (L - 1) w 1,
    decide (w.getD (2 * L - 1) 0 = 1)) : Bool × List ℕ × Bool))
  · intro w hw
    obtain ⟨J, J', hJ, hJ', h1, h2, h3⟩ := occ w hw
    exact ⟨J, J', fun _ => ⟨hJ, hJ'⟩, by rw [keyeq J hJ, h1], by rw [keyeq J' hJ', h2], h3⟩
  · intro w1 w2 hw1 hw2 he
    obtain ⟨J1, _, hJ1, _, h1, _, _⟩ := occ w1 hw1
    obtain ⟨J2, _, hJ2, _, h2, _, _⟩ := occ w2 hw2
    rw [← h1, ← h2] at he ⊢
    rw [← keyeq J1 hJ1, ← keyeq J2 hJ2] at he
    simp only [keyF, ↓reduceIte, Prod.mk.injEq] at he
    exact congrW J1 J2 hJ1 hJ2 he.1 he.2.1 he.2.2
  · rintro y ⟨i, i', hpos, h1, h2, h3⟩
    obtain ⟨hi, hi'⟩ := hpos rfl
    have hw : Wc (L - 1) i' = Wc (L - 1) i := (congrArg (fun y => y.2.1) h2).trans
      (congrArg (fun y => y.2.1) h1).symm
    have hl : TPb (c i') = TPb (c i) := by
      have := (congrArg (fun y => y.1) h2).trans (congrArg (fun y => y.1) h1).symm
      simpa [keyF] using this
    have hb : Tb (c (i' + 1 + (L - 1))) = Tb (c (i + 1 + (L - 1))) := by
      have := (congrArg (fun y => y.2.2) h2).trans (congrArg (fun y => y.2.2) h1).symm
      simpa [keyF] using this
    refine ⟨W (2 * L) (2 * i - 1), ⟨2 * i - 1, 2 * i' - 1, by omega, by omega, rfl,
      congrW i' i hi' hi hl hw hb, ?_⟩, ?_⟩
    · rw [nxt i hi, nxt i' hi']
      intro e; exact ((TPb_ne_iff hb.symm).mpr h3) (b2n_inj e)
    · rw [← h1, keyeq i hi]

/-! Assembly: the difference law. -/

def RSg (n : ℕ) : Set (List ℕ) :=
  {w | ∃ i i', W n i = w ∧ W n i' = w ∧
    A401524Scratch.g (i + 1 + n) ≠ A401524Scratch.g (i' + 1 + n)}

lemma pow_ge (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma RSgp_finite (n p : ℕ) : (RSgp n p).Finite := by
  have hrep := A401524Scratch.window_rep n (n + 2) (by omega) (pow_ge (n + 2) |>.trans' (by omega))
  apply Set.Finite.subset (Finset.finite_toSet ((Finset.range (6 * 2 ^ (n + 2))).image (W n)))
  rintro w ⟨i, i', -, -, h1, -, -⟩
  obtain ⟨j, hj, ej⟩ := hrep i
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨j, hj, by rw [← h1]; exact (W_eq_iff.mpr ej).symm⟩

lemma RSg_split {n : ℕ} (hn : 4 ≤ n) : (RSg n).ncard = (RSgp n 0).ncard + (RSgp n 1).ncard := by
  have hU : RSg n = RSgp n 0 ∪ RSgp n 1 := by
    ext w
    simp only [RSg, RSgp, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, i', h1, h2, h3⟩
      have hp := A401524Scratch.window_parity hn (W_eq_iff.mp (h1.trans h2.symm))
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · left; exact ⟨i, i', h, by omega, h1, h2, h3⟩
      · right; exact ⟨i, i', h, by omega, h1, h2, h3⟩
    · rintro (⟨i, i', -, -, h1, h2, h3⟩ | ⟨i, i', -, -, h1, h2, h3⟩)
      · exact ⟨i, i', h1, h2, h3⟩
      · exact ⟨i, i', h1, h2, h3⟩
  have hD : Disjoint (RSgp n 0) (RSgp n 1) := by
    rw [Set.disjoint_left]
    rintro w ⟨i, _, hi, _, h1, _, _⟩ ⟨j, _, hj, _, h2, _, _⟩
    have := A401524Scratch.window_parity hn (W_eq_iff.mp (h1.trans h2.symm))
    omega
  rw [hU, Set.ncard_union_eq hD (RSgp_finite n 0) (RSgp_finite n 1)]

lemma RS_eq_RSg {n N : ℕ}
    (hrep : ∀ i, ∃ i' < N, ∀ j < n + 1, A401524Scratch.g (i + 1 + j) = A401524Scratch.g (i' + 1 + j)) :
    (A401524Scratch.RS n N).card = (RSg n).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [A401524Scratch.RS, Finset.coe_filter, Finset.mem_image, Finset.mem_range,
    Set.mem_setOf_eq, RSg]
  constructor
  · rintro ⟨-, i, -, i', -, h1, h2, h3⟩
    exact ⟨i, i', h1, h2, h3⟩
  · rintro ⟨i, i', h1, h2, h3⟩
    obtain ⟨j, hj, ej⟩ := hrep i
    obtain ⟨j', hj', ej'⟩ := hrep i'
    have w1 : W n j = w := by
      rw [← h1]; exact W_eq_iff.mpr (fun k hk => (ej k (by omega)).symm)
    have w2 : W n j' = w := by
      rw [← h2]; exact W_eq_iff.mpr (fun k hk => (ej' k (by omega)).symm)
    refine ⟨⟨j, hj, w1⟩, j, hj, j', hj', w1, w2, ?_⟩
    rw [← ej n (by omega), ← ej' n (by omega)]; exact h3

theorem diff_law {n : ℕ} (hn : 4 ≤ n) :
    A401524Scratch.a (n + 1) = A401524Scratch.a n + (RSgp n 0).ncard + (RSgp n 1).ncard := by
  have hrep := A401524Scratch.window_rep (n + 1) (n + 3) (by omega)
    ((pow_ge (n + 3)).trans' (by omega))
  rw [A401524Scratch.diff_eq_RS hn hrep, RS_eq_RSg hrep, RSg_split hn, add_assoc]

theorem diff_D (m q : ℕ) (hm : 2 ≤ m) (hq : q < 2 ^ m) :
    A401524Scratch.a (2 ^ m + q + 1) = A401524Scratch.a (2 ^ m + q) + A401524Scratch.D m q := by
  have hm1 := pow_half (by omega : 1 ≤ m)
  have hm2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  rw [diff_law (by omega)]
  rw [add_assoc]
  congr 1
  unfold A401524Scratch.D
  rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
  · -- n = 2 L, L = 2^(m-1) + q/2
    rw [show 2 ^ m + q = 2 * (2 ^ (m - 1) + q / 2) by omega, corr1 (by omega), corr4 (by omega),
      F1_formula (m - 1) (q / 2) (by omega) (by omega), show m - 1 - 1 = m - 2 by omega]
    by_cases h0 : q = 0
    · subst h0
      rcases Nat.eq_or_lt_of_le hm with h2 | h2
      · subst h2; simp [F4_one]
      · rw [show 2 ^ (m - 1) + 0 / 2 - 1 = 2 ^ (m - 2) + (2 ^ (m - 2) - 1) by omega,
          F4_formula (m - 2) (2 ^ (m - 2) - 1) (by omega) (by omega)]
        split_ifs <;> omega
    · rw [show 2 ^ (m - 1) + q / 2 - 1 = 2 ^ (m - 1) + (q / 2 - 1) by omega,
        F4_formula (m - 1) (q / 2 - 1) (by omega) (by omega)]
      split_ifs <;> omega
  · -- n = 2 L + 1, L = 2^(m-1) + (q-1)/2
    rw [show 2 ^ m + q = 2 * (2 ^ (m - 1) + q / 2) + 1 by omega, corr2 (by omega), corr3 (by omega),
      F2_formula _ (by omega), F3_formula (m - 1) (q / 2) (by omega) (by omega),
      show m - 1 - 1 = m - 2 by omega]
    split_ifs <;> omega

/-- The full A401524 statement. -/
theorem main_full :
    A401524Scratch.a 1 = 3 ∧ A401524Scratch.a 2 = 7 ∧ A401524Scratch.a 3 = 11 ∧
      ∀ m q : ℕ, 2 ≤ m → q < 2 ^ m →
        A401524Scratch.a (2 ^ m + q) =
          if q = 0 then 2 ^ (m + 2)
          else if q < 2 ^ (m - 1) then 2 ^ (m + 2) + 5 * q + 1
          else 5 * 2 ^ m + 3 * q - 1 :=
  ⟨A401524Scratch.a_one, A401524Scratch.a_two, A401524Scratch.a_three,
    A401524Scratch.formula_of_diff A401524Scratch.a A401524Scratch.a_four diff_D⟩

end A401524Link
