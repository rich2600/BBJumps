import Mathlib

/-!
# OEIS A306517: binary Reverse-and-Add 4-cycle seeds

Part of BBJumps (Binary Equation Paths + baseNJumper). The proofs are a carry-free block calculus:
every string in a trajectory is a concatenation of fixed blocks, runs `1^j` / `0^j` and `k`-fold repeats
of a 7-bit block, so each Reverse-and-Add step `x ↦ x + reverse₂(x)` is a polynomial identity in
`A = 2^j - 1` and `G = (2^(7k) - 1)/127`, closed by `ring`.

OEIS A306517 observes that every string `x_k = 10 (1010010)^k 101 00` is a term: a seed of a
non-palindromic cycle of length 4 in base 2 that lies in the trajectory of no smaller seed.

Proved here (no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`):
* `cycle`, `cycle_iter`: four steps take `10 1^j T 0^j 00` to `10 1^(j+1) T 0^(j+1) 00`, so every
  `x_k` has an infinite non-palindromic 4-cycle (`not_palindrome`).
* `observation`: every `x_k` is a cycle seed (pattern repeats for all `j`) and is in the trajectory of
  no smaller cycle seed.
* `minimality_one_step_all`: the same minimality under the weaker reading of a seed
  (`ra^[4] m = 101 s 000` only), via the window lemma `window` and kernel-checked finite propagations
  (`levels_empty`, `tree0_dies`, `tree1_dies`, by `decide +kernel`).
* `literal_minimality_fails`: read literally ("not in the trajectory of any m < a(n)"), the OEIS clause
  excludes every seed (e.g. `84 = 35 + 49`), so the clause must mean smaller seeds.
* `grammar_counterexample`: the grammar conjecture of A306517, read substantively (minimality fails
  only through `T_a → 1 T_a 0`), is false: `180 = ra²(84)` is an excluded seed that is no 4-step image.
  Read literally (with its unspecified terminating strings) the conjecture is vacuous.
* `S2_not_minimal`, `S2_not_minimal_one_step`: the 2-step iterates `S2 0 k` are cycle seeds but never
  terms: each is reached in two steps from the smaller seed `x_k`, under either reading.
* `iterate_not_minimal`: no iterate `ra^[t] x_k` with `t ≥ 1` is a term (both readings), although the
  iterates at steps `4j` and `4j + 2` are cycle seeds (`S0_seed`, `S2_seed`; e.g. `four_step`, `six_step`).
  So `x_k` is the only term in its own trajectory.
-/

namespace BBJumps.A306517

open Nat

/-- Binary Reverse-and-Add: `x ↦ x + reverse₂(x)`. -/
def ra (x : ℕ) : ℕ := x + Nat.ofDigits 2 (Nat.digits 2 x).reverse

/-- Value of a big-endian bit string. -/
def val (S : List ℕ) : ℕ := Nat.ofDigits 2 S.reverse

/-- `k` copies of the block `w`. -/
def rep (k : ℕ) (w : List ℕ) : List ℕ := (List.replicate k w).flatten

/-- `G k = 1 + 128 + ⋯ + 128^(k-1)`. -/
def G : ℕ → ℕ
  | 0 => 0
  | k + 1 => 128 * G k + 1

lemma rep_succ (k : ℕ) (w : List ℕ) : rep (k + 1) w = w ++ rep k w := by
  simp [rep, List.replicate_succ]

lemma rep_comm (k : ℕ) (w : List ℕ) : rep k w ++ w = w ++ rep k w := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, List.append_assoc, ih]

lemma rep_reverse (k : ℕ) (w : List ℕ) : (rep k w).reverse = rep k w.reverse := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, List.reverse_append, ih, rep_succ, rep_comm]

lemma rep_length (k : ℕ) {w : List ℕ} (hw : w.length = 7) : (rep k w).length = 7 * k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, List.length_append, ih, hw]; ring

lemma ofDigits_rep (k : ℕ) {w : List ℕ} (hw : w.length = 7) :
    Nat.ofDigits 2 (rep k w) = Nat.ofDigits 2 w * G k := by
  induction k with
  | zero => simp [rep, G]
  | succ k ih => rw [rep_succ, Nat.ofDigits_append, ih, hw, G]; ring

lemma pow_seven (k : ℕ) : 2 ^ (7 * k) = 127 * G k + 1 := by
  induction k with
  | zero => simp [G]
  | succ k ih => rw [G, show 7 * (k + 1) = 7 * k + 7 by ring, pow_add, ih]; ring

lemma ofDigits_ones (j : ℕ) : Nat.ofDigits 2 (List.replicate j 1) + 1 = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]; push_cast; ring

lemma ofDigits_zeros (j : ℕ) : Nat.ofDigits 2 (List.replicate j 0) = 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

lemma ra_val {S : List ℕ} (hS : ∀ x ∈ S, x < 2) (h1 : S.head? = some 1) :
    ra (val S) = val S + Nat.ofDigits 2 S := by
  have hne : S ≠ [] := by rintro rfl; simp at h1
  have hd : Nat.digits 2 (val S) = S.reverse := by
    apply Nat.digits_ofDigits 2 (by norm_num)
    · intro x hx; exact hS x (List.mem_reverse.mp hx)
    · intro h
      rw [List.getLast_reverse]
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp at h1 ⊢; omega
  rw [ra, hd, List.reverse_reverse]

/-! ## The four strings of the cycle -/

def B0 : List ℕ := [1, 0, 1, 0, 0, 1, 0]
def B1 : List ℕ := [1, 0, 0, 1, 1, 1, 0]
def B2 : List ℕ := [0, 1, 0, 1, 0, 1, 1]
def B3 : List ℕ := [1, 0, 0, 0, 1, 0, 1]

/-- `10 1^j (1010010)^k 101 0^j 00`, the seeds (`j = 0`) and their cycle. -/
def S0 (j k : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate j 1 ++ rep k B0 ++ [1, 0, 1] ++ List.replicate j 0 ++ [0, 0]
/-- `11 0^(j+1) (1001110)^k 10 1^j 01`. -/
def S1 (j k : ℕ) : List ℕ :=
  [1, 1] ++ List.replicate (j + 1) 0 ++ rep k B1 ++ [1, 0] ++ List.replicate j 1 ++ [0, 1]
/-- `10 1^j 11 (0101011)^k 0100 0^j`. -/
def S2 (j k : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate j 1 ++ [1, 1] ++ rep k B2 ++ [0, 1, 0, 0] ++ List.replicate j 0
/-- `11 0^j (1000101)^k 1000 1^j 01`. -/
def S3 (j k : ℕ) : List ℕ :=
  [1, 1] ++ List.replicate j 0 ++ rep k B3 ++ [1, 0, 0, 0] ++ List.replicate j 1 ++ [0, 1]

lemma bits_rep {k : ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x < 2) : ∀ x ∈ rep k w, x < 2 := by
  intro x hx
  simp only [rep, List.mem_flatten, List.mem_replicate] at hx
  obtain ⟨l, ⟨-, rfl⟩, hx⟩ := hx
  exact hw x hx

lemma bits_repl {j c : ℕ} (hc : c < 2) : ∀ x ∈ List.replicate j c, x < 2 := by
  intro x hx; rw [(List.mem_replicate.mp hx).2]; exact hc

lemma B_bits : (∀ x ∈ B0, x < 2) ∧ (∀ x ∈ B1, x < 2) ∧ (∀ x ∈ B2, x < 2) ∧ (∀ x ∈ B3, x < 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

lemma S0_bits (j k : ℕ) : ∀ x ∈ S0 j k, x < 2 := by
  simp only [S0, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨by decide, bits_repl (by norm_num)⟩, bits_rep B_bits.1⟩, by decide⟩,
    bits_repl (by norm_num)⟩, by decide⟩
lemma S1_bits (j k : ℕ) : ∀ x ∈ S1 j k, x < 2 := by
  simp only [S1, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨by decide, bits_repl (by norm_num)⟩, bits_rep B_bits.2.1⟩, by decide⟩,
    bits_repl (by norm_num)⟩, by decide⟩
lemma S2_bits (j k : ℕ) : ∀ x ∈ S2 j k, x < 2 := by
  simp only [S2, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨by decide, bits_repl (by norm_num)⟩, by decide⟩, bits_rep B_bits.2.2.1⟩,
    by decide⟩, bits_repl (by norm_num)⟩
lemma S3_bits (j k : ℕ) : ∀ x ∈ S3 j k, x < 2 := by
  simp only [S3, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨by decide, bits_repl (by norm_num)⟩, bits_rep B_bits.2.2.2⟩, by decide⟩,
    bits_repl (by norm_num)⟩, by decide⟩

/-! ## Values as polynomials in `A = 2^j - 1` and `G` -/

lemma lenB0 : B0.length = 7 := rfl
lemma lenB1 : B1.length = 7 := rfl
lemma lenB2 : B2.length = 7 := rfl
lemma lenB3 : B3.length = 7 := rfl

lemma lenB0r : B0.reverse.length = 7 := rfl
lemma lenB1r : B1.reverse.length = 7 := rfl
lemma lenB2r : B2.reverse.length = 7 := rfl
lemma lenB3r : B3.reverse.length = 7 := rfl

lemma step0 (j k : ℕ) : val (S0 j k) + Nat.ofDigits 2 (S0 j k) = val (S1 j k) := by
  obtain ⟨A, hA⟩ : ∃ A, Nat.ofDigits 2 (List.replicate j 1) = A := ⟨_, rfl⟩
  have hX : 2 ^ j = A + 1 := by rw [← hA, ofDigits_ones]
  have hA1 : Nat.ofDigits 2 (List.replicate (1 + j) 1) = 2 * A + 1 := by
    have := ofDigits_ones (1 + j); rw [pow_add, hX] at this; omega
  have hA1' : Nat.ofDigits 2 (List.replicate (j + 1) 1) = 2 * A + 1 := by
    rw [add_comm]; exact hA1
  simp only [val, S0, S1, S2, S3, List.reverse_append, List.reverse_replicate, rep_reverse,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_reverse,
    rep_length _ lenB0, rep_length _ lenB1, rep_length _ lenB2, rep_length _ lenB3,
    rep_length _ lenB0r, rep_length _ lenB1r, rep_length _ lenB2r, rep_length _ lenB3r,
    ofDigits_rep _ lenB0, ofDigits_rep _ lenB1, ofDigits_rep _ lenB2, ofDigits_rep _ lenB3,
    ofDigits_rep _ lenB0r, ofDigits_rep _ lenB1r, ofDigits_rep _ lenB2r, ofDigits_rep _ lenB3r,
    ofDigits_zeros, hA, hA1, hA1', pow_add, pow_seven, hX, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil]
  simp only [B0, B1, B2, B3, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.cast_id, pow_succ, pow_zero]
  ring

lemma step1 (j k : ℕ) : val (S1 j k) + Nat.ofDigits 2 (S1 j k) = val (S2 j k) := by
  obtain ⟨A, hA⟩ : ∃ A, Nat.ofDigits 2 (List.replicate j 1) = A := ⟨_, rfl⟩
  have hX : 2 ^ j = A + 1 := by rw [← hA, ofDigits_ones]
  have hA1 : Nat.ofDigits 2 (List.replicate (1 + j) 1) = 2 * A + 1 := by
    have := ofDigits_ones (1 + j); rw [pow_add, hX] at this; omega
  have hA1' : Nat.ofDigits 2 (List.replicate (j + 1) 1) = 2 * A + 1 := by
    rw [add_comm]; exact hA1
  simp only [val, S0, S1, S2, S3, List.reverse_append, List.reverse_replicate, rep_reverse,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_reverse,
    rep_length _ lenB0, rep_length _ lenB1, rep_length _ lenB2, rep_length _ lenB3,
    rep_length _ lenB0r, rep_length _ lenB1r, rep_length _ lenB2r, rep_length _ lenB3r,
    ofDigits_rep _ lenB0, ofDigits_rep _ lenB1, ofDigits_rep _ lenB2, ofDigits_rep _ lenB3,
    ofDigits_rep _ lenB0r, ofDigits_rep _ lenB1r, ofDigits_rep _ lenB2r, ofDigits_rep _ lenB3r,
    ofDigits_zeros, hA, hA1, hA1', pow_add, pow_seven, hX, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil]
  simp only [B0, B1, B2, B3, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.cast_id, pow_succ, pow_zero]
  ring

lemma step2 (j k : ℕ) : val (S2 j k) + Nat.ofDigits 2 (S2 j k) = val (S3 j k) := by
  obtain ⟨A, hA⟩ : ∃ A, Nat.ofDigits 2 (List.replicate j 1) = A := ⟨_, rfl⟩
  have hX : 2 ^ j = A + 1 := by rw [← hA, ofDigits_ones]
  have hA1 : Nat.ofDigits 2 (List.replicate (1 + j) 1) = 2 * A + 1 := by
    have := ofDigits_ones (1 + j); rw [pow_add, hX] at this; omega
  have hA1' : Nat.ofDigits 2 (List.replicate (j + 1) 1) = 2 * A + 1 := by
    rw [add_comm]; exact hA1
  simp only [val, S0, S1, S2, S3, List.reverse_append, List.reverse_replicate, rep_reverse,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_reverse,
    rep_length _ lenB0, rep_length _ lenB1, rep_length _ lenB2, rep_length _ lenB3,
    rep_length _ lenB0r, rep_length _ lenB1r, rep_length _ lenB2r, rep_length _ lenB3r,
    ofDigits_rep _ lenB0, ofDigits_rep _ lenB1, ofDigits_rep _ lenB2, ofDigits_rep _ lenB3,
    ofDigits_rep _ lenB0r, ofDigits_rep _ lenB1r, ofDigits_rep _ lenB2r, ofDigits_rep _ lenB3r,
    ofDigits_zeros, hA, hA1, hA1', pow_add, pow_seven, hX, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil]
  simp only [B0, B1, B2, B3, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.cast_id, pow_succ, pow_zero]
  ring

lemma step3 (j k : ℕ) : val (S3 j k) + Nat.ofDigits 2 (S3 j k) = val (S0 (j + 1) k) := by
  obtain ⟨A, hA⟩ : ∃ A, Nat.ofDigits 2 (List.replicate j 1) = A := ⟨_, rfl⟩
  have hX : 2 ^ j = A + 1 := by rw [← hA, ofDigits_ones]
  have hA1 : Nat.ofDigits 2 (List.replicate (1 + j) 1) = 2 * A + 1 := by
    have := ofDigits_ones (1 + j); rw [pow_add, hX] at this; omega
  have hA1' : Nat.ofDigits 2 (List.replicate (j + 1) 1) = 2 * A + 1 := by
    rw [add_comm]; exact hA1
  simp only [val, S0, S1, S2, S3, List.reverse_append, List.reverse_replicate, rep_reverse,
    Nat.ofDigits_append, List.length_append, List.length_replicate, List.length_reverse,
    rep_length _ lenB0, rep_length _ lenB1, rep_length _ lenB2, rep_length _ lenB3,
    rep_length _ lenB0r, rep_length _ lenB1r, rep_length _ lenB2r, rep_length _ lenB3r,
    ofDigits_rep _ lenB0, ofDigits_rep _ lenB1, ofDigits_rep _ lenB2, ofDigits_rep _ lenB3,
    ofDigits_rep _ lenB0r, ofDigits_rep _ lenB1r, ofDigits_rep _ lenB2r, ofDigits_rep _ lenB3r,
    ofDigits_zeros, hA, hA1, hA1', pow_add, pow_seven, hX, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil]
  simp only [B0, B1, B2, B3, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.cast_id, pow_succ, pow_zero]
  ring

/-- **The 4-cycle law**: four binary Reverse-and-Add steps take `10 1^j (1010010)^k 101 0^j 00`
to `10 1^(j+1) (1010010)^k 101 0^(j+1) 00`. -/
theorem cycle (j k : ℕ) : ra^[4] (val (S0 j k)) = val (S0 (j + 1) k) := by
  simp only [Function.iterate_succ, Function.comp]
  rw [ra_val (S0_bits j k) (by simp [S0]), step0,
    ra_val (S1_bits j k) (by simp [S1]), step1,
    ra_val (S2_bits j k) (by simp [S2]), step2,
    ra_val (S3_bits j k) (by simp [S3]), step3]
  rfl

/-- Iterating: the trajectory of the seed `10 (1010010)^k 101 00` passes through
`10 1^n (1010010)^k 101 0^n 00` at step `4n`, for every `n`. -/
theorem cycle_iter (k n : ℕ) : ra^[4 * n] (val (S0 0 k)) = val (S0 n k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by ring, Function.iterate_add_apply, ih, cycle]

/-- The cycle strings are not palindromes (they start with `1` and end with `0`). -/
theorem not_palindrome (j k : ℕ) : (S0 j k).reverse ≠ S0 j k := by
  intro h
  have := congrArg List.head? h
  simp [S0, List.reverse_append] at this

/-! ## Minimality: the literal clause fails; parity of ancestors

OEIS A306517 adds "and is not in the trajectory of any `m < a(n)`". Read literally (any `m`), this
fails for every grammar seed: each `x_k = 10 (1010010)^k 101 00` has a Reverse-and-Add predecessor
`y < x_k` (`literal_minimality_fails`). The reading "no smaller A306514 term (cycle seed) has `a(n)`
in its trajectory" reproduces all 1701 b-file terms (checked numerically, `minimality.py`). -/

lemma rep_add (a b : ℕ) (w : List ℕ) : rep (a + b) w = rep a w ++ rep b w := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add, rep_succ, rep_succ, ih, List.append_assoc]

lemma G_succ (r : ℕ) : G (r + 1) = 128 * G r + 1 := rfl

def C1 : List ℕ := [0, 0, 0, 0, 1, 0, 1]
def C2 : List ℕ := [1, 0, 0, 1, 1, 0, 1]
def C3 : List ℕ := [0, 0, 0, 1, 1, 0, 1]
lemma lenC1 : C1.length = 7 := rfl
lemma lenC2 : C2.length = 7 := rfl
lemma lenC1r : C1.reverse.length = 7 := rfl
lemma lenC2r : C2.reverse.length = 7 := rfl

/-- Predecessor of `x_(2r+1)`: `1 (0000101)^(r+1) (1001101)^r 10011`. -/
def Yodd (r : ℕ) : List ℕ := [1] ++ rep (r + 1) C1 ++ rep r C2 ++ [1, 0, 0, 1, 1]
/-- Predecessor of `x_(2r+2)`: `1 (0000101)^(r+1) 0001101 (1001101)^r 10011`. -/
def Yeven (r : ℕ) : List ℕ := [1] ++ rep (r + 1) C1 ++ C3 ++ rep r C2 ++ [1, 0, 0, 1, 1]

lemma S0_odd (r : ℕ) : S0 0 (2 * r + 1) =
    [1, 0] ++ (B0 ++ (rep r B0 ++ rep r B0)) ++ [1, 0, 1] ++ [0, 0] := by
  simp [S0, show 2 * r + 1 = (r + r) + 1 by ring, rep_succ, rep_add]

lemma S0_even (r : ℕ) : S0 0 (2 * r + 2) =
    [1, 0] ++ (B0 ++ (B0 ++ (rep r B0 ++ rep r B0))) ++ [1, 0, 1] ++ [0, 0] := by
  simp [S0, show 2 * r + 2 = (r + r) + 1 + 1 by ring, rep_succ, rep_add]

macro "evalY" : tactic => `(tactic| (
  simp only [val, Yodd, Yeven, List.reverse_append, rep_reverse,
    Nat.ofDigits_append, List.length_append, List.length_reverse,
    rep_length _ lenB0, rep_length _ lenB0r, rep_length _ lenC1, rep_length _ lenC2,
    rep_length _ lenC1r, rep_length _ lenC2r,
    ofDigits_rep _ lenB0, ofDigits_rep _ lenB0r, ofDigits_rep _ lenC1, ofDigits_rep _ lenC2,
    ofDigits_rep _ lenC1r, ofDigits_rep _ lenC2r,
    pow_add, pow_seven, G_succ, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_cons, List.length_nil, mul_add, mul_one]
  simp only [B0, C1, C2, C3, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.length_cons, List.length_nil, List.length_append,
    Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.cast_id, pow_succ, pow_zero,
    pow_add, pow_seven, G_succ]
  ring))

lemma Yodd_step (r : ℕ) : val (Yodd r) + Nat.ofDigits 2 (Yodd r) = val (S0 0 (2 * r + 1)) := by
  rw [S0_odd]; evalY
lemma Yeven_step (r : ℕ) : val (Yeven r) + Nat.ofDigits 2 (Yeven r) = val (S0 0 (2 * r + 2)) := by
  rw [S0_even]; evalY

lemma Yodd_bits (r : ℕ) : ∀ x ∈ Yodd r, x < 2 := by
  simp only [Yodd, List.forall_mem_append]
  exact ⟨⟨⟨by decide, bits_rep (by decide)⟩, bits_rep (by decide)⟩, by decide⟩
lemma Yeven_bits (r : ℕ) : ∀ x ∈ Yeven r, x < 2 := by
  simp only [Yeven, List.forall_mem_append]
  exact ⟨⟨⟨⟨by decide, bits_rep (by decide)⟩, by decide⟩, bits_rep (by decide)⟩, by decide⟩

lemma ofDigits_pos_of_head {S : List ℕ} (h : S.head? = some 1) : 0 < Nat.ofDigits 2 S := by
  obtain ⟨a, t, rfl⟩ : ∃ a t, S = a :: t := by
    cases S with
    | nil => simp at h
    | cons a t => exact ⟨a, t, rfl⟩
  simp at h; subst h; rw [Nat.ofDigits_cons]; simp

/-- **The literal minimality clause fails for the whole family**: every grammar seed `x_k` is
`ra y` for some `y < x_k`, so it lies in the trajectory of a smaller number. -/
theorem literal_minimality_fails (k : ℕ) : ∃ y < val (S0 0 k), ra y = val (S0 0 k) := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · rcases r with _ | r
    · exact ⟨35, by decide, by decide⟩
    · refine ⟨val (Yeven r), ?_, ?_⟩
      · rw [show 2 * (r + 1) = 2 * r + 2 by ring, ← Yeven_step]
        have := ofDigits_pos_of_head (S := Yeven r) (by simp [Yeven]); omega
      · rw [ra_val (Yeven_bits r) (by simp [Yeven]), Yeven_step]; ring_nf
  · refine ⟨val (Yodd r), ?_, ?_⟩
    · rw [← Yodd_step]
      have := ofDigits_pos_of_head (S := Yodd r) (by simp [Yodd]); omega
    · rw [ra_val (Yodd_bits r) (by simp [Yodd]), Yodd_step]

/-- **Parity of ancestors**: a Reverse-and-Add predecessor of an even number is odd, and of an odd
number is even. Hence ancestors of a seed alternate in parity, and a (necessarily even) cycle seed can
only occur at even depth. -/
theorem pred_parity (y : ℕ) (hy : 0 < y) : ra y % 2 = (y + 1) % 2 := by
  have hd : Nat.digits 2 y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hy.ne'
  have h0 := Nat.getLast_digit_ne_zero 2 hy.ne'
  have h2 := Nat.digits_lt_base (b := 2) (m := y) (by norm_num) (List.getLast_mem hd)
  have hlast : (Nat.digits 2 y).getLast hd = 1 := by omega
  have e : Nat.digits 2 y = (Nat.digits 2 y).dropLast ++ [1] := by
    conv_lhs => rw [← List.dropLast_append_getLast hd]
    rw [hlast]
  have hrev : Nat.ofDigits 2 (Nat.digits 2 y).reverse % 2 = 1 := by
    rw [e, List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
    omega
  unfold ra
  omega

/-! ## Minimality under the cycle reading (all k)

A cycle seed is `m = 10 s 00` whose Reverse-and-Add trajectory repeats the pattern forever:
`ra^[4j] m = 10 1^j s 0^j 00` for every `j` (the "cycle of length 4"). On all 6976 A306514 b-file
terms this agrees with the one-step reading `ra^[4] m = 101 s 000` (checked for `j ≤ 12`). -/

/-- `m` is a cycle seed (binary `10 s 00`, non-palindromic cycle of length 4). -/
def IsCycleSeed (m : ℕ) : Prop :=
  ∃ s : List ℕ, (∀ b ∈ s, b < 2) ∧ m = val ([1, 0] ++ s ++ [0, 0]) ∧
    ∀ j : ℕ, ra^[4 * j] m = val ([1, 0] ++ List.replicate j 1 ++ s ++ List.replicate j 0 ++ [0, 0])

lemma val_append (Y Z : List ℕ) : val (Y ++ Z) = val Y * 2 ^ Z.length + val Z := by
  simp only [val, List.reverse_append, Nat.ofDigits_append, List.length_reverse]; ring

lemma val_zeros (Y : List ℕ) (n : ℕ) : val (Y ++ List.replicate n 0) = val Y * 2 ^ n := by
  rw [val_append, List.length_replicate]
  simp [val, List.reverse_replicate, ofDigits_zeros]

/-- Every later pattern point of a cycle seed is divisible by `8`. -/
lemma seed_dvd (m : ℕ) (hm : IsCycleSeed m) (j : ℕ) (hj : 1 ≤ j) : 8 ∣ ra^[4 * j] m := by
  obtain ⟨s, -, -, h⟩ := hm
  rw [h j, show [1, 0] ++ List.replicate j 1 ++ s ++ List.replicate j 0 ++ [0, 0]
      = ([1, 0] ++ List.replicate j 1 ++ s) ++ List.replicate (j + 2) 0 by
        simp [List.replicate_add, List.append_assoc], val_zeros]
  exact Dvd.dvd.mul_left (by
    rw [show j + 2 = (j - 1) + 3 by omega, pow_add]; exact Dvd.intro_left _ rfl) _

lemma val_S0_mod (k : ℕ) : val (S0 0 k) % 8 = 4 := by
  have : S0 0 k = ([1, 0] ++ rep k B0 ++ [1, 0]) ++ [1] ++ List.replicate 2 0 := by simp [S0]
  rw [this, val_zeros, val_append]; simp [val]; omega
lemma val_S2_mod (k : ℕ) : val (S2 0 k) % 8 = 4 := by
  have : S2 0 k = ([1, 0, 1, 1] ++ rep k B2 ++ [0]) ++ [1] ++ List.replicate 2 0 := by simp [S2]
  rw [this, val_zeros, val_append]; simp [val]; omega
lemma val_S1_mod (k : ℕ) : val (S1 0 k) % 2 = 1 := by
  have : S1 0 k = ([1, 1, 0] ++ rep k B1 ++ [1, 0, 0]) ++ [1] := by simp [S1]
  rw [this, val_append]; simp [val]
lemma val_S3_mod (k : ℕ) : val (S3 0 k) % 2 = 1 := by
  have : S3 0 k = ([1, 1] ++ rep k B3 ++ [1, 0, 0, 0, 0]) ++ [1] := by simp [S3]
  rw [this, val_append]; simp [val]

lemma ra_S0 (k : ℕ) : ra (val (S0 0 k)) = val (S1 0 k) := by
  rw [ra_val (S0_bits 0 k) (by simp [S0]), step0]
lemma ra_S1 (k : ℕ) : ra (val (S1 0 k)) = val (S2 0 k) := by
  rw [ra_val (S1_bits 0 k) (by simp [S1]), step1]
lemma ra_S2 (k : ℕ) : ra (val (S2 0 k)) = val (S3 0 k) := by
  rw [ra_val (S2_bits 0 k) (by simp [S2]), step2]

/-- **No cycle seed reaches a grammar seed**: if a cycle seed `m` has `x_k` in its trajectory,
it reaches it at step `0`, i.e. `m = x_k`. Holds for every `k`. -/
theorem seed_reaches_only_at_zero (k m t : ℕ) (hm : IsCycleSeed m)
    (ht : ra^[t] m = val (S0 0 k)) : t = 0 := by
  by_contra h0
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ t = 4 * q + r := ⟨t / 4, t % 4, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod t 4).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hq : 1 ≤ q := by omega
    have := seed_dvd m hm q hq
    rw [add_zero] at ht; rw [ht] at this
    have := val_S0_mod k; omega
  · have key : ra^[4 * (q + 1)] m = ra^[4 - r] (val (S0 0 k)) := by
      rw [← ht, ← Function.iterate_add_apply]; congr 1; omega
    have hd := seed_dvd m hm (q + 1) (by omega)
    rw [key] at hd
    interval_cases r
    · -- 4 - 1 = 3 steps: S3
      simp only [show 4 - 1 = 3 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
        ra_S0, ra_S1, ra_S2] at hd
      have := val_S3_mod k; omega
    · simp only [show 4 - 2 = 2 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
        ra_S0, ra_S1] at hd
      have := val_S2_mod k; omega
    · simp only [show 4 - 3 = 1 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
        ra_S0] at hd
      have := val_S1_mod k; omega

/-- **Minimality (A306517, cycle reading)**: `x_k` is not in the trajectory of any smaller cycle
seed. -/
theorem minimality (k : ℕ) :
    ¬ ∃ m < val (S0 0 k), IsCycleSeed m ∧ ∃ t, ra^[t] m = val (S0 0 k) := by
  rintro ⟨m, hlt, hm, t, ht⟩
  have := seed_reaches_only_at_zero k m t hm ht
  subst this
  simp at ht; omega

/-- `x_k` is itself a cycle seed (from `cycle_iter`). -/
theorem grammar_seed_is_cycle_seed (k : ℕ) : IsCycleSeed (val (S0 0 k)) := by
  refine ⟨rep k B0 ++ [1, 0, 1], ?_, ?_, ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨bits_rep B_bits.1, by decide⟩
  · simp [S0]
  · intro j
    rw [cycle_iter]
    simp [S0, List.append_assoc]

/-- **The A306517 observation, under the cycle reading**: every grammar string
`10 (1010010)^k 101 00` is a cycle seed that lies in the trajectory of no smaller cycle seed. -/
theorem observation (k : ℕ) : IsCycleSeed (val (S0 0 k)) ∧
    ¬ ∃ m < val (S0 0 k), IsCycleSeed m ∧ ∃ t, ra^[t] m = val (S0 0 k) :=
  ⟨grammar_seed_is_cycle_seed k, minimality k⟩

/-! ## Minimality under the one-step reading (k ≥ 2)

One-step seed: `m = 10 s 00` with `ra^[4] m = 101 s 000`. If such `m` reaches `x_k` in `t ≥ 1` steps then
`t ≤ 4` is impossible (`ra^[4] m` is divisible by `8`, but `ra^[4-t] x_k ∈ {x_k, S3, S2, S1}` is not),
`t = 5` is impossible (ancestors alternate in parity, `m` and `x_k` are even), and `t ≥ 6` is impossible
because `x_k` has no ancestor at depth `6` (`no_depth6`). The last fact is proved with end windows:
for `z` with `n ≥ 2a` bits, `ra z mod 2^a` and `ra z / 2^(n-a)` depend only on the low and high `a` bits
of `z` (up to a carry `0/1`), and a kernel-checked finite propagation from the window of `x_k`
(`596`, `1354`, the same for every `k ≥ 2`) dies after six levels (`levels_empty`). -/

/-- `a`-bit reversal. -/
def revA : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a + 1, v => v % 2 * 2 ^ a + revA a (v / 2)

/-- Window test: can a predecessor with top window `vT` exist below the window `(lo, tp)`? -/
def okW (a lo tp vT : ℕ) : Bool :=
  let vB := (lo + 2 ^ a - revA a vT) % 2 ^ a
  let s := vT + revA a vB
  s == tp / 2 || s + 1 == tp / 2 || s == tp || s + 1 == tp

/-- Candidate predecessor windows (low `a-1` bits, top `a` bits). -/
def cands (a lo tp : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 ^ (a - 1))).filter (fun i => okW a lo tp (2 ^ (a - 1) + i))).map
    (fun i => ((lo + 2 ^ a - revA a (2 ^ (a - 1) + i)) % 2 ^ a % 2 ^ (a - 1), 2 ^ (a - 1) + i))

def stepW (a : ℕ) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) := (S.flatMap (fun p => cands a p.1 p.2)).dedup

set_option maxRecDepth 1000000 in
/-- Kernel-checked finite propagation (no `native_decide`). -/
theorem levels_empty :
    stepW 5 (stepW 6 (stepW 7 (stepW 8 (stepW 9 (stepW 10 [(596, 1354)]))))) = [] := by
  decide +kernel

/-- Number of binary digits. -/
def blen (z : ℕ) : ℕ := (Nat.digits 2 z).length

lemma revA_lt : ∀ a v, revA a v < 2 ^ a
  | 0, _ => by simp [revA]
  | a + 1, v => by
    have h1 := revA_lt a (v / 2)
    have h3 : v % 2 * 2 ^ a ≤ 1 * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
    simp only [revA, pow_succ]
    linarith

lemma revA_ofDigits : ∀ (L : List ℕ), (∀ b ∈ L, b < 2) →
    revA L.length (Nat.ofDigits 2 L) = Nat.ofDigits 2 L.reverse
  | [], _ => by simp [revA]
  | b :: L, h => by
    have hb : b < 2 := h b (by simp)
    have hL : ∀ x ∈ L, x < 2 := fun x hx => h x (by simp [hx])
    simp only [List.length_cons, revA, Nat.ofDigits_cons, List.reverse_cons, Nat.ofDigits_append,
      List.length_reverse, Nat.cast_id]
    rw [show (b + 2 * Nat.ofDigits 2 L) % 2 = b by omega,
      show (b + 2 * Nat.ofDigits 2 L) / 2 = Nat.ofDigits 2 L by omega, revA_ofDigits L hL]
    simp only [Nat.ofDigits_nil, mul_zero, add_zero]
    ring

lemma ofDigits_split (L : List ℕ) (h : ∀ b ∈ L, b < 2) (a : ℕ) (ha : a ≤ L.length) :
    Nat.ofDigits 2 L = Nat.ofDigits 2 (L.take a) + 2 ^ a * Nat.ofDigits 2 (L.drop a) ∧
    Nat.ofDigits 2 (L.take a) < 2 ^ a := by
  have e := Nat.ofDigits_append (b := 2) (l1 := L.take a) (l2 := L.drop a)
  rw [List.take_append_drop, List.length_take, min_eq_left ha] at e
  refine ⟨e, ?_⟩
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := L.take a) (by norm_num)
    (fun x hx => h x (List.mem_of_mem_take hx))
  rwa [List.length_take, min_eq_left ha] at this

lemma blen_bounds (z : ℕ) (hz : 0 < z) : 2 ^ (blen z - 1) ≤ z ∧ z < 2 ^ blen z ∧ 1 ≤ blen z := by
  have h1 := Nat.lt_base_pow_length_digits (b := 2) (m := z) (by norm_num)
  have h2 := Nat.base_pow_length_digits_le 2 z (by norm_num) hz.ne'
  have h3 : 1 ≤ blen z := by
    unfold blen; rw [Nat.digits_len 2 z (by norm_num) hz.ne']; omega
  refine ⟨?_, h1, h3⟩
  unfold blen at *
  obtain ⟨n, hn⟩ : ∃ n, (Nat.digits 2 z).length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h3).symm⟩
  rw [hn] at h2 ⊢; rw [pow_succ] at h2; simp only [Nat.add_sub_cancel]; omega

lemma rev_lt (z : ℕ) : Nat.ofDigits 2 (Nat.digits 2 z).reverse < 2 ^ blen z := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 z).reverse) (by norm_num)
    (fun x hx => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx))
  rwa [List.length_reverse] at this

lemma blen_ra (z : ℕ) (hz : 0 < z) : blen z ≤ blen (ra z) ∧ blen (ra z) ≤ blen z + 1 := by
  obtain ⟨z1, z2, z3⟩ := blen_bounds z hz
  have hw : 0 < ra z := by unfold ra; omega
  obtain ⟨w1, w2, w3⟩ := blen_bounds (ra z) hw
  have hr := rev_lt z
  have hle : z ≤ ra z := Nat.le_add_right _ _
  have hlt : ra z < 2 ^ (blen z + 1) := by unfold ra; rw [pow_succ]; omega
  constructor
  · by_contra hc; push_neg at hc
    have : 2 ^ blen (ra z) ≤ 2 ^ (blen z - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · by_contra hc; push_neg at hc
    have : 2 ^ (blen z + 1) ≤ 2 ^ (blen (ra z) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma sub_mod_helper (P x y : ℕ) (hx : x < P) (hy : y < P) : ((x + y) % P + P - y) % P = x := by
  rcases Nat.lt_or_ge (x + y) P with h | h
  · rw [Nat.mod_eq_of_lt h, show x + y + P - y = x + P by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  · rw [show (x + y) % P = x + y - P by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)],
      show x + y - P + P - y = x by omega, Nat.mod_eq_of_lt hx]

/-- **Window lemma.** -/
lemma window (z a : ℕ) (hz : 0 < z) (hn : 2 * a ≤ blen z) :
    ra z % 2 ^ a = (z % 2 ^ a + revA a (z / 2 ^ (blen z - a))) % 2 ^ a ∧
    z / 2 ^ (blen z - a) + revA a (z % 2 ^ a) ≤ ra z / 2 ^ (blen z - a) ∧
    ra z / 2 ^ (blen z - a) ≤ z / 2 ^ (blen z - a) + revA a (z % 2 ^ a) + 1 := by
  set n := blen z with hnd
  set Z := Nat.digits 2 z with hZd
  have hbits : ∀ b ∈ Z, b < 2 := fun b hb => Nat.digits_lt_base (by norm_num) hb
  have hZ : Nat.ofDigits 2 Z = z := Nat.ofDigits_digits 2 z
  have hlen : Z.length = n := rfl
  set B := Z.take a with hBd
  set R := Z.drop a with hRd
  have hR : R.length = n - a := by simp [R, hlen]
  have hRb : ∀ b ∈ R, b < 2 := fun b hb => hbits b (List.mem_of_mem_drop hb)
  set M := R.take (n - 2 * a) with hMd
  set T := R.drop (n - 2 * a) with hTd
  obtain ⟨e1, hB⟩ := ofDigits_split Z hbits a (by omega)
  obtain ⟨e2, hM⟩ := ofDigits_split R hRb (n - 2 * a) (by omega)
  have hBl : B.length = a := by simp [B, hlen]; omega
  have hMl : M.length = n - 2 * a := by simp [M, hR]; omega
  have hTl : T.length = a := by simp [T, hR]; omega
  have hBb : ∀ b ∈ B, b < 2 := fun b hb => hbits b (List.mem_of_mem_take hb)
  have hMb : ∀ b ∈ M, b < 2 := fun b hb => hRb b (List.mem_of_mem_take hb)
  have hTb : ∀ b ∈ T, b < 2 := fun b hb => hRb b (List.mem_of_mem_drop hb)
  have lt_of (X : List ℕ) (hX : ∀ b ∈ X, b < 2) : Nat.ofDigits 2 X < 2 ^ X.length :=
    Nat.ofDigits_lt_base_pow_length (by norm_num) hX
  have lt_rev (X : List ℕ) (hX : ∀ b ∈ X, b < 2) : Nat.ofDigits 2 X.reverse < 2 ^ X.length := by
    have := lt_of X.reverse (fun b hb => hX b (List.mem_reverse.mp hb))
    rwa [List.length_reverse] at this
  have hT := lt_of T hTb; rw [hTl] at hT
  have hMv := lt_of M hMb; rw [hMl] at hMv
  have rB := lt_rev B hBb; rw [hBl] at rB
  have rT := lt_rev T hTb; rw [hTl] at rT
  have rM := lt_rev M hMb; rw [hMl] at rM
  set P := 2 ^ a with hP
  set Q := 2 ^ (n - 2 * a) with hQ
  have hK : 2 ^ (n - a) = P * Q := by rw [hP, hQ, ← pow_add]; congr 1; omega
  have hz_eq : z = Nat.ofDigits 2 B + P * (Nat.ofDigits 2 M + Q * Nat.ofDigits 2 T) := by
    rw [← hZ, e1, e2]
  have hZsplit : Z = B ++ (M ++ T) := by rw [List.take_append_drop, List.take_append_drop]
  have hrev : Nat.ofDigits 2 Z.reverse =
      Nat.ofDigits 2 T.reverse + P * (Nat.ofDigits 2 M.reverse + Q * Nat.ofDigits 2 B.reverse) := by
    rw [hZsplit]
    simp only [List.reverse_append, Nat.ofDigits_append, List.length_reverse, List.length_append,
      hTl, hMl, hP, hQ]
    rw [pow_add]
    ring
  have hmod : z % P = Nat.ofDigits 2 B := by
    rw [hz_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  have hlow : Nat.ofDigits 2 B + P * Nat.ofDigits 2 M < P * Q := by
    have : P * (Nat.ofDigits 2 M + 1) ≤ P * Q := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hdiv : z / 2 ^ (n - a) = Nat.ofDigits 2 T := by
    rw [hK, show z = (Nat.ofDigits 2 B + P * Nat.ofDigits 2 M) + P * Q * Nat.ofDigits 2 T by
      rw [hz_eq]; ring, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  have hrT : revA a (Nat.ofDigits 2 T) = Nat.ofDigits 2 T.reverse := by
    rw [← hTl]; exact revA_ofDigits T hTb
  have hrB : revA a (Nat.ofDigits 2 B) = Nat.ofDigits 2 B.reverse := by
    rw [← hBl]; exact revA_ofDigits B hBb
  have hra : ra z = (Nat.ofDigits 2 B + Nat.ofDigits 2 T.reverse) +
      P * ((Nat.ofDigits 2 M + Nat.ofDigits 2 M.reverse) +
        Q * (Nat.ofDigits 2 T + Nat.ofDigits 2 B.reverse)) := by
    show z + Nat.ofDigits 2 Z.reverse = _
    rw [hrev]; nth_rewrite 1 [hz_eq]; ring
  rw [hdiv, hmod, hrT, hrB, hK]
  refine ⟨?_, ?_⟩
  · rw [hra, Nat.add_mul_mod_self_left]
  · set lowp := (Nat.ofDigits 2 B + Nat.ofDigits 2 T.reverse) +
      P * (Nat.ofDigits 2 M + Nat.ofDigits 2 M.reverse) with hlowp
    have hlp : lowp < 2 * (P * Q) := by
      have : P * (Nat.ofDigits 2 M + Nat.ofDigits 2 M.reverse + 2) ≤ P * (2 * Q) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hPQ : 0 < P * Q := by positivity
    have hra2 : ra z = lowp + (P * Q) * (Nat.ofDigits 2 T + Nat.ofDigits 2 B.reverse) := by
      rw [hra, hlowp]; ring
    have hdivr : ra z / (P * Q) = lowp / (P * Q) + (Nat.ofDigits 2 T + Nat.ofDigits 2 B.reverse) := by
      rw [hra2, Nat.add_mul_div_left _ _ hPQ]
    have : lowp / (P * Q) < 2 := (Nat.div_lt_iff_lt_mul hPQ).mpr (by linarith)
    rw [hdivr]
    generalize lowp / (P * Q) = c at this ⊢
    omega

/-- One level of the window propagation is sound. -/
lemma win_pred (a lo tp z : ℕ) (ha : 1 ≤ a) (hz : 0 < z) (hn : 2 * (a + 1) ≤ blen z)
    (hlo : ra z % 2 ^ (a + 1) = lo) (htp : ra z / 2 ^ (blen (ra z) - (a + 2)) = tp) :
    (z % 2 ^ a, z / 2 ^ (blen z - (a + 1))) ∈ cands (a + 1) lo tp := by
  obtain ⟨w1, w2, w3⟩ := window z (a + 1) hz hn
  obtain ⟨z1, z2, z3⟩ := blen_bounds z hz
  obtain ⟨l1, l2⟩ := blen_ra z hz
  set n := blen z
  set oT := z / 2 ^ (n - (a + 1)) with hoT
  set oB := z % 2 ^ (a + 1) with hoB
  have hsplit : 2 ^ n = 2 ^ (a + 1) * 2 ^ (n - (a + 1)) := by rw [← pow_add]; congr 1; omega
  have hTlt : oT < 2 ^ (a + 1) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hsplit]; exact z2)
  have hTge : 2 ^ a ≤ oT := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← pow_add, show a + (n - (a + 1)) = n - 1 by omega]; exact z1
  have hBlt : oB < 2 ^ (a + 1) := Nat.mod_lt _ (by positivity)
  have hrlt := revA_lt (a + 1) oT
  have hvB : (lo + 2 ^ (a + 1) - revA (a + 1) oT) % 2 ^ (a + 1) = oB := by
    rw [← hlo, w1]; exact sub_mod_helper _ _ _ hBlt hrlt
  have hq : ra z / 2 ^ (n - (a + 1)) = tp / 2 ∨ ra z / 2 ^ (n - (a + 1)) = tp := by
    rcases Nat.eq_or_lt_of_le l1 with he | he
    · left
      rw [← htp, ← he, Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    · right
      rw [← htp, show blen (ra z) = n + 1 by omega]; congr 2; omega
  unfold cands
  simp only [List.mem_map, List.mem_filter, List.mem_range, Nat.add_sub_cancel]
  refine ⟨oT - 2 ^ a, ⟨by omega, ?_⟩, ?_⟩
  · rw [show 2 ^ a + (oT - 2 ^ a) = oT by omega]
    simp only [okW, hvB, Bool.or_eq_true, beq_iff_eq]
    omega
  · rw [show 2 ^ a + (oT - 2 ^ a) = oT by omega, hvB, hoB,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ a))]

lemma mem_stepW {a : ℕ} {S : List (ℕ × ℕ)} {p q : ℕ × ℕ} (hp : p ∈ S)
    (hq : q ∈ cands a p.1 p.2) : q ∈ stepW a S := by
  unfold stepW; rw [List.mem_dedup, List.mem_flatMap]; exact ⟨p, hp, hq⟩

lemma ra_zero : ra 0 = 0 := by simp [ra]

lemma iter_zero (d : ℕ) : ra^[d] 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, ra_zero]

lemma iter_ge (z : ℕ) : ∀ e, z ≤ ra^[e] z := by
  intro e; induction e with
  | zero => exact le_refl _
  | succ e ih => rw [Function.iterate_succ_apply']; exact ih.trans (Nat.le_add_right _ _)

lemma digits_val {S : List ℕ} (hS : ∀ x ∈ S, x < 2) (h1 : S.head? = some 1) :
    Nat.digits 2 (val S) = S.reverse := by
  have hne : S ≠ [] := by rintro rfl; simp at h1
  apply Nat.digits_ofDigits 2 (by norm_num)
  · intro x hx; exact hS x (List.mem_reverse.mp hx)
  · intro h
    rw [List.getLast_reverse]
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp at h1 ⊢; omega

lemma val_lt (S : List ℕ) (hS : ∀ x ∈ S, x < 2) : val S < 2 ^ S.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := S.reverse) (by norm_num)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  rwa [List.length_reverse] at this

/-- The window of `x_k` (`k ≥ 2`): low 10 bits `596`, top 11 bits `1354`. -/
lemma x_window (k : ℕ) (hk : 2 ≤ k) :
    val (S0 0 k) % 2 ^ 10 = 596 ∧ val (S0 0 k) / 2 ^ (blen (val (S0 0 k)) - 11) = 1354 ∧
    blen (val (S0 0 k)) = 7 * k + 7 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hbl : blen (val (S0 0 (k + 2))) = 7 * (k + 2) + 7 := by
    unfold blen; rw [digits_val (S0_bits 0 _) (by simp [S0]), List.length_reverse]
    simp [S0, rep_length _ lenB0]
  refine ⟨?_, ?_, hbl⟩
  · have e : S0 0 (k + 2) = ([1, 0] ++ B0 ++ rep k B0) ++ (B0 ++ [1, 0, 1, 0, 0]) := by
      rw [S0, rep_succ, rep_succ, ← rep_comm k B0]
      simp
    rw [e, val_append]
    have : val (B0 ++ [1, 0, 1, 0, 0]) = 2644 := by decide
    have hl12 : (B0 ++ [1, 0, 1, 0, 0]).length = 12 := rfl
    rw [this, hl12]
    omega
  · have e : S0 0 (k + 2) = [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] ++
        ([1, 0, 0, 1, 0] ++ rep k B0 ++ [1, 0, 1, 0, 0]) := by
      simp [S0, rep_succ, B0]
    have hRb : ∀ x ∈ [1, 0, 0, 1, 0] ++ rep k B0 ++ [1, 0, 1, 0, 0], x < 2 := by
      simp only [List.forall_mem_append]
      exact ⟨⟨by decide, bits_rep B_bits.1⟩, by decide⟩
    have hRl : ([1, 0, 0, 1, 0] ++ rep k B0 ++ [1, 0, 1, 0, 0]).length = 7 * (k + 2) + 7 - 11 := by
      simp [rep_length _ lenB0]; omega
    rw [hbl, e, val_append, hRl, show val [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0] = 1354 by decide]
    have hv := val_lt _ hRb
    rw [hRl] at hv
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hv, zero_add]

/-- **No ancestor at depth 6**: for `k ≥ 2`, no `z` has `ra^[6] z = x_k`. -/
theorem no_depth6 (k : ℕ) (hk : 2 ≤ k) (z : ℕ) : ra^[6] z ≠ val (S0 0 k) := by
  intro h
  obtain ⟨xlo, xtp, xbl⟩ := x_window k hk
  have hx8 := val_S0_mod k
  have hzpos : 0 < z := by
    by_contra h0
    rw [show z = 0 by omega, iter_zero] at h; omega
  have pos : ∀ d, 0 < ra^[d] z := fun d => lt_of_lt_of_le hzpos (iter_ge z d)
  have e (d : ℕ) : ra (ra^[d] z) = ra^[d + 1] z := (Function.iterate_succ_apply' ra d z).symm
  have hx : ra (ra^[5] z) = val (S0 0 k) := by rw [e]; exact h
  have L1 : blen (val (S0 0 k)) ≤ blen (ra^[5] z) + 1 := by rw [← hx]; exact (blen_ra _ (pos 5)).2
  have L2 : blen (ra^[5] z) ≤ blen (ra^[4] z) + 1 := by rw [← e 4]; exact (blen_ra _ (pos 4)).2
  have L3 : blen (ra^[4] z) ≤ blen (ra^[3] z) + 1 := by rw [← e 3]; exact (blen_ra _ (pos 3)).2
  have L4 : blen (ra^[3] z) ≤ blen (ra^[2] z) + 1 := by rw [← e 2]; exact (blen_ra _ (pos 2)).2
  have L5 : blen (ra^[2] z) ≤ blen (ra^[1] z) + 1 := by rw [← e 1]; exact (blen_ra _ (pos 1)).2
  have L6 : blen (ra^[1] z) ≤ blen (ra^[0] z) + 1 := by rw [← e 0]; exact (blen_ra _ (pos 0)).2
  have p1 := win_pred 9 596 1354 (ra^[5] z) (by norm_num) (pos 5) (by omega)
    (by rw [hx]; exact xlo) (by rw [hx]; exact xtp)
  have p2 := win_pred 8 _ _ (ra^[4] z) (by norm_num) (pos 4) (by omega) (by rw [e 4]) (by rw [e 4])
  have p3 := win_pred 7 _ _ (ra^[3] z) (by norm_num) (pos 3) (by omega) (by rw [e 3]) (by rw [e 3])
  have p4 := win_pred 6 _ _ (ra^[2] z) (by norm_num) (pos 2) (by omega) (by rw [e 2]) (by rw [e 2])
  have p5 := win_pred 5 _ _ (ra^[1] z) (by norm_num) (pos 1) (by omega) (by rw [e 1]) (by rw [e 1])
  have p6 := win_pred 4 _ _ (ra^[0] z) (by norm_num) (pos 0) (by omega) (by rw [e 0]) (by rw [e 0])
  have m1 := mem_stepW (S := [(596, 1354)]) (List.mem_singleton_self _) p1
  have m2 := mem_stepW m1 p2
  have m3 := mem_stepW m2 p3
  have m4 := mem_stepW m3 p4
  have m5 := mem_stepW m4 p5
  have m6 := mem_stepW m5 p6
  rw [levels_empty] at m6
  simp at m6

/-- One-step seed: `m = 10 s 00` with `ra^[4] m = 101 s 000`. -/
def IsSeed1 (m : ℕ) : Prop :=
  ∃ s : List ℕ, (∀ b ∈ s, b < 2) ∧ m = val ([1, 0] ++ s ++ [0, 0]) ∧
    ra^[4] m = val ([1, 0, 1] ++ s ++ [0, 0, 0])

lemma iter_parity (z : ℕ) (hz : 0 < z) : ∀ d, (ra^[d] z) % 2 = (z + d) % 2 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', pred_parity _ (lt_of_lt_of_le hz (iter_ge z d))]
    omega

set_option maxHeartbeats 1000000 in
/-- **Minimality under the one-step reading** (`k ≥ 2`): `x_k` is not in the trajectory of any
smaller one-step seed. -/
theorem minimality_one_step (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ m < val (S0 0 k), IsSeed1 m ∧ ∃ t, ra^[t] m = val (S0 0 k) := by
  rintro ⟨m, hlt, ⟨s, hs, hm, h4⟩, t, ht⟩
  have hx8 := val_S0_mod k
  have h8 : 8 ∣ ra^[4] m := by
    rw [h4, show [1, 0, 1] ++ s ++ [0, 0, 0] = ([1, 0, 1] ++ s) ++ List.replicate 3 0 by simp,
      val_zeros]
    exact ⟨val ([1, 0, 1] ++ s), by ring⟩
  have hmform : m = val ([1, 0] ++ s) * 2 ^ 2 := by
    rw [hm, show [1, 0] ++ s ++ [0, 0] = ([1, 0] ++ s) ++ List.replicate 2 0 by simp, val_zeros]
  have hmpos : 0 < m := by
    have : 0 < val ([1, 0] ++ s) := by
      have h2 : val [1, 0] = 2 := by decide
      have h3 : 0 < 2 ^ s.length := by positivity
      rw [val_append, h2]; omega
    rw [hmform]; omega
  have hmeven : m % 2 = 0 := by rw [hmform]; omega
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp at ht; omega
  rcases Nat.lt_or_ge t 5 with h5 | h5
  · have key : ra^[4] m = ra^[4 - t] (ra^[t] m) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : t ≤ 4)]
    rw [key, ht] at h8
    interval_cases t
    · simp only [show 4 - 1 = 3 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
        ra_S0, ra_S1, ra_S2] at h8
      have := val_S3_mod k; omega
    · simp only [show 4 - 2 = 2 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
        ra_S0, ra_S1] at h8
      have := val_S2_mod k; omega
    · simp only [show 4 - 3 = 1 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
        ra_S0] at h8
      have := val_S1_mod k; omega
    · simp only [show 4 - 4 = 0 from rfl, Function.iterate_zero_apply] at h8
      omega
  rcases Nat.eq_or_lt_of_le h5 with h55 | h6
  · subst h55
    have := iter_parity m hmpos 5
    rw [ht] at this; omega
  · apply no_depth6 k hk (ra^[t - 6] m)
    rw [← Function.iterate_add_apply, show 6 + (t - 6) = t by omega]; exact ht

/-! ## The cases k = 0 and k = 1: exact predecessor enumeration

With `a = n / 2` the window lemma determines a predecessor `z` (of bit length `n`) up to its middle bit,
so `exactPreds` lists every predecessor exactly; the ancestor trees of `x_0 = 84` and `x_1 = 10836` die
at depth 3 and 5 (kernel-checked). -/

/-- Computable bit length (fuel version). -/
def blF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, z => if z = 0 then 0 else blF f (z / 2) + 1

lemma blF_eq : ∀ f z, z ≤ f → blF f z = blen z
  | 0, z, h => by
    have : z = 0 := by omega
    subst this; simp [blF, blen]
  | f + 1, z, h => by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp [blF, blen]
    · rw [blF, if_neg hz.ne', blF_eq f (z / 2) (by omega)]
      unfold blen
      rw [Nat.digits_def' (by norm_num) hz, List.length_cons]

lemma ra_eq (z : ℕ) : ra z = z + revA (blen z) z := by
  have h := revA_ofDigits (Nat.digits 2 z) (fun b hb => Nat.digits_lt_base (by norm_num) hb)
  rw [Nat.ofDigits_digits] at h
  unfold ra blen; rw [h]

/-- All predecessors of `w`, exactly. -/
def exactPreds (w : ℕ) : List ℕ :=
  [blF w w - 1, blF w w].flatMap (fun n =>
    (List.range (2 ^ (n / 2 - 1))).flatMap (fun i =>
      (List.range (2 ^ (n - 2 * (n / 2)))).filterMap (fun mid =>
        let vT := 2 ^ (n / 2 - 1) + i
        let vB := (w % 2 ^ (n / 2) + 2 ^ (n / 2) - revA (n / 2) vT) % 2 ^ (n / 2)
        let z := vT * 2 ^ (n - n / 2) + mid * 2 ^ (n / 2) + vB
        if z + revA n z = w then some z else none)))

def expandP (S : List ℕ) : List ℕ := (S.flatMap exactPreds).dedup

set_option maxRecDepth 1000000 in
theorem tree0_dies : expandP (expandP (expandP [84])) = [] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tree1_dies : expandP (expandP (expandP (expandP (expandP [10836])))) = [] := by
  decide +kernel

lemma exact_sound (z : ℕ) (hz : 0 < z) (hn : 2 ≤ blen z) : z ∈ exactPreds (ra z) := by
  obtain ⟨z1, z2, z3⟩ := blen_bounds z hz
  obtain ⟨l1, l2⟩ := blen_ra z hz
  set n := blen z with hnd
  set a := n / 2 with had
  have ha : 1 ≤ a := by omega
  obtain ⟨w1, -, -⟩ := window z a hz (by omega)
  set oT := z / 2 ^ (n - a) with hoT
  set oB := z % 2 ^ a with hoB
  have hsplit : 2 ^ n = 2 ^ a * 2 ^ (n - a) := by rw [← pow_add]; congr 1; omega
  have hTlt : oT < 2 ^ a :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hsplit]; exact z2)
  have hTge : 2 ^ (a - 1) ≤ oT := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← pow_add, show a - 1 + (n - a) = n - 1 by omega]; exact z1
  have hBlt : oB < 2 ^ a := Nat.mod_lt _ (by positivity)
  have hrlt := revA_lt a oT
  have hvB : (ra z % 2 ^ a + 2 ^ a - revA a oT) % 2 ^ a = oB := by
    rw [w1]; exact sub_mod_helper _ _ _ hBlt hrlt
  set mid := z / 2 ^ a % 2 ^ (n - 2 * a) with hmid
  have hmidlt : mid < 2 ^ (n - 2 * a) := Nat.mod_lt _ (by positivity)
  have hzrep : z = oT * 2 ^ (n - a) + mid * 2 ^ a + oB := by
    have e1 := Nat.div_add_mod z (2 ^ a)
    have e2 := Nat.div_add_mod (z / 2 ^ a) (2 ^ (n - 2 * a))
    have e3 : z / 2 ^ a / 2 ^ (n - 2 * a) = oT := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, show a + (n - 2 * a) = n - a by omega]
    have e4 : 2 ^ (n - a) = 2 ^ (n - 2 * a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
    rw [e3] at e2
    rw [e4]
    calc z = 2 ^ a * (z / 2 ^ a) + z % 2 ^ a := e1.symm
      _ = 2 ^ a * (2 ^ (n - 2 * a) * oT + mid) + oB := by rw [e2]
      _ = oT * (2 ^ (n - 2 * a) * 2 ^ a) + mid * 2 ^ a + oB := by ring
  have hn_mem : n ∈ [blF (ra z) (ra z) - 1, blF (ra z) (ra z)] := by
    rw [blF_eq _ _ le_rfl]
    rcases Nat.eq_or_lt_of_le l1 with he | he
    · simp [← he]
    · simp; omega
  unfold exactPreds
  rw [List.mem_flatMap]
  refine ⟨n, hn_mem, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨oT - 2 ^ (a - 1), List.mem_range.mpr (by
    rw [← had]
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨mid, List.mem_range.mpr hmidlt, ?_⟩
  simp only [← had, show 2 ^ (a - 1) + (oT - 2 ^ (a - 1)) = oT by omega, hvB, ← hzrep]
  rw [if_pos (by rw [← ra_eq])]

lemma mem_expandP {S : List ℕ} {w z : ℕ} (hw : w ∈ S) (hz : z ∈ exactPreds w) : z ∈ expandP S := by
  unfold expandP; rw [List.mem_dedup, List.mem_flatMap]; exact ⟨w, hw, hz⟩

lemma blen_x (k : ℕ) : blen (val (S0 0 k)) = 7 * k + 7 := by
  unfold blen; rw [digits_val (S0_bits 0 _) (by simp [S0]), List.length_reverse]
  simp [S0, rep_length _ lenB0]

/-- No ancestor of `x_0 = 84` at depth 3. -/
theorem no_depth3_k0 (z : ℕ) : ra^[3] z ≠ val (S0 0 0) := by
  intro h
  have hx : val (S0 0 0) = 84 := by decide
  have hbl := blen_x 0
  have hzpos : 0 < z := by
    by_contra h0; rw [show z = 0 by omega, iter_zero] at h; omega
  have pos : ∀ d, 0 < ra^[d] z := fun d => lt_of_lt_of_le hzpos (iter_ge z d)
  have e (d : ℕ) : ra (ra^[d] z) = ra^[d + 1] z := (Function.iterate_succ_apply' ra d z).symm
  have L1 : blen (val (S0 0 0)) ≤ blen (ra^[2] z) + 1 := by
    rw [← h, ← e 2]; exact (blen_ra _ (pos 2)).2
  have L2 : blen (ra^[2] z) ≤ blen (ra^[1] z) + 1 := by rw [← e 1]; exact (blen_ra _ (pos 1)).2
  have L3 : blen (ra^[1] z) ≤ blen (ra^[0] z) + 1 := by rw [← e 0]; exact (blen_ra _ (pos 0)).2
  have q1 := exact_sound (ra^[2] z) (pos 2) (by omega)
  have q2 := exact_sound (ra^[1] z) (pos 1) (by omega)
  have q3 := exact_sound (ra^[0] z) (pos 0) (by omega)
  rw [e 2, h, hx] at q1
  rw [e 1] at q2
  rw [e 0] at q3
  have m1 := mem_expandP (S := [84]) (List.mem_singleton_self _) q1
  have m2 := mem_expandP m1 q2
  have m3 := mem_expandP m2 q3
  rw [tree0_dies] at m3; simp at m3

/-- No ancestor of `x_1 = 10836` at depth 5. -/
theorem no_depth5_k1 (z : ℕ) : ra^[5] z ≠ val (S0 0 1) := by
  intro h
  have hx : val (S0 0 1) = 10836 := by decide
  have hbl := blen_x 1
  have hzpos : 0 < z := by
    by_contra h0; rw [show z = 0 by omega, iter_zero] at h; omega
  have pos : ∀ d, 0 < ra^[d] z := fun d => lt_of_lt_of_le hzpos (iter_ge z d)
  have e (d : ℕ) : ra (ra^[d] z) = ra^[d + 1] z := (Function.iterate_succ_apply' ra d z).symm
  have L1 : blen (val (S0 0 1)) ≤ blen (ra^[4] z) + 1 := by
    rw [← h, ← e 4]; exact (blen_ra _ (pos 4)).2
  have L2 : blen (ra^[4] z) ≤ blen (ra^[3] z) + 1 := by rw [← e 3]; exact (blen_ra _ (pos 3)).2
  have L3 : blen (ra^[3] z) ≤ blen (ra^[2] z) + 1 := by rw [← e 2]; exact (blen_ra _ (pos 2)).2
  have L4 : blen (ra^[2] z) ≤ blen (ra^[1] z) + 1 := by rw [← e 1]; exact (blen_ra _ (pos 1)).2
  have L5 : blen (ra^[1] z) ≤ blen (ra^[0] z) + 1 := by rw [← e 0]; exact (blen_ra _ (pos 0)).2
  have q1 := exact_sound (ra^[4] z) (pos 4) (by omega)
  have q2 := exact_sound (ra^[3] z) (pos 3) (by omega)
  have q3 := exact_sound (ra^[2] z) (pos 2) (by omega)
  have q4 := exact_sound (ra^[1] z) (pos 1) (by omega)
  have q5 := exact_sound (ra^[0] z) (pos 0) (by omega)
  rw [e 4, h, hx] at q1
  rw [e 3] at q2; rw [e 2] at q3; rw [e 1] at q4; rw [e 0] at q5
  have m1 := mem_expandP (S := [10836]) (List.mem_singleton_self _) q1
  have m2 := mem_expandP m1 q2
  have m3 := mem_expandP m2 q3
  have m4 := mem_expandP m3 q4
  have m5 := mem_expandP m4 q5
  rw [tree1_dies] at m5; simp at m5

/-- **No ancestor at depth 6, every k.** -/
theorem no_depth6_all (k z : ℕ) : ra^[6] z ≠ val (S0 0 k) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · intro h; apply no_depth3_k0 (ra^[3] z)
      rw [← Function.iterate_add_apply]; exact h
    · intro h; apply no_depth5_k1 (ra^[1] z)
      rw [← Function.iterate_add_apply]; exact h
  · exact no_depth6 k hk z

/-- **Minimality under the one-step reading, every k.** -/
theorem minimality_one_step_all (k : ℕ) :
    ¬ ∃ m < val (S0 0 k), IsSeed1 m ∧ ∃ t, ra^[t] m = val (S0 0 k) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rintro ⟨m, hlt, ⟨s, hs, hm, h4⟩, t, ht⟩
    have hx8 := val_S0_mod k
    have h8 : 8 ∣ ra^[4] m := by
      rw [h4, show [1, 0, 1] ++ s ++ [0, 0, 0] = ([1, 0, 1] ++ s) ++ List.replicate 3 0 by simp,
        val_zeros]
      exact ⟨val ([1, 0, 1] ++ s), by ring⟩
    have hmform : m = val ([1, 0] ++ s) * 2 ^ 2 := by
      rw [hm, show [1, 0] ++ s ++ [0, 0] = ([1, 0] ++ s) ++ List.replicate 2 0 by simp, val_zeros]
    have hmpos : 0 < m := by
      have : 0 < val ([1, 0] ++ s) := by
        have h2 : val [1, 0] = 2 := by decide
        have h3 : 0 < 2 ^ s.length := by positivity
        rw [val_append, h2]; omega
      rw [hmform]; omega
    have hmeven : m % 2 = 0 := by rw [hmform]; omega
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp at ht; omega
    rcases Nat.lt_or_ge t 5 with h5 | h5
    · have key : ra^[4] m = ra^[4 - t] (ra^[t] m) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : t ≤ 4)]
      rw [key, ht] at h8
      interval_cases t
      · simp only [show 4 - 1 = 3 from rfl, Function.iterate_succ_apply',
          Function.iterate_zero_apply, ra_S0, ra_S1, ra_S2] at h8
        have := val_S3_mod k; omega
      · simp only [show 4 - 2 = 2 from rfl, Function.iterate_succ_apply',
          Function.iterate_zero_apply, ra_S0, ra_S1] at h8
        have := val_S2_mod k; omega
      · simp only [show 4 - 3 = 1 from rfl, Function.iterate_succ_apply',
          Function.iterate_zero_apply, ra_S0] at h8
        have := val_S1_mod k; omega
      · simp only [show 4 - 4 = 0 from rfl, Function.iterate_zero_apply] at h8
        omega
    rcases Nat.eq_or_lt_of_le h5 with h55 | h6
    · subst h55
      have := iter_parity m hmpos 5
      rw [ht] at this; omega
    · apply no_depth6_all k (ra^[t - 6] m)
      rw [← Function.iterate_add_apply, show 6 + (t - 6) = t by omega]; exact ht
  · exact minimality_one_step k hk

/-! ## The grammar conjecture: a counterexample to its substantive reading

Read substantively, "all terms derive from S → S_a → 10 T_a 00 → 10 T_a0 00" says a cycle seed fails
minimality only through the recursion `T_a → 1 T_a 0`, i.e. only as the 4-step image `101 s' 000` of a
smaller seed `10 s' 00`. This fails: `180 = 10110100₂ = ra²(84)` is a cycle seed reached from the smaller
seed `84`, but `180 ≡ 4 (mod 8)` is no 4-step image. (Read literally, with unspecified terminating strings,
the conjecture is vacuous: every `10 s 00` parses as `S_a → 10 T_a 00 → 10 T_a0 00` with `T_a0 = s`.) -/

lemma ra_S0j (j k : ℕ) : ra (val (S0 j k)) = val (S1 j k) := by
  rw [ra_val (S0_bits j k) (by simp [S0]), step0]
lemma ra_S1j (j k : ℕ) : ra (val (S1 j k)) = val (S2 j k) := by
  rw [ra_val (S1_bits j k) (by simp [S1]), step1]

/-- The 2-step iterates `S2 0 k` are themselves cycle seeds. -/
theorem S2_is_cycle_seed (k : ℕ) : IsCycleSeed (val (S2 0 k)) := by
  refine ⟨[1, 1] ++ rep k B2 ++ [0, 1], ?_, ?_, ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨⟨by decide, bits_rep B_bits.2.2.1⟩, by decide⟩
  · simp [S2]
  · intro j
    have h2 : ∀ x, ra^[2] x = ra (ra x) := fun x => rfl
    have hc : ra^[4 * j] (val (S2 0 k)) = val (S2 j k) := by
      have : val (S2 0 k) = ra^[2] (val (S0 0 k)) := by rw [h2, ra_S0j, ra_S1j]
      rw [this, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, cycle_iter,
        h2, ra_S0j, ra_S1j]
    have hz : List.replicate j 0 ++ [0, 0] = 0 :: 0 :: List.replicate j 0 := by
      rw [show (0 :: 0 :: List.replicate j 0) = List.replicate (j + 2) 0 from rfl, List.replicate_add]
      rfl
    rw [hc]
    simp [S2, List.append_assoc, hz]

theorem grammar_counterexample :
    IsCycleSeed 84 ∧ IsCycleSeed 180 ∧ 84 < 180 ∧ ra^[2] 84 = 180 ∧
      ¬ ∃ s' : List ℕ, 180 = val ([1, 0, 1] ++ s' ++ [0, 0, 0]) := by
  have h84 : val (S0 0 0) = 84 := by decide
  have h180 : val (S2 0 0) = 180 := by decide
  refine ⟨h84 ▸ grammar_seed_is_cycle_seed 0, h180 ▸ S2_is_cycle_seed 0, by norm_num, ?_, ?_⟩
  · rw [← h84, ← h180]; show ra (ra _) = _; rw [ra_S0j, ra_S1j]
  · rintro ⟨s', hs'⟩
    rw [show [1, 0, 1] ++ s' ++ [0, 0, 0] = ([1, 0, 1] ++ s') ++ List.replicate 3 0 by simp,
      val_zeros] at hs'
    omega

/-! ## The 2-step seeds are never minimal

The 2-step iterates `S2 0 k = 10 11 (0101011)^k 0100` are cycle seeds (`S2_is_cycle_seed`), but each is
reached in two steps from the smaller seed `x_k`, so none of them is an A306517 term, under either
reading of "seed". -/

lemma x_lt_S2 (k : ℕ) : val (S0 0 k) < val (S2 0 k) := by
  have h1 : val (S0 0 k) < val (S1 0 k) := by
    rw [← ra_S0j, ra_val (S0_bits 0 k) (by simp [S0])]
    have := ofDigits_pos_of_head (S := S0 0 k) (by simp [S0]); omega
  have h2 : val (S1 0 k) < val (S2 0 k) := by
    rw [← ra_S1j, ra_val (S1_bits 0 k) (by simp [S1])]
    have := ofDigits_pos_of_head (S := S1 0 k) (by simp [S1]); omega
  omega

/-- `x_k` is also a one-step seed. -/
theorem grammar_seed_is_seed1 (k : ℕ) : IsSeed1 (val (S0 0 k)) := by
  refine ⟨rep k B0 ++ [1, 0, 1], ?_, by simp [S0], ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨bits_rep B_bits.1, by decide⟩
  · rw [cycle]
    simp [S0, List.append_assoc]

/-- **No 2-step seed is minimal (cycle reading).** -/
theorem S2_not_minimal (k : ℕ) :
    ∃ m < val (S2 0 k), IsCycleSeed m ∧ ∃ t, ra^[t] m = val (S2 0 k) :=
  ⟨val (S0 0 k), x_lt_S2 k, grammar_seed_is_cycle_seed k, 2, by
    show ra (ra _) = _; rw [ra_S0j, ra_S1j]⟩

/-- **No 2-step seed is minimal (one-step reading).** -/
theorem S2_not_minimal_one_step (k : ℕ) :
    ∃ m < val (S2 0 k), IsSeed1 m ∧ ∃ t, ra^[t] m = val (S2 0 k) :=
  ⟨val (S0 0 k), x_lt_S2 k, grammar_seed_is_seed1 k, 2, by
    show ra (ra _) = _; rw [ra_S0j, ra_S1j]⟩

/-! ## No later iterate of a grammar seed is minimal

Every iterate `ra^[t] x_k` with `t ≥ 1` is reached from the smaller seed `x_k`, so none is an A306517
term (`iterate_not_minimal`, both readings). The iterates at steps `4j` and `4j + 2` (the strings
`S0 j k` and `S2 j k`) are genuine cycle seeds (`S0_seed`, `S2_seed`), so for the 4-step and 6-step
iterates this is a real exclusion (`four_step`, `six_step`). -/

lemma ra_gt (y : ℕ) (hy : 0 < y) : y < ra y := by
  have hd : Nat.digits 2 y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hy.ne'
  have h0 := Nat.getLast_digit_ne_zero 2 hy.ne'
  have h2 := Nat.digits_lt_base (b := 2) (m := y) (by norm_num) (List.getLast_mem hd)
  have hlast : (Nat.digits 2 y).getLast hd = 1 := by omega
  have hhead : (Nat.digits 2 y).reverse.head? = some 1 := by
    rw [List.head?_reverse, List.getLast?_eq_getLast hd, hlast]
  have := ofDigits_pos_of_head hhead
  unfold ra; omega

lemma iter_gt (y : ℕ) (hy : 0 < y) : ∀ t, 1 ≤ t → y < ra^[t] y := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · exact ra_gt y hy
    · have := ih htp; exact this.trans (ra_gt _ (by omega))

lemma x_pos (k : ℕ) : 0 < val (S0 0 k) := by have := val_S0_mod k; omega

/-- **No iterate `ra^[t] x_k` with `t ≥ 1` is an A306517 term** (both readings). -/
theorem iterate_not_minimal (k t : ℕ) (ht : 1 ≤ t) :
    ∃ m < ra^[t] (val (S0 0 k)), IsCycleSeed m ∧ IsSeed1 m ∧
      ∃ t', ra^[t'] m = ra^[t] (val (S0 0 k)) :=
  ⟨val (S0 0 k), iter_gt _ (x_pos k) t ht, grammar_seed_is_cycle_seed k, grammar_seed_is_seed1 k,
    t, rfl⟩

lemma cycle_from (j k : ℕ) : ∀ i, ra^[4 * i] (val (S0 j k)) = val (S0 (j + i) k)
  | 0 => rfl
  | i + 1 => by
    rw [show 4 * (i + 1) = 4 + 4 * i by ring, Function.iterate_add_apply, cycle_from j k i, cycle]
    rfl

lemma ones_split (i j : ℕ) : List.replicate (j + i) 1 = List.replicate i 1 ++ List.replicate j 1 := by
  rw [Nat.add_comm, List.replicate_add]

lemma zeros_comm (j : ℕ) : List.replicate j 0 ++ [0, 0] = 0 :: 0 :: List.replicate j 0 := by
  rw [show (0 :: 0 :: List.replicate j 0) = List.replicate (j + 2) 0 from rfl, List.replicate_add]
  rfl

lemma ones_swap (i j : ℕ) (L : List ℕ) :
    List.replicate j 1 ++ (List.replicate i 1 ++ L) = List.replicate i 1 ++ (List.replicate j 1 ++ L) := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, ← List.replicate_add, Nat.add_comm]

lemma zeros_comm2 (a b : ℕ) :
    List.replicate a 0 ++ (List.replicate b 0 ++ [0, 0]) = 0 :: 0 :: (List.replicate a 0 ++ List.replicate b 0) := by
  rw [← List.append_assoc, ← List.replicate_add, zeros_comm, List.replicate_add]

/-- The `4j`-step iterates `S0 j k` are cycle seeds. -/
theorem S0_seed (j k : ℕ) : IsCycleSeed (val (S0 j k)) := by
  refine ⟨List.replicate j 1 ++ rep k B0 ++ [1, 0, 1] ++ List.replicate j 0, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨⟨⟨bits_repl (by norm_num), bits_rep B_bits.1⟩, by decide⟩, bits_repl (by norm_num)⟩
  · simp [S0, List.append_assoc]
  · intro i
    rw [cycle_from]
    simp only [S0, List.replicate_add, List.append_assoc]
    rw [ones_swap]

/-- The `(4j+2)`-step iterates `S2 j k` are cycle seeds. -/
theorem S2_seed (j k : ℕ) : IsCycleSeed (val (S2 j k)) := by
  refine ⟨List.replicate j 1 ++ [1, 1] ++ rep k B2 ++ [0, 1] ++ List.replicate j 0, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨bits_repl (by norm_num), by decide⟩, bits_rep B_bits.2.2.1⟩, by decide⟩,
      bits_repl (by norm_num)⟩
  · simp [S2, List.append_assoc, zeros_comm]
  · intro i
    have h2 : ∀ x, ra^[2] x = ra (ra x) := fun x => rfl
    have hc : ra^[4 * i] (val (S2 j k)) = val (S2 (j + i) k) := by
      have : val (S2 j k) = ra^[2] (val (S0 j k)) := by rw [h2, ra_S0j, ra_S1j]
      rw [this, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, cycle_from,
        h2, ra_S0j, ra_S1j]
    rw [hc]
    simp only [S2, ones_split, List.replicate_add, List.append_assoc, List.cons_append,
      List.nil_append, zeros_comm2]
    rw [ones_swap]

/-- **The 4-step iterate** `10 1 (1010010)^k 101 0 00` is a cycle seed but not an A306517 term. -/
theorem four_step (k : ℕ) : ra^[4] (val (S0 0 k)) = val (S0 1 k) ∧ IsCycleSeed (val (S0 1 k)) ∧
    ∃ m < val (S0 1 k), IsCycleSeed m ∧ IsSeed1 m ∧ ∃ t, ra^[t] m = val (S0 1 k) := by
  have e : ra^[4] (val (S0 0 k)) = val (S0 1 k) := cycle 0 k
  refine ⟨e, S0_seed 1 k, ?_⟩
  rw [← e]; exact iterate_not_minimal k 4 (by norm_num)

/-- **The 6-step iterate** `10 1 11 (0101011)^k 0100 0` is a cycle seed but not an A306517 term. -/
theorem six_step (k : ℕ) : ra^[6] (val (S0 0 k)) = val (S2 1 k) ∧ IsCycleSeed (val (S2 1 k)) ∧
    ∃ m < val (S2 1 k), IsCycleSeed m ∧ IsSeed1 m ∧ ∃ t, ra^[t] m = val (S2 1 k) := by
  have e : ra^[6] (val (S0 0 k)) = val (S2 1 k) := by
    rw [show 6 = 2 + 4 by rfl, Function.iterate_add_apply, cycle 0 k]
    show ra (ra _) = _; rw [ra_S0j, ra_S1j]
  refine ⟨e, S2_seed 1 k, ?_⟩
  rw [← e]; exact iterate_not_minimal k 6 (by norm_num)

end BBJumps.A306517
