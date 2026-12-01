import Mathlib

/-!
# Cohn's irreducibility criterion (bases `b ≥ 3`)

Part of BBJumps (Binary Equation Paths + baseNJumper). If a prime `p` is written in base `b ≥ 3`,
the polynomial whose coefficients are its digits is irreducible over `ℤ`. Its value at `N` is the
baseNJumper jump `reinterpret b N p`, so a prime is never the image of a product of digit polynomials
under a jump back to its own base.

Proof (M. Ram Murty, *Prime numbers and irreducible polynomials*, Amer. Math. Monthly 2002):
every complex root `α` has `Re α < 0` or `|α| < b - 1`, so `|b - α| > 1`; a nonconstant factor `g`
then has `|g(b)| = |lc g| ∏ |b - α| > 1`, which a factorisation of the prime `p = g(b) h(b)` forbids.
-/

open Polynomial Finset

namespace BBJumps.Cohn

/-- `|c z + d| ≥ |z|` when `c ≥ 1`, `d ≥ 0` and `Re z ≥ 0`. -/
lemma norm_lin_ge (c d : ℝ) (z : ℂ) (hc : 1 ≤ c) (hd : 0 ≤ d) (hz : 0 ≤ z.re) :
    ‖z‖ ≤ ‖(c : ℂ) * z + d‖ := by
  have h1 : ‖z‖ ^ 2 ≤ ‖(c : ℂ) * z + d‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
    have h1 : z.re ≤ c * z.re + d := by nlinarith
    nlinarith [mul_self_le_mul_self hz h1, mul_nonneg (by nlinarith : 0 ≤ c * c - 1) (mul_self_nonneg z.im)]
  nlinarith [norm_nonneg z, norm_nonneg ((c : ℂ) * z + d)]

/-- **Root bound.** A polynomial with coefficients in `[0, H]`, leading coefficient at least `1`
and degree at least `1` has no root `z` with `Re z ≥ 0` and `|z| ≥ max H 2`. -/
lemma sum_ne_zero (c : ℕ → ℤ) (m : ℕ) (H : ℝ) (z : ℂ)
    (hc : ∀ i, 0 ≤ c i ∧ (c i : ℝ) ≤ H) (htop : 1 ≤ c (m + 1))
    (hz : 0 ≤ z.re) (hH : H ≤ ‖z‖) (h2 : 2 ≤ ‖z‖) :
    ∑ i ∈ range (m + 2), (c i : ℂ) * z ^ i ≠ 0 := by
  set r := ‖z‖
  rw [sum_range_succ, sum_range_succ]
  set T := ∑ i ∈ range m, (c i : ℂ) * z ^ i
  have top : r ^ (m + 1) ≤ ‖(c m : ℂ) * z ^ m + (c (m + 1) : ℂ) * z ^ (m + 1)‖ := by
    have e : (c m : ℂ) * z ^ m + (c (m + 1) : ℂ) * z ^ (m + 1)
        = z ^ m * (((c (m + 1) : ℝ) : ℂ) * z + ((c m : ℝ) : ℂ)) := by
      push_cast; ring
    rw [e, norm_mul, norm_pow, pow_succ]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
    exact norm_lin_ge _ _ z (by exact_mod_cast htop) (by exact_mod_cast (hc m).1) hz
  have tail : ‖T‖ ≤ H * ∑ i ∈ range m, r ^ i := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (hc i).1)]
    exact mul_le_mul_of_nonneg_right (hc i).2 (pow_nonneg (norm_nonneg _) _)
  have geom : ∑ i ∈ range m, r ^ i ≤ r ^ m - 1 := by
    have g := geom_sum_mul r m
    have nn : 0 ≤ ∑ i ∈ range m, r ^ i := sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _
    nlinarith
  have Hnn : 0 ≤ H := le_trans (by exact_mod_cast (hc 0).1) (hc 0).2
  have small : ‖T‖ < r ^ (m + 1) := by
    calc ‖T‖ ≤ H * ∑ i ∈ range m, r ^ i := tail
      _ ≤ r * (r ^ m - 1) := mul_le_mul hH geom (sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
          (norm_nonneg _)
      _ < r ^ (m + 1) := by rw [pow_succ]; nlinarith
  intro h
  have : (c m : ℂ) * z ^ m + (c (m + 1) : ℂ) * z ^ (m + 1) = -T := by
    linear_combination h
  rw [this, norm_neg] at top
  linarith

/-- Norm of a multiset product. -/
lemma norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [norm_mul, ih]

lemma one_lt_prod (s : Multiset ℝ) (h : ∀ x ∈ s, 1 < x) (hs : s ≠ 0) : 1 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    by_cases h0 : s = 0
    · subst h0; simpa using ha
    · have := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) h0
      nlinarith

/-- The digit hypotheses on `f`. -/
structure Digits (f : ℤ[X]) (b : ℕ) : Prop where
  nonneg : ∀ i, 0 ≤ f.coeff i
  le : ∀ i, f.coeff i ≤ b - 1

lemma aeval_ne_zero {f : ℤ[X]} {b : ℕ} (hb : 3 ≤ b) (hf : Digits f b) (hd : 1 ≤ f.natDegree)
    (z : ℂ) (hz : 0 ≤ z.re) (hr : (b : ℝ) - 1 ≤ ‖z‖) : aeval z f ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, f.natDegree = m + 1 := ⟨f.natDegree - 1, by omega⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  rw [aeval_eq_sum_range, hm]
  simp only [zsmul_eq_mul]
  apply sum_ne_zero f.coeff m ((b : ℝ) - 1) z
  · intro i
    refine ⟨hf.nonneg i, ?_⟩
    have := hf.le i
    have : (f.coeff i : ℝ) ≤ ((b - 1 : ℤ) : ℝ) := by exact_mod_cast this
    simpa using this
  · have h1 := hf.nonneg (m + 1)
    have h2 : f.coeff (m + 1) ≠ 0 := by
      rw [← hm]; exact mt leadingCoeff_eq_zero.mp hf0
    omega
  · exact hz
  · exact hr
  · have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith

/-- Every root `α` of the digit polynomial is at distance more than `1` from `b`. -/
lemma dist_gt_one {f : ℤ[X]} {b : ℕ} (hb : 3 ≤ b) (hf : Digits f b) (hd : 1 ≤ f.natDegree)
    (α : ℂ) (hα : aeval α f = 0) : 1 < ‖(b : ℂ) - α‖ := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  by_cases hre : 0 ≤ α.re
  · have hr : ‖α‖ < (b : ℝ) - 1 := by
      by_contra h
      exact aeval_ne_zero hb hf hd α hre (not_lt.mp h) hα
    have := norm_sub_norm_le ((b : ℂ)) α
    rw [Complex.norm_natCast] at this
    linarith
  · have := Complex.re_le_norm ((b : ℂ) - α)
    simp only [Complex.sub_re, Complex.natCast_re] at this
    linarith

/-- A nonconstant factor `g` of the digit polynomial has `|g(b)| > 1`. -/
lemma factor_eval {f g : ℤ[X]} {b : ℕ} (hb : 3 ≤ b) (hf : Digits f b) (hd : 1 ≤ f.natDegree)
    (hg : g ∣ f) (hgd : 1 ≤ g.natDegree) : 1 < (g.eval (b : ℤ)).natAbs := by
  obtain ⟨h, rfl⟩ := hg
  set G := g.map (Int.castRingHom ℂ)
  have inj : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
  have hGd : G.natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have hG0 : G ≠ 0 := by intro h0; rw [h0] at hGd; simp at hGd; omega
  have fact := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G) IsAlgClosed.card_roots_eq_natDegree
  have ev : ((g.eval (b : ℤ) : ℤ) : ℂ) = G.eval (b : ℂ) := by
    simp only [G, eval_map]
    rw [show ((b : ℂ)) = Int.castRingHom ℂ (b : ℤ) by simp, eval₂_hom]
    rfl
  have roots_far : ∀ α ∈ G.roots, 1 < ‖(b : ℂ) - α‖ := by
    intro α hα
    apply dist_gt_one hb hf hd
    have : G.eval α = 0 := (mem_roots hG0).mp hα
    rw [map_mul, aeval_def, eval₂_eq_eval_map, show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from rfl]
    change G.eval α * _ = 0
    rw [this, zero_mul]
  have lc_ge : 1 ≤ ‖G.leadingCoeff‖ := by
    have : G.leadingCoeff = ((g.leadingCoeff : ℤ) : ℂ) := by
      simp only [G, leadingCoeff_map_of_injective inj]; rfl
    rw [this, Complex.norm_intCast]
    have hg0 : g.leadingCoeff ≠ 0 := by
      intro h0; rw [leadingCoeff_eq_zero] at h0; subst h0; simp at hgd
    exact_mod_cast Int.one_le_abs hg0
  have big : 1 < ‖G.eval (b : ℂ)‖ := by
    rw [← fact, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, norm_mul, norm_prod,
      Multiset.map_map]
    have hne : G.roots ≠ 0 := by
      intro h0
      have := IsAlgClosed.card_roots_eq_natDegree (p := G)
      rw [h0] at this; simp at this; omega
    have p1 : 1 < ((G.roots.map ((fun x => ‖x‖) ∘ (eval (b : ℂ)) ∘ (fun a => X - C a)))).prod := by
      apply one_lt_prod
      · intro x hx
        obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
        simpa using roots_far α hα
      · simpa using hne
    nlinarith
  rw [← ev, Complex.norm_intCast, Int.cast_abs.symm.trans rfl] at big
  have : (1 : ℤ) < |g.eval (b : ℤ)| := by exact_mod_cast big
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

lemma eval_ge {f : ℤ[X]} {b : ℕ} (hf : Digits f b) (hd : 1 ≤ f.natDegree) (hb : 1 ≤ b) :
    (b : ℤ) ≤ f.eval (b : ℤ) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have lc : 1 ≤ f.leadingCoeff := by
    have := hf.nonneg f.natDegree
    have : f.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hf0
    unfold leadingCoeff at *; omega
  rw [eval_eq_sum_range]
  have single := single_le_sum (f := fun i => f.coeff i * (b : ℤ) ^ i)
    (fun i _ => mul_nonneg (hf.nonneg i) (pow_nonneg (by omega) i))
    (self_mem_range_succ f.natDegree)
  have pw : (b : ℤ) ≤ (b : ℤ) ^ f.natDegree := by
    calc (b : ℤ) = (b : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hb) hd
  have : (b : ℤ) ^ f.natDegree ≤ f.leadingCoeff * (b : ℤ) ^ f.natDegree :=
    le_mul_of_one_le_left (pow_nonneg (by omega) _) lc
  unfold leadingCoeff at this
  beta_reduce at single
  linarith

/-- **Cohn's criterion, polynomial form** (bases `b ≥ 3`). -/
theorem irreducible_of_eval_prime {f : ℤ[X]} {b p : ℕ} (hb : 3 ≤ b) (hf : Digits f b)
    (hd : 1 ≤ f.natDegree) (hp : p.Prime) (he : f.eval (b : ℤ) = p) : Irreducible f := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have pge : (b : ℤ) ≤ p := he ▸ eval_ge hf hd (by omega)
  have lc_pos : 0 < f.leadingCoeff := by
    have := hf.nonneg f.natDegree
    have : f.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hf0
    unfold leadingCoeff at *; omega
  have lc_le : f.leadingCoeff ≤ b - 1 := hf.le _
  -- a constant factor is a unit
  have const {g h : ℤ[X]} (fac : f = g * h) (hg : g.natDegree = 0) : IsUnit g := by
    rw [eq_C_of_natDegree_eq_zero hg] at fac ⊢
    set c := g.coeff 0
    apply isUnit_C.mpr
    have dp : c ∣ (p : ℤ) := ⟨h.eval (b : ℤ), by rw [← he, fac, eval_mul, eval_C]⟩
    have dl : c ∣ f.leadingCoeff := by
      refine ⟨h.coeff f.natDegree, ?_⟩
      unfold leadingCoeff; rw [fac, coeff_C_mul]
    have n1 := Int.natAbs_dvd_natAbs.mpr dp
    simp only [Int.natAbs_natCast] at n1
    rcases hp.eq_one_or_self_of_dvd _ n1 with h1 | h1
    · exact Int.isUnit_iff_natAbs_eq.mpr h1
    · have := Int.natAbs_le_of_dvd_ne_zero dl lc_pos.ne'
      omega
  refine ⟨fun hu => ?_, fun g h fac => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · by_cases hg : g.natDegree = 0
    · exact Or.inl (const fac hg)
    by_cases hh : h.natDegree = 0
    · exact Or.inr (const (fac.trans (mul_comm g h)) hh)
    exfalso
    have g1 := factor_eval hb hf hd ⟨h, fac⟩ (by omega)
    have h1 := factor_eval hb hf hd ⟨g, fac.trans (mul_comm g h)⟩ (by omega)
    have prod : (g.eval (b : ℤ)).natAbs * (h.eval (b : ℤ)).natAbs = p := by
      rw [← Int.natAbs_mul, ← eval_mul, ← fac, he, Int.natAbs_natCast]
    rw [← prod] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨-, e⟩ | ⟨-, e⟩ <;> omega

/-! ## The digit polynomial and baseNJumper -/

/-- The base-`b` digit polynomial of `n`: `∑ dᵢ Xⁱ` where `n = ∑ dᵢ bⁱ`. -/
noncomputable def digitPoly (b n : ℕ) : ℤ[X] := Nat.ofDigits (X : ℤ[X]) (Nat.digits b n)

lemma eval_ofDigits (N : ℤ) : ∀ L : List ℕ, (Nat.ofDigits (X : ℤ[X]) L).eval N = Nat.ofDigits N L
  | [] => by show (0 : ℤ[X]).eval N = 0; simp
  | h :: t => by
    show ((h : ℤ[X]) + X * Nat.ofDigits X t).eval N = (h : ℤ) + N * Nat.ofDigits N t
    rw [eval_add, eval_mul, eval_X, eval_natCast, eval_ofDigits N t]

/-- **Jumps are evaluations**: the digit polynomial of `n` evaluated at `N` is baseNJumper's
`reinterpret b N n = ofDigits N (digits b n)`. -/
theorem digitPoly_eval (b N n : ℕ) :
    (digitPoly b n).eval (N : ℤ) = ((Nat.ofDigits N (Nat.digits b n) : ℕ) : ℤ) := by
  rw [digitPoly, eval_ofDigits, Nat.coe_ofDigits]

lemma coeff_ofDigits (H : ℕ) : ∀ L : List ℕ, (∀ d ∈ L, d ≤ H) →
    ∀ i, 0 ≤ (Nat.ofDigits (X : ℤ[X]) L).coeff i ∧ (Nat.ofDigits (X : ℤ[X]) L).coeff i ≤ H
  | [], _, i => by show 0 ≤ (0 : ℤ[X]).coeff i ∧ (0 : ℤ[X]).coeff i ≤ H; simp
  | h :: t, hL, i => by
    have ht := coeff_ofDigits H t (fun d hd => hL d (List.mem_cons_of_mem _ hd))
    have hh : h ≤ H := hL h List.mem_cons_self
    have e : Nat.ofDigits (X : ℤ[X]) (h :: t) = (h : ℤ[X]) + X * Nat.ofDigits X t := rfl
    rw [e, coeff_add, coeff_natCast_ite]
    rcases i with _ | i
    · rw [coeff_X_mul_zero]; simp; omega
    · rw [coeff_X_mul]; simpa using ht i

/-- **Cohn's irreducibility criterion** (bases `b ≥ 3`): the base-`b` digit polynomial of a prime
`p ≥ b` is irreducible over `ℤ`. -/
theorem cohn {b p : ℕ} (hb : 3 ≤ b) (hp : p.Prime) (hbp : b ≤ p) : Irreducible (digitPoly b p) := by
  have dig : Digits (digitPoly b p) b := by
    have := coeff_ofDigits (b - 1) (Nat.digits b p)
      (fun d hd => Nat.le_sub_one_of_lt (Nat.digits_lt_base (by omega) hd))
    exact ⟨fun i => (this i).1, fun i => by have := (this i).2; push_cast [show 1 ≤ b by omega] at this; exact this⟩
  have he : (digitPoly b p).eval (b : ℤ) = p := by
    rw [digitPoly_eval, Nat.ofDigits_digits]
  refine irreducible_of_eval_prime hb dig ?_ hp he
  by_contra h0
  push_neg at h0
  have e := eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h0)
  have : (digitPoly b p).eval (b : ℤ) ≤ b - 1 := by rw [e, eval_C]; exact dig.le 0
  omega

/-! ## Base 2 (Brillhart–Filaseta–Odlyzko)

For digits `0, 1` the roots can lie near `2`, so instead every root has `Re α < 3/2`, which is
`|2 - α| > |1 - α|`; then `|g(2)| > |g(1)| ≥ 1` for every nonconstant factor `g`. -/

/-- The top three terms: `|z² + a z + c| ≥ (17/18) |z|²` for `a ≥ 0`, `0 ≤ c ≤ 1`, `Re z ≥ 3/2`. -/
lemma quad (a c : ℝ) (z : ℂ) (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hz : 3 / 2 ≤ z.re) :
    17 / 18 * ‖z‖ ^ 2 ≤ ‖z ^ 2 + (a : ℂ) * z + (c : ℂ)‖ := by
  set P := z ^ 2 + (a : ℂ) * z + (c : ℂ)
  have hre : (P * (starRingEnd ℂ z) ^ 2).re =
      (z.re ^ 2 + z.im ^ 2) ^ 2 + a * (z.re ^ 2 + z.im ^ 2) * z.re + c * (z.re ^ 2 - z.im ^ 2) := by
    simp only [P, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hle : (P * (starRingEnd ℂ z) ^ 2).re ≤ ‖P‖ * ‖z‖ ^ 2 := by
    have := Complex.re_le_norm (P * (starRingEnd ℂ z) ^ 2)
    rwa [norm_mul, norm_pow, Complex.norm_conj] at this
  have hN : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hre, hN] at hle
  rw [hN]
  set x := z.re
  set y := z.im
  have key : 0 ≤ (x ^ 2 + y ^ 2) ^ 2 / 18 + a * (x ^ 2 + y ^ 2) * x + c * (x ^ 2 - y ^ 2) := by
    have h1 : 0 ≤ a * (x ^ 2 + y ^ 2) * x :=
      mul_nonneg (mul_nonneg ha (by positivity)) (by linarith)
    rcases le_total 0 (x ^ 2 - y ^ 2) with h | h
    · nlinarith [mul_nonneg hc0 h, sq_nonneg (x ^ 2 + y ^ 2)]
    · have h2 : x ^ 2 - y ^ 2 ≤ c * (x ^ 2 - y ^ 2) := by nlinarith
      nlinarith [sq_nonneg (x ^ 2 + y ^ 2 - 9)]
  have Npos : 0 < x ^ 2 + y ^ 2 := by nlinarith
  by_contra hcon
  push_neg at hcon
  nlinarith [mul_lt_mul_of_pos_right hcon Npos]

/-- **Root bound in base 2**: a `0/1` polynomial of degree `m + 2` with leading coefficient `1` has no
root with `Re z ≥ 3/2`. -/
lemma two_sum_ne_zero (c : ℕ → ℤ) (m : ℕ) (z : ℂ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (htop : c (m + 2) = 1) (hz : 3 / 2 ≤ z.re) :
    ∑ i ∈ range (m + 3), (c i : ℂ) * z ^ i ≠ 0 := by
  have hr : 3 / 2 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  set r := ‖z‖
  rw [sum_range_succ, sum_range_succ, sum_range_succ]
  set T := ∑ i ∈ range m, (c i : ℂ) * z ^ i
  have top : 17 / 18 * r ^ (m + 2) ≤
      ‖(c m : ℂ) * z ^ m + (c (m + 1) : ℂ) * z ^ (m + 1) + (c (m + 2) : ℂ) * z ^ (m + 2)‖ := by
    have e : (c m : ℂ) * z ^ m + (c (m + 1) : ℂ) * z ^ (m + 1) + (c (m + 2) : ℂ) * z ^ (m + 2)
        = z ^ m * (z ^ 2 + ((c (m + 1) : ℝ) : ℂ) * z + ((c m : ℝ) : ℂ)) := by
      rw [htop]; push_cast; ring
    rw [e, norm_mul, norm_pow]
    have q := quad (c (m + 1)) (c m) z (by exact_mod_cast (hc _).1) (by exact_mod_cast (hc _).1)
      (by exact_mod_cast (hc _).2) hz
    calc 17 / 18 * r ^ (m + 2) = r ^ m * (17 / 18 * r ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left q (pow_nonneg (norm_nonneg _) _)
  have tail : ‖T‖ ≤ ∑ i ∈ range m, r ^ i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (hc i).1)]
    have : ((c i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (hc i).2
    nlinarith [pow_nonneg (norm_nonneg z) i]
  have geom := geom_sum_mul r m
  have k : 18 ≤ 17 * r ^ 2 * (r - 1) := by nlinarith
  have pm : 0 < r ^ m := pow_pos (by linarith) m
  have small : ‖T‖ < 17 / 18 * r ^ (m + 2) := by
    have h3 : (∑ i ∈ range m, r ^ i) * (r - 1) < 17 / 18 * r ^ (m + 2) * (r - 1) := by
      rw [geom, show r ^ (m + 2) = r ^ m * r ^ 2 by ring]
      nlinarith [mul_le_mul_of_nonneg_left k pm.le]
    have := lt_of_mul_lt_mul_right h3 (by linarith : (0 : ℝ) ≤ r - 1)
    linarith
  intro h
  have : (c m : ℂ) * z ^ m + (c (m + 1) : ℂ) * z ^ (m + 1) + (c (m + 2) : ℂ) * z ^ (m + 2) = -T := by
    linear_combination h
  rw [this, norm_neg] at top
  linarith

lemma lc_eq_one {f : ℤ[X]} (hf : Digits f 2) (hf0 : f ≠ 0) : f.leadingCoeff = 1 := by
  have h1 := hf.nonneg f.natDegree
  have h2 := hf.le f.natDegree
  have h3 : f.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hf0
  unfold leadingCoeff at *
  push_cast at h2
  omega

/-- Every root of a `0/1` polynomial has real part below `3/2`. -/
lemma re_lt_of_root {f : ℤ[X]} (hf : Digits f 2) (hd : 1 ≤ f.natDegree) (α : ℂ)
    (hα : aeval α f = 0) : α.re < 3 / 2 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have lc := lc_eq_one hf hf0
  unfold leadingCoeff at lc
  by_contra hre
  push_neg at hre
  rw [aeval_eq_sum_range] at hα
  simp only [zsmul_eq_mul] at hα
  rcases Nat.lt_or_ge f.natDegree 2 with h1 | h2
  · have e : f.natDegree = 1 := by omega
    rw [e] at hα lc
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one, lc,
      Int.cast_one, one_mul] at hα
    have := congrArg Complex.re hα
    simp only [Complex.add_re, Complex.intCast_re, Complex.zero_re] at this
    have : (0 : ℝ) ≤ f.coeff 0 := by exact_mod_cast hf.nonneg 0
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, f.natDegree = m + 2 := ⟨f.natDegree - 2, by omega⟩
    rw [hm] at hα lc
    exact two_sum_ne_zero f.coeff m α
      (fun i => ⟨hf.nonneg i, by have := hf.le i; push_cast at this; exact this⟩) lc hre hα

lemma prod_lt (s : Multiset ℂ) (u v : ℂ → ℝ) (h : ∀ α ∈ s, 0 ≤ u α ∧ u α < v α) :
    (s.map u).prod ≤ (s.map v).prod ∧ 0 ≤ (s.map u).prod ∧ 0 < (s.map v).prod ∧
      (s ≠ 0 → (s.map u).prod < (s.map v).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨l, n, pv, -⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    obtain ⟨ua, uv⟩ := h a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨by nlinarith, by positivity, by nlinarith, fun _ => by nlinarith⟩

lemma one_le_eval_one {f : ℤ[X]} (hf : Digits f 2) (hf0 : f ≠ 0) : 1 ≤ f.eval 1 := by
  have lc := lc_eq_one hf hf0
  unfold leadingCoeff at lc
  rw [eval_eq_sum_range]
  have := single_le_sum (f := fun i => f.coeff i * (1 : ℤ) ^ i)
    (fun i _ => by simpa using hf.nonneg i) (self_mem_range_succ f.natDegree)
  beta_reduce at this
  rw [lc, one_pow, mul_one] at this
  exact this

/-- A nonconstant factor `g` of a `0/1` polynomial has `|g(2)| > 1`. -/
lemma factor_eval_two {f g : ℤ[X]} (hf : Digits f 2) (hd : 1 ≤ f.natDegree)
    (hg : g ∣ f) (hgd : 1 ≤ g.natDegree) : 1 < (g.eval 2).natAbs := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨h, rfl⟩ := hg
  set G := g.map (Int.castRingHom ℂ)
  have inj : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
  have hGd : G.natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have hG0 : G ≠ 0 := by intro h0; rw [h0] at hGd; simp at hGd; omega
  have fact := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G) IsAlgClosed.card_roots_eq_natDegree
  have ev (k : ℤ) : ((g.eval k : ℤ) : ℂ) = G.eval (k : ℂ) := by
    simp only [G, eval_map]
    rw [show ((k : ℂ)) = Int.castRingHom ℂ k by simp, eval₂_hom]
    rfl
  have near : ∀ α ∈ G.roots, 0 ≤ ‖(1 : ℂ) - α‖ ∧ ‖(1 : ℂ) - α‖ < ‖(2 : ℂ) - α‖ := by
    intro α hα
    have hr : α.re < 3 / 2 := by
      apply re_lt_of_root hf hd
      have : G.eval α = 0 := (mem_roots hG0).mp hα
      rw [map_mul, aeval_def, eval₂_eq_eval_map, show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from rfl]
      change G.eval α * _ = 0
      rw [this, zero_mul]
    refine ⟨norm_nonneg _, ?_⟩
    have sq : ‖(1 : ℂ) - α‖ ^ 2 < ‖(2 : ℂ) - α‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      norm_num
      nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) - α), norm_nonneg ((2 : ℂ) - α)]
  have eval_at (w : ℂ) : ‖G.eval w‖ = ‖G.leadingCoeff‖ * (G.roots.map fun α => ‖w - α‖).prod := by
    conv_lhs => rw [← fact]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, norm_mul, norm_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro α _
    simp
  have hne : G.roots ≠ 0 := by
    intro h0
    have := IsAlgClosed.card_roots_eq_natDegree (p := G)
    rw [h0] at this; simp at this; omega
  have hg0 : g.leadingCoeff ≠ 0 := by
    intro h0; rw [leadingCoeff_eq_zero] at h0; subst h0; simp at hgd
  have lcpos : 0 < ‖G.leadingCoeff‖ := by
    have : G.leadingCoeff = ((g.leadingCoeff : ℤ) : ℂ) := by
      simp only [G, leadingCoeff_map_of_injective inj]; rfl
    rw [this, Complex.norm_intCast]
    exact_mod_cast abs_pos.mpr hg0
  obtain ⟨-, -, -, strict⟩ := prod_lt G.roots _ _ near
  have g1 : g.eval 1 ≠ 0 := by
    intro h0
    have := one_le_eval_one hf hf0
    rw [eval_mul, h0, zero_mul] at this
    omega
  have one_le : (1 : ℝ) ≤ ‖G.eval (1 : ℂ)‖ := by
    have := ev 1
    push_cast at this
    rw [← this, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs g1
  have big : 1 < ‖G.eval (2 : ℂ)‖ := by
    rw [eval_at] at one_le ⊢
    nlinarith [strict hne]
  have := ev 2
  push_cast at this
  rw [← this, Complex.norm_intCast] at big
  have : (1 : ℤ) < |g.eval 2| := by exact_mod_cast big
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

/-- **Cohn's criterion in base 2, polynomial form** (Brillhart–Filaseta–Odlyzko): a `0/1`
polynomial whose value at `2` is prime is irreducible. -/
theorem irreducible_of_eval_prime_two {f : ℤ[X]} {p : ℕ} (hf : Digits f 2) (hp : p.Prime)
    (he : f.eval 2 = p) : Irreducible f := by
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    push_neg at h0
    have e := eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h0)
    have h1 : f.eval 2 ≤ 1 := by
      rw [e, eval_C]; have := hf.le 0; push_cast at this; exact this
    have := hp.two_le
    omega
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have lc := lc_eq_one hf hf0
  have const {g h : ℤ[X]} (fac : f = g * h) (hg : g.natDegree = 0) : IsUnit g := by
    rw [eq_C_of_natDegree_eq_zero hg] at fac ⊢
    apply isUnit_C.mpr
    apply isUnit_of_dvd_one
    refine ⟨h.coeff f.natDegree, ?_⟩
    rw [← lc]; unfold leadingCoeff; rw [fac, coeff_C_mul]
  refine ⟨fun hu => ?_, fun g h fac => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · by_cases hg : g.natDegree = 0
    · exact Or.inl (const fac hg)
    by_cases hh : h.natDegree = 0
    · exact Or.inr (const (fac.trans (mul_comm g h)) hh)
    exfalso
    have g1 := factor_eval_two hf hd ⟨h, fac⟩ (by omega)
    have h1 := factor_eval_two hf hd ⟨g, fac.trans (mul_comm g h)⟩ (by omega)
    have prod : (g.eval 2).natAbs * (h.eval 2).natAbs = p := by
      rw [← Int.natAbs_mul, ← eval_mul, ← fac, he, Int.natAbs_natCast]
    rw [← prod] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨-, e⟩ | ⟨-, e⟩ <;> omega

/-- **Cohn's criterion in base 2**: the binary digit polynomial of a prime is irreducible. -/
theorem cohn_two {p : ℕ} (hp : p.Prime) : Irreducible (digitPoly 2 p) := by
  have dig : Digits (digitPoly 2 p) 2 := by
    have := coeff_ofDigits 1 (Nat.digits 2 p)
      (fun d hd => Nat.le_sub_one_of_lt (Nat.digits_lt_base (by omega) hd))
    exact ⟨fun i => (this i).1, fun i => by
      have := (this i).2; unfold digitPoly; push_cast at this ⊢; linarith⟩
  have he : (digitPoly 2 p).eval 2 = p := by
    have := digitPoly_eval 2 2 p
    rw [Nat.ofDigits_digits] at this
    exact_mod_cast this
  exact irreducible_of_eval_prime_two dig hp he

/-- **Cohn's criterion, every base**: for `b ≥ 2` and a prime `p ≥ b`, the base-`b` digit
polynomial of `p` is irreducible over `ℤ`. -/
theorem cohn_all {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hbp : b ≤ p) :
    Irreducible (digitPoly b p) := by
  rcases Nat.eq_or_lt_of_le hb with rfl | h3
  · exact cohn_two hp
  · exact cohn (by omega) hp hbp

end BBJumps.Cohn
