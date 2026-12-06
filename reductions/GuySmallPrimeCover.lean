import GuySquarefreeMultiplier
import GuyFourPerfect

/-!
# Small prime divisors of multiperfect numbers with squarefree odd part

For `n = 2^a * m` with `m` odd and squarefree, a multiplier of at least four forces
`3 ∣ m`. At multiplier three, at least one of 3, 5 and 7 divides `m`, and if 3 is
absent then `a` is even. The estimates allow arbitrary `a` and arbitrarily many
prime divisors of `m`.

Cohen and Sorli's case 9 in *On odd perfect numbers and even 3-perfect numbers*
studies the triperfect case coprime to 105 for `a ≤ 718`. Broughan and Zhou's
divisibility conjecture in §5 of *Divisibility by 3 of Even Multiperfect Numbers
of Abundancy 3 and 4* includes even four-perfect numbers with repeated odd primes.
The four-perfect results below assume squarefreeness of the odd part.
-/

open Finset OMA.GuyH2
open scoped ArithmeticFunction.sigma

namespace OMA.GuySmallPrimeCover

local notation "F" => multiplierWeight

private lemma weight_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) : F p = p - 1 := by
  obtain ⟨i, hi⟩ := ho
  exact (multiplierWeight_prime hp).trans (if_neg (by omega))

private lemma three_mul_weight_le {n : ℕ} (h : 3 ∣ n) : 3 * F n ≤ 2 * n := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, show F 3 = 2 by decide +kernel]
  have := (multiplierWeight_bounds c).1
  omega

private noncomputable def ratio (p : ℕ) : ℝ := (F (p + 1) : ℝ) / F p

private lemma ratio_nonneg (p : ℕ) : 0 ≤ ratio p := by unfold ratio; positivity

-- Any odd prime factor of p+1 has cofactor at least two. Its loss absorbs
-- the entire difference between p+1 and the denominator F(p) = p-1.
private lemma ratio_le_one {p r : ℕ} (hp : p.Prime) (ho : Odd p) (hr : r.Prime)
    (hro : Odd r) (hd : r ∣ p + 1) : ratio p ≤ 1 := by
  obtain ⟨c, he⟩ := hd
  have hc : 2 ≤ c := by
    by_contra! h
    interval_cases c
    · simp at he
    · rw [mul_one] at he
      obtain ⟨i, hi⟩ := ho
      obtain ⟨j, hj⟩ := hro
      omega
  have hw : F (p + 1) ≤ p - 1 := calc
    _ = (r - 1) * F c := by rw [he, map_mul, weight_odd_prime hr hro]
    _ ≤ (r - 1) * c := Nat.mul_le_mul_left _ (multiplierWeight_bounds c).1
    _ ≤ p - 1 := by rw [Nat.sub_mul, one_mul, ← he]; omega
  rw [ratio, weight_odd_prime hp ho]
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact (div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hw)

-- A growing ratio away from 3 comes from p = 2^(2j+1)-1, with j ≥ 1.
private def leafIndex (p : ℕ) : ℕ := Nat.log 2 (p + 1) / 2

private lemma growing_ratio_index {p : ℕ} (hp : p.Prime) (ho : Odd p) (h3 : p ≠ 3)
    (h : 1 < ratio p) : 1 ≤ leafIndex p ∧ p + 1 = 2 * 4 ^ leafIndex p := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨e, he⟩ | ⟨r, hr, hd, hro⟩
  · have hM : mersenne e = p := by simp [mersenne, ← he]
    have hep : e.Prime := Nat.Prime.of_mersenne (hM ▸ hp)
    have he2 : e ≠ 2 := by rintro rfl; norm_num at he; omega
    obtain ⟨j, hj⟩ := hep.odd_of_ne_two he2
    have hidx : leafIndex p = j := by
      rw [leafIndex, he, Nat.log_pow (by decide : 1 < 2)]
      omega
    rw [hidx, he, hj, pow_succ, pow_mul]
    have := hep.two_le
    exact ⟨by omega, by ring⟩
  · exact (not_lt_of_ge (ratio_le_one hp ho hr hro hd) h).elim

private noncomputable def loss (j : ℕ) : ℝ := (1 / 4 : ℝ) ^ j

private lemma ratio_at_leaf {p j : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : p + 1 = 2 * 4 ^ j) : ratio p = 1 / (1 - loss j) := by
  have he' : (p : ℝ) + 1 = 2 * (4 : ℝ) ^ j := by exact_mod_cast he
  rw [ratio, he, map_mul, map_pow, show F 2 = 2 by decide +kernel,
    show F 4 = 4 by decide +kernel, weight_odd_prime hp ho, Nat.cast_sub hp.one_le]
  push_cast
  rw [loss, one_div_pow, one_sub_div (by positivity : (4 : ℝ) ^ j ≠ 0), div_div_eq_mul_div,
    one_mul]
  rw [show (p : ℝ) - 1 = 2 * ((4 : ℝ) ^ j - 1) by linarith]
  exact mul_div_mul_left _ _ (by norm_num)

-- The finite product of the retained fractions is at least one minus their total loss.
private lemma retained_product (s : Finset ℕ) :
    1 - ∑ j ∈ s, loss j ≤ ∏ j ∈ s, (1 - loss j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have hj0 : 0 ≤ loss j := by unfold loss; positivity
    have hj1 : loss j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs : 0 ≤ ∑ i ∈ s, loss i := sum_nonneg fun i _ => by unfold loss; positivity
    calc
      _ ≤ (1 - loss j) * (1 - ∑ i ∈ s, loss i) := by nlinarith [mul_nonneg hj0 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hj1)

private lemma leaf_product_le (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j) :
    (∏ j ∈ s, 1 / (1 - loss j)) ≤ 3 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_subset_range s
  have hsum : ∑ j ∈ s, loss j ≤ 1 / 3 := calc
    _ ≤ ∑ j ∈ Ico 1 N, loss j := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_Ico.mpr ⟨hs j hj, mem_range.mp (hN hj)⟩)
      (fun j _ _ => by unfold loss; positivity)
    _ ≤ (1 / 4 : ℝ) ^ 1 / (1 - 1 / 4) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by norm_num
  have hret := retained_product s
  have hpos : 0 < ∏ j ∈ s, (1 - loss j) := by linarith
  rw [prod_div_distrib, prod_const_one, div_le_iff₀ hpos]
  linarith

private lemma prod_ratio_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≠ 3) :
    ∏ p ∈ s, ratio p ≤ 3 / 2 := by
  classical
  let t := s.filter (fun p => 1 < ratio p)
  have ht {p : ℕ} (hp : p ∈ t) : 1 ≤ leafIndex p ∧ p + 1 = 2 * 4 ^ leafIndex p := by
    obtain ⟨hmem, hgt⟩ := mem_filter.mp hp
    obtain ⟨hprime, ho, h3⟩ := hs p hmem
    exact growing_ratio_index hprime ho h3 hgt
  have hinj : Set.InjOn leafIndex t := by
    intro p hp q hq he
    exact Nat.succ.inj ((ht hp).2.trans (he ▸ (ht hq).2.symm))
  calc
    _ ≤ ∏ p ∈ t, ratio p := by
      apply prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => ratio_nonneg p)
      exact fun p hp hpt => le_of_not_gt (fun h => hpt (mem_filter.mpr ⟨hp, h⟩))
    _ = ∏ p ∈ t, 1 / (1 - loss (leafIndex p)) := by
      apply prod_congr rfl
      intro p hp
      have h := hs p (mem_filter.mp hp).1
      exact ratio_at_leaf h.1 h.2.1 (ht hp).2
    _ = ∏ j ∈ t.image leafIndex, 1 / (1 - loss j) :=
      (prod_image (f := fun j => 1 / (1 - loss j)) hinj).symm
    _ ≤ 3 / 2 := leaf_product_le _ (by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      exact (ht hp).1)

-- Inserting the missing prime 7 uses up a factor of 4/3 in the same bound.
private lemma prod_ratio_le_without_seven {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≠ 3) (h7 : 7 ∉ s) :
    ∏ p ∈ s, ratio p ≤ 9 / 8 := by
  have h := prod_ratio_le (s := insert 7 s) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · decide
    · exact hs p hp)
  have hratio : ratio 7 = 4 / 3 := by
    norm_num [ratio, show F 8 = 8 by decide +kernel, show F 7 = 6 by decide +kernel]
  rw [prod_insert h7, hratio] at h
  linarith

private lemma prime_support {m p : ℕ} (ho : Odd m) (h3 : ¬ 3 ∣ m) (hp : p ∈ m.primeFactors) :
    p.Prime ∧ Odd p ∧ p ≠ 3 := by
  have hd := Nat.dvd_of_mem_primeFactors hp
  exact ⟨Nat.prime_of_mem_primeFactors hp, ho.of_dvd_nat hd, fun he => h3 (he ▸ hd)⟩

private lemma weighted_product {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    (F k : ℝ) = (F (mersenne (a + 1)) : ℝ) / 2 ^ a * ∏ p ∈ m.primeFactors, ratio p := by
  have hm : F m = ∏ p ∈ m.primeFactors, F p :=
    (congrArg F (Nat.prod_primeFactors_of_squarefree hs).symm).trans (map_prod F _ _)
  have hpos : F m ≠ 0 := by
    intro h
    have hb := (multiplierWeight_bounds m).2
    rw [h] at hb
    exact hs.ne_zero (by simpa using hb)
  have hpos' : (F m : ℝ) ≠ 0 := by exact_mod_cast hpos
  have he := congrArg F (squarefree_odd_part_product ho hs hn)
  simp only [map_mul, map_prod, map_pow, show F 2 = 2 by decide +kernel] at he
  simp only [ratio, prod_div_distrib, ← Nat.cast_prod, ← hm, div_mul_div_comm]
  rw [eq_div_iff (mul_ne_zero (by positivity) hpos')]
  exact_mod_cast he.symm

-- Strictness comes from M = 2^(a+1)-1, including when the ratio estimates are equalities.
private lemma weight_lt {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hM : (F (mersenne (a + 1)) : ℝ) ≤ c * mersenne (a + 1))
    (hr : ∏ p ∈ m.primeFactors, ratio p ≤ B) : (F k : ℝ) < 2 * c * B := by
  have hlt : (mersenne (a + 1) : ℝ) < (2 : ℝ) ^ (a + 1) := by
    exact_mod_cast (Nat.lt_succ_self _).trans_le (succ_mersenne (a + 1)).le
  have hi : (F (mersenne (a + 1)) : ℝ) / 2 ^ a < 2 * c := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ ≤ _ := hM
      _ < c * 2 ^ (a + 1) := mul_lt_mul_of_pos_left hlt hc
      _ = _ := by rw [pow_succ]; ring
  rw [weighted_product ho hs hn]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_lt (mul_lt_mul_of_pos_right hi hB)

/-- Every multiplier of a number with squarefree odd part coprime to three is at most three. -/
theorem multiplier_le_three_of_three_not_dvd {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (h3 : ¬ 3 ∣ m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≤ 3 := by
  have hr := prod_ratio_le (fun p hp => prime_support ho h3 hp)
  have h := weight_lt ho hs hn (c := 1) (by norm_num) (by norm_num)
    (by rw [one_mul]; exact_mod_cast (multiplierWeight_bounds _).1) hr
  have hw : F k < 3 := by exact_mod_cast (show (F k : ℝ) < 3 by linarith)
  have hk := multiplier_le_nine_of_squarefree_odd_part ho hs hn
  have check : ∀ j : Fin 10, F j.val < 3 → j.val ≤ 3 := by decide +kernel
  exact check ⟨k, by omega⟩ hw

/-- The same bound for an explicitly integer-valued multiplier in the divisor-sum equation. -/
theorem int_multiplier_le_three_of_three_not_dvd {a m : ℕ} {k : ℤ} (ho : Odd m)
    (hs : Squarefree m) (h3 : ¬ 3 ∣ m)
    (he : (σ 1 (2 ^ a * m) : ℤ) = k * ((2 ^ a * m : ℕ) : ℤ)) : k ≤ 3 := by
  cases k with
  | ofNat k =>
    change ((σ 1 (2 ^ a * m) : ℕ) : ℤ) = (k : ℤ) * ((2 ^ a * m : ℕ) : ℤ) at he
    change (k : ℤ) ≤ 3
    have hpos := Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) a) (Nat.pos_of_ne_zero hs.ne_zero)
    have he' : σ 1 (2 ^ a * m) = k * (2 ^ a * m) := by exact_mod_cast he
    have hn : Nat.IsPerfectFor (2 ^ a * m) 1 k := ⟨hpos, by simpa using he'⟩
    exact_mod_cast multiplier_le_three_of_three_not_dvd ho hs h3 hn
  | negSucc k => omega

private lemma triperfect_three_not_dvd_mersenne {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (h3 : ¬ 3 ∣ m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) : ¬ 3 ∣ mersenne (a + 1) := by
  intro hd
  have hM : (3 : ℝ) * F (mersenne (a + 1)) ≤ 2 * mersenne (a + 1) := by
    exact_mod_cast three_mul_weight_le hd
  have h := weight_lt ho hs hn (c := 2 / 3) (B := 3 / 2) (by norm_num) (by norm_num)
    (by linarith) (prod_ratio_le (fun p hp => prime_support ho h3 hp))
  norm_num [show F 3 = 2 by decide +kernel] at h

/-- When three is absent from the odd part of a flat triperfect number, the exponent of two is even. -/
theorem triperfect_even_exponent_of_three_not_dvd {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (h3 : ¬ 3 ∣ m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) : Even a := by
  by_contra h
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp h
  have htwo : 2 ∣ a + 1 := ⟨j + 1, by omega⟩
  exact triperfect_three_not_dvd_mersenne ho hs h3 hn
    (Nat.pow_sub_one_dvd_pow_sub_one 2 htwo)

private lemma ratio_le_four_fifths {p : ℕ} (hp : p.Prime) (ho : Odd p) (h11 : 11 ≤ p)
    (hd : 3 ∣ p + 1) : ratio p ≤ 4 / 5 := by
  have hp' : (11 : ℝ) ≤ p := by exact_mod_cast h11
  have hw : (3 : ℝ) * F (p + 1) ≤ 2 * ((p : ℝ) + 1) := by exact_mod_cast three_mul_weight_le hd
  rw [ratio, weight_odd_prime hp ho, Nat.cast_sub hp.one_le, Nat.cast_one, div_le_iff₀ (by linarith)]
  linarith

/-- At least one of three, five and seven divides the odd part of every flat triperfect number. -/
theorem triperfect_three_or_five_or_seven_dvd {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) : 3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m := by
  by_contra! h
  obtain ⟨h3, h5, h7⟩ := h
  have hdiv : 3 ∣ mersenne (a + 1) * ∏ p ∈ m.primeFactors, (p + 1) := by
    rw [squarefree_odd_part_product ho hs hn]
    exact dvd_mul_right _ _
  have hprod := (Nat.prime_three.dvd_mul.mp hdiv).resolve_left
    (triperfect_three_not_dvd_mersenne ho hs h3 hn)
  obtain ⟨p, hp, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hprod
  obtain ⟨hprime, hodd, _⟩ := prime_support ho h3 hp
  have hp5 : p ≠ 5 := fun he => h5 (he ▸ Nat.dvd_of_mem_primeFactors hp)
  have h11 : 11 ≤ p := by obtain ⟨j, hj⟩ := hodd; omega
  have hrest := prod_ratio_le_without_seven (s := m.primeFactors.erase p)
    (fun q hq => prime_support ho h3 (mem_of_mem_erase hq))
    (fun hq => h7 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hq)))
  have hr : ∏ q ∈ m.primeFactors, ratio q ≤ (4 / 5) * (9 / 8) := by
    rw [← m.primeFactors.mul_prod_erase ratio hp]
    exact mul_le_mul (ratio_le_four_fifths hprime hodd h11 hd) hrest
      (prod_nonneg fun q _ => ratio_nonneg q) (by norm_num)
  have h := weight_lt ho hs hn (c := 1) (by norm_num) (by norm_num)
    (by rw [one_mul]; exact_mod_cast (multiplierWeight_bounds _).1) hr
  norm_num [show F 3 = 2 by decide +kernel] at h

/-- Three divides the odd part of a flat four-perfect number, at every index. -/
theorem three_dvd_of_fourperfect {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 4) : 3 ∣ m := by
  by_contra h
  have := multiplier_le_three_of_three_not_dvd ho hs h hn
  omega

/-- All flat four-perfect numbers whose index has every prime divisor at most eleven. -/
theorem fourperfect_numbers_of_small_index_primes {n : ℕ} :
    (∃ a m : ℕ, n = 2 ^ a * m ∧ Odd m ∧ Squarefree m ∧
      (∀ p ∈ (a + 1).primeFactors, p ≤ 11) ∧ Nat.IsPerfectFor n 1 4) ↔
      n = 1379454720 ∨ n = 153003540480 := by
  constructor
  · rintro ⟨a, m, rfl, ho, hs, hb, hn⟩
    exact OMA.GuyFourPerfect.fourperfect_numbers_of_small_index_primes.mp
      ⟨a, m, rfl, ho, hs, three_dvd_of_fourperfect ho hs hn, hb, hn⟩
  · intro h
    obtain ⟨a, m, he, ho, hs, _, hb, hn⟩ :=
      OMA.GuyFourPerfect.fourperfect_numbers_of_small_index_primes.mpr h
    exact ⟨a, m, he, ho, hs, hb, hn⟩

end OMA.GuySmallPrimeCover
