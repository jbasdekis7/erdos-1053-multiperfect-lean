import GuySmallPrimeCover
import GuySquarefreeResidues

/-!
# Flat multiperfect numbers have multiplier at most six

For `n = 2^a * m` with `m` odd and squarefree and `σ(n) = k n`, apply the weight
`F` of `GuySquarefreeMultiplier` to the divisor-sum identity:
`F(k) = F(2^(a+1) - 1) / 2^a * ∏_{p ∣ m} F(p+1)/F(p)`.

* Over any set of odd primes the ratios `F(p+1)/F(p)` multiply to at most three:
  the prime 3 gives 2 and the others at most 3/2. Hence `F(k) < 6`, which
  excludes `k = 7` and `k = 8`.
* If `a` is odd then 3 divides `2^(a+1) - 1`, the first factor is below `4/3`,
  so `F(k) < 4` and `k ≤ 3`.
* If `k = 9` then `3 ∣ m` and `a` is even, so the 3-adic valuations of the
  successors `p + 1` add up to three. Either one successor is divisible by 9, and
  its ratio is at most `1/2`, or three successors are divisible by 3, and at
  least two of those primes are at least 11, with ratios at most `4/5`. Both
  bounds contradict `F(9) = 4`.

As in the archive, `a = 0` and `m = 1` are allowed.
-/

open Finset OMA.GuyH2
open scoped ArithmeticFunction.sigma

namespace OMA.PaperStrongerBound

local notation "F" => multiplierWeight

/- The lemmas from `weight_odd_prime` to `ratio_le_four_fifths` below are copied
verbatim from `GuySmallPrimeCover.lean`, where they are private. -/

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

private lemma ratio_le_four_fifths {p : ℕ} (hp : p.Prime) (ho : Odd p) (h11 : 11 ≤ p)
    (hd : 3 ∣ p + 1) : ratio p ≤ 4 / 5 := by
  have hp' : (11 : ℝ) ≤ p := by exact_mod_cast h11
  have hw : (3 : ℝ) * F (p + 1) ≤ 2 * ((p : ℝ) + 1) := by exact_mod_cast three_mul_weight_le hd
  rw [ratio, weight_odd_prime hp ho, Nat.cast_sub hp.one_le, Nat.cast_one, div_le_iff₀ (by linarith)]
  linarith

/- New lemmas. -/

private lemma odd_prime_of_mem {m p : ℕ} (ho : Odd m) (hp : p ∈ m.primeFactors) :
    p.Prime ∧ Odd p :=
  ⟨Nat.prime_of_mem_primeFactors hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩

private lemma nine_mul_weight_le {n : ℕ} (h : 9 ∣ n) : 9 * F n ≤ 4 * n := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, show F 9 = 4 by decide +kernel]
  have := (multiplierWeight_bounds c).1
  omega

-- A successor divisible by 9 is even too, so it is at least 18.
private lemma ratio_le_half {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 9 ∣ p + 1) :
    ratio p ≤ 1 / 2 := by
  have hw := nine_mul_weight_le hd
  have h17 : 17 ≤ p := by obtain ⟨i, hi⟩ := ho; omega
  have hle : 2 * F (p + 1) ≤ p - 1 := by omega
  have hpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle' : (2 : ℝ) * F (p + 1) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hle
  rw [ratio, weight_odd_prime hp ho, div_le_iff₀ hpos]
  linarith

-- The prime 3 contributes F(4)/F(3) = 2, and `prod_ratio_le` bounds the rest by 3/2.
private lemma prod_ratio_le_three {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    ∏ p ∈ s, ratio p ≤ 3 := by
  by_cases h3 : 3 ∈ s
  · have hrest := prod_ratio_le (s := s.erase 3) (fun p hp =>
      ⟨(hs p (mem_of_mem_erase hp)).1, (hs p (mem_of_mem_erase hp)).2, ne_of_mem_erase hp⟩)
    have hr3 : ratio 3 = 2 := by
      norm_num [ratio, show F 4 = 4 by decide +kernel, show F 3 = 2 by decide +kernel]
    rw [← mul_prod_erase s ratio h3, hr3]
    linarith
  · have h := prod_ratio_le (s := s)
      (fun p hp => ⟨(hs p hp).1, (hs p hp).2, fun he => h3 (he ▸ hp)⟩)
    linarith

/-- The weight of the multiplier of a flat multiperfect number is below six. -/
theorem multiplierWeight_lt_six_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : F k < 6 := by
  have h := weight_lt ho hs hn (c := 1) (B := 3) (by norm_num) (by norm_num)
    (by rw [one_mul]; exact_mod_cast (multiplierWeight_bounds _).1)
    (prod_ratio_le_three fun p hp => odd_prime_of_mem ho hp)
  exact_mod_cast (show (F k : ℝ) < 6 by linarith)

/-- Every flat multiperfect number has multiplier at most six or exactly nine. -/
theorem multiplier_le_six_or_eq_nine_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≤ 6 ∨ k = 9 := by
  have hw := multiplierWeight_lt_six_of_squarefree_odd_part ho hs hn
  have hk := multiplier_le_nine_of_squarefree_odd_part ho hs hn
  have check : ∀ j : Fin 10, F j.val < 6 → j.val ≤ 6 ∨ j.val = 9 := by decide +kernel
  exact check ⟨k, by omega⟩ hw

/-- No flat multiperfect number has multiplier seven. -/
theorem multiplier_ne_seven_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≠ 7 := by
  rcases multiplier_le_six_or_eq_nine_of_squarefree_odd_part ho hs hn with h | h <;> omega

/-- A flat multiperfect number with odd exponent of two has multiplier at most three. -/
theorem multiplier_le_three_of_odd_exponent {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (ha : Odd a) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≤ 3 := by
  obtain ⟨j, hj⟩ := ha
  have hd : 3 ∣ mersenne (a + 1) :=
    Nat.pow_sub_one_dvd_pow_sub_one 2 (⟨j + 1, by omega⟩ : 2 ∣ a + 1)
  have hM : (3 : ℝ) * F (mersenne (a + 1)) ≤ 2 * mersenne (a + 1) := by
    exact_mod_cast three_mul_weight_le hd
  have h := weight_lt ho hs hn (c := 2 / 3) (B := 3) (by norm_num) (by norm_num)
    (by linarith) (prod_ratio_le_three fun p hp => odd_prime_of_mem ho hp)
  have hw : F k < 4 := by exact_mod_cast (show (F k : ℝ) < 4 by linarith)
  have hk := multiplier_le_nine_of_squarefree_odd_part ho hs hn
  have check : ∀ j : Fin 10, F j.val < 4 → j.val ≤ 3 := by decide +kernel
  exact check ⟨k, by omega⟩ hw

/-- No flat multiperfect number has multiplier nine. -/
theorem multiplier_ne_nine_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≠ 9 := by
  rintro rfl
  have h3 : 3 ∣ m := by
    by_contra h
    have := OMA.GuySmallPrimeCover.multiplier_le_three_of_three_not_dvd ho hs h hn
    omega
  have ha : Even a := by
    by_contra h
    have := multiplier_le_three_of_odd_exponent ho hs (Nat.not_even_iff_odd.mp h) hn
    omega
  -- With `a` even, three does not divide `2^(a+1) - 1`.
  have hM3 : ¬ 3 ∣ mersenne (a + 1) := by
    obtain ⟨j, rfl⟩ := ha
    have h4 : 4 ^ j % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have hpow : 2 ^ (j + j + 1) = 2 * 4 ^ j := by
      rw [pow_succ, ← two_mul, pow_mul, mul_comm]
      norm_num
    have hpos : 0 < 4 ^ j := by positivity
    rw [mersenne, hpow]
    omega
  -- The 3-adic valuations of the successors `p + 1` add up to three.
  have hval := squarefree_odd_part_valuation_away_two (q := 3) (by decide) (by decide) ho hs hn
  have hMv : (mersenne (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hM3
  have h9v : (9 : ℕ).factorization 3 = 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.prime_three.factorization_pow,
      Finsupp.single_eq_same]
  have hmv : m.factorization 3 = 1 := by
    have h1 := (Nat.prime_three.dvd_iff_one_le_factorization hs.ne_zero).mp h3
    have h2 := hs.natFactorization_le_one 3
    omega
  have hsum : (∑ p ∈ m.primeFactors, (p + 1).factorization 3) = 3 := by omega
  have hsupp (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ Odd p := odd_prime_of_mem ho hp
  have hMle : (F (mersenne (a + 1)) : ℝ) ≤ 1 * mersenne (a + 1) := by
    rw [one_mul]
    exact_mod_cast (multiplierWeight_bounds _).1
  have hF9 : F 9 = 4 := by decide +kernel
  by_cases hnine : ∃ p ∈ m.primeFactors, 9 ∣ p + 1
  · -- One successor divisible by nine: its ratio is at most 1/2, the rest at most 3.
    obtain ⟨p, hp, hd⟩ := hnine
    have hr : ∏ q ∈ m.primeFactors, ratio q ≤ 1 / 2 * 3 := by
      rw [← mul_prod_erase _ ratio hp]
      exact mul_le_mul (ratio_le_half (hsupp p hp).1 (hsupp p hp).2 hd)
        (prod_ratio_le_three fun q hq => hsupp q (mem_of_mem_erase hq))
        (prod_nonneg fun q _ => ratio_nonneg q) (by norm_num)
    have h := weight_lt ho hs hn (by norm_num) (by norm_num) hMle hr
    rw [hF9] at h
    norm_num at h
  · -- Otherwise exactly three successors are divisible by three. At most one of
    -- those primes is 5, and the others are at least 11 with ratio at most 4/5.
    push Not at hnine
    have hcard : (m.primeFactors.filter (fun p => 3 ∣ p + 1)).card = 3 := by
      rw [card_filter]
      refine Eq.trans (sum_congr rfl fun p hp => ?_) hsum
      have hle : (p + 1).factorization 3 ≤ 1 := by
        have h9 : ¬ 3 ^ 2 ∣ p + 1 := hnine p hp
        rw [Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)] at h9
        omega
      split_ifs with h
      · have := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp h
        omega
      · exact (Nat.factorization_eq_zero_of_not_dvd h).symm
    have hU : 2 ≤ (m.primeFactors.filter (fun p => 3 ∣ p + 1 ∧ p ≠ 5)).card := by
      have hsub : m.primeFactors.filter (fun p => 3 ∣ p + 1) ⊆
          insert 5 (m.primeFactors.filter (fun p => 3 ∣ p + 1 ∧ p ≠ 5)) := by
        intro p hp
        rw [mem_insert]
        by_cases h5 : p = 5
        · exact Or.inl h5
        · exact Or.inr (mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2, h5⟩)
      have := (card_le_card hsub).trans (card_insert_le _ _)
      omega
    have hUr : ∏ q ∈ m.primeFactors.filter (fun p => 3 ∣ p + 1 ∧ p ≠ 5), ratio q ≤
        (4 / 5) ^ 2 := by
      calc
        _ ≤ ∏ _q ∈ m.primeFactors.filter (fun p => 3 ∣ p + 1 ∧ p ≠ 5), (4 / 5 : ℝ) := by
          refine prod_le_prod (fun q _ => ratio_nonneg q) fun q hq => ?_
          obtain ⟨hqm, hq3, hq5⟩ := mem_filter.mp hq
          obtain ⟨hprime, hodd⟩ := hsupp q hqm
          have h11 : 11 ≤ q := by
            have := hprime.two_le
            obtain ⟨i, hi⟩ := hodd
            omega
          exact ratio_le_four_fifths hprime hodd h11 hq3
        _ = (4 / 5 : ℝ) ^ (m.primeFactors.filter (fun p => 3 ∣ p + 1 ∧ p ≠ 5)).card :=
          prod_const _
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hU
    have hr : ∏ q ∈ m.primeFactors, ratio q ≤ (4 / 5) ^ 2 * 3 := by
      rw [← prod_filter_mul_prod_filter_not m.primeFactors (fun p => 3 ∣ p + 1 ∧ p ≠ 5)]
      exact mul_le_mul hUr
        (prod_ratio_le_three fun q hq => hsupp q (mem_filter.mp hq).1)
        (prod_nonneg fun q _ => ratio_nonneg q) (by norm_num)
    have h := weight_lt ho hs hn (by norm_num) (by norm_num) hMle hr
    rw [hF9] at h
    norm_num at h

/-- Every flat multiperfect number has multiplier at most six. -/
theorem multiplier_le_six_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≤ 6 := by
  rcases multiplier_le_six_or_eq_nine_of_squarefree_odd_part ho hs hn with h | h
  · exact h
  · exact absurd h (multiplier_ne_nine_of_squarefree_odd_part ho hs hn)

/-- A flat multiperfect number with multiplier at least four has `3 ∣ m` and
even exponent of two. -/
theorem three_dvd_and_even_exponent_of_four_le {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hk : 4 ≤ k) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : 3 ∣ m ∧ Even a := by
  constructor
  · by_contra h
    have := OMA.GuySmallPrimeCover.multiplier_le_three_of_three_not_dvd ho hs h hn
    omega
  · by_contra h
    have := multiplier_le_three_of_odd_exponent ho hs (Nat.not_even_iff_odd.mp h) hn
    omega

end OMA.PaperStrongerBound
