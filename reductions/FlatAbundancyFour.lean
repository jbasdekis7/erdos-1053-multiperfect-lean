import GuySmallPrimeCover
import GuySquarefreeResidues
import PaperStrongerBound

/-!
# Flat multiperfect numbers have multiplier at most four

For `n = 2^a * m` with `m` odd and squarefree and `σ(n) = k n`, `PaperStrongerBound`
proves `k ≤ 6`, and that `k ≥ 4` forces `3 ∣ m` and `a` even. This file excludes
`k = 5` and `k = 6`.

Notation: `F` is the weight of `GuySquarefreeMultiplier`, `ratio p = F(p+1)/F(p)`, and
`F(k) = F(2^(a+1) - 1) / 2^a * ∏_{p ∣ m} ratio p`, where the first factor is below 2.
For `k = 5` and `k = 6` the left side is 4.

* Over any set of odd primes the ratios multiply to at most `32/11`: the prime 3 gives 2,
  the prime 7 gives `4/3`, and the remaining primes `2^(2j+1) - 1`, `j ≥ 2`, give at most
  `12/11` together. Without 7 the bound is `24/11`.
* If `d ∣ p + 1` then `ratio p ≤ F(d)/d * (p+1)/(p-1)`.
* Each odd prime `q` occurs in `(2^(a+1) - 1) * ∏_{p ∣ m} (p + 1)` exactly as often as in
  `k * m`. Since `a` is even, none of 3, 5, 11, 13 divides `2^(a+1) - 1`. So a prime of `m`
  among these divides `p + 1` for some prime `p ∣ m`, whose ratio is then small.

For `k = 6` exactly two successors `p + 1` are divisible by 3 (or one by 9). The primes are
5 and `q`; then 5 divides a further successor, and if `q = 11` so does 11.
For `k = 5` exactly one successor is divisible by 3. If its prime is not 5 the argument is
the same. If it is 5, then 5 divides two further successors, of 19 and of a prime at least
79; then 7 must divide `m`, 7 divides the successor of 13, and 13 divides the successor of
a prime at least 103. In every case the product is below 4.

With `k ≤ 4`, the height inequality `Ω(a+1) ≤ D(k)` of `GuyTriperfect` gives `Ω(a+1) ≤ 2`,
since `D(k) ≤ 2` for `1 ≤ k ≤ 4`.

As in the archive, `a = 0` and `m = 1` are allowed.
-/

open Finset ArithmeticFunction OMA.GuyH2
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega

namespace OMA.FlatAbundancyFour

local notation "F" => multiplierWeight

/- The declarations from `weight_odd_prime` to `odd_prime_of_mem` below are copied verbatim
from `PaperStrongerBound.lean`, where they are private. -/

private lemma weight_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) : F p = p - 1 := by
  obtain ⟨i, hi⟩ := ho
  exact (multiplierWeight_prime hp).trans (if_neg (by omega))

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

private lemma odd_prime_of_mem {m p : ℕ} (ho : Odd m) (hp : p ∈ m.primeFactors) :
    p.Prime ∧ Odd p :=
  ⟨Nat.prime_of_mem_primeFactors hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩

/- New lemmas. First the product of the ratios that exceed one. -/

-- Leaves `2^(2j+1) - 1` with `j ≥ 2`: the losses add up to at most 1/12.
private lemma leaf_product_le_two (s : Finset ℕ) (hs : ∀ j ∈ s, 2 ≤ j) :
    (∏ j ∈ s, 1 / (1 - loss j)) ≤ 12 / 11 := by
  obtain ⟨N, hN⟩ := exists_nat_subset_range s
  have hsum : ∑ j ∈ s, loss j ≤ 1 / 12 := calc
    _ ≤ ∑ j ∈ Ico 2 N, loss j := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_Ico.mpr ⟨hs j hj, mem_range.mp (hN hj)⟩)
      (fun j _ _ => by unfold loss; positivity)
    _ ≤ (1 / 4 : ℝ) ^ 2 / (1 - 1 / 4) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by norm_num
  have hret := retained_product s
  have hpos : 0 < ∏ j ∈ s, (1 - loss j) := by linarith
  rw [prod_div_distrib, prod_const_one, div_le_iff₀ hpos]
  linarith

private lemma prod_ratio_le_base {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≠ 3 ∧ p ≠ 7) : ∏ p ∈ s, ratio p ≤ 12 / 11 := by
  classical
  let t := s.filter (fun p => 1 < ratio p)
  have ht {p : ℕ} (hp : p ∈ t) : 2 ≤ leafIndex p ∧ p + 1 = 2 * 4 ^ leafIndex p := by
    obtain ⟨hmem, hgt⟩ := mem_filter.mp hp
    obtain ⟨hprime, ho, h3, h7⟩ := hs p hmem
    obtain ⟨h1, he⟩ := growing_ratio_index hprime ho h3 hgt
    refine ⟨?_, he⟩
    by_contra hlt
    have hidx : leafIndex p = 1 := by omega
    rw [hidx] at he
    omega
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
    _ ≤ 12 / 11 := leaf_product_le_two _ (by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      exact (ht hp).1)

private lemma ratio_three : ratio 3 = 2 := by
  norm_num [ratio, show F 4 = 4 by decide +kernel, show F 3 = 2 by decide +kernel]

private lemma ratio_seven : ratio 7 = 4 / 3 := by
  norm_num [ratio, show F 8 = 8 by decide +kernel, show F 7 = 6 by decide +kernel]

private lemma prod_ratio_le_no_three {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    (h3 : 3 ∉ s) : ∏ p ∈ s, ratio p ≤ 16 / 11 := by
  by_cases h7 : 7 ∈ s
  · have hrest := prod_ratio_le_base (s := s.erase 7) (fun p hp =>
      ⟨(hs p (mem_of_mem_erase hp)).1, (hs p (mem_of_mem_erase hp)).2,
        fun he => h3 (he ▸ mem_of_mem_erase hp), ne_of_mem_erase hp⟩)
    rw [← mul_prod_erase s ratio h7, ratio_seven]
    linarith
  · have h := prod_ratio_le_base (s := s)
      (fun p hp => ⟨(hs p hp).1, (hs p hp).2, fun he => h3 (he ▸ hp), fun he => h7 (he ▸ hp)⟩)
    linarith

private lemma prod_ratio_le_no_seven {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    (h7 : 7 ∉ s) : ∏ p ∈ s, ratio p ≤ 24 / 11 := by
  by_cases h3 : 3 ∈ s
  · have hrest := prod_ratio_le_base (s := s.erase 3) (fun p hp =>
      ⟨(hs p (mem_of_mem_erase hp)).1, (hs p (mem_of_mem_erase hp)).2, ne_of_mem_erase hp,
        fun he => h7 (he ▸ mem_of_mem_erase hp)⟩)
    rw [← mul_prod_erase s ratio h3, ratio_three]
    linarith
  · have h := prod_ratio_le_base (s := s)
      (fun p hp => ⟨(hs p hp).1, (hs p hp).2, fun he => h3 (he ▸ hp), fun he => h7 (he ▸ hp)⟩)
    linarith

private lemma prod_ratio_le_all {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    ∏ p ∈ s, ratio p ≤ 32 / 11 := by
  by_cases h3 : 3 ∈ s
  · have hrest := prod_ratio_le_no_three (s := s.erase 3)
      (fun p hp => hs p (mem_of_mem_erase hp)) (fun h => ne_of_mem_erase h rfl)
    rw [← mul_prod_erase s ratio h3, ratio_three]
    linarith
  · have h := prod_ratio_le_no_three hs h3
    linarith

/- Splitting off one, two or three primes with known bounds on their ratios. -/

private lemma split_one {S : Finset ℕ} {B b₁ : ℝ} {p₁ : ℕ}
    (hE : ∀ T ⊆ S, ∏ p ∈ T, ratio p ≤ B) (h₁ : p₁ ∈ S) (hb₁ : ratio p₁ ≤ b₁) :
    ∏ p ∈ S, ratio p ≤ b₁ * B := by
  rw [← mul_prod_erase S ratio h₁]
  exact mul_le_mul hb₁ (hE _ (erase_subset _ _)) (prod_nonneg fun p _ => ratio_nonneg p)
    ((ratio_nonneg p₁).trans hb₁)

private lemma split_two {S : Finset ℕ} {B b₁ b₂ : ℝ} {p₁ p₂ : ℕ}
    (hE : ∀ T ⊆ S, ∏ p ∈ T, ratio p ≤ B) (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) (h₁₂ : p₁ ≠ p₂)
    (hb₁ : ratio p₁ ≤ b₁) (hb₂ : ratio p₂ ≤ b₂) : ∏ p ∈ S, ratio p ≤ b₁ * (b₂ * B) := by
  have h := split_one (S := S.erase p₁) (fun T hT => hE T (hT.trans (erase_subset _ _)))
    (mem_erase.mpr ⟨h₁₂.symm, h₂⟩) hb₂
  rw [← mul_prod_erase S ratio h₁]
  exact mul_le_mul hb₁ h (prod_nonneg fun p _ => ratio_nonneg p) ((ratio_nonneg p₁).trans hb₁)

private lemma split_three {S : Finset ℕ} {B b₁ b₂ b₃ : ℝ} {p₁ p₂ p₃ : ℕ}
    (hE : ∀ T ⊆ S, ∏ p ∈ T, ratio p ≤ B) (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) (h₃ : p₃ ∈ S)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hb₁ : ratio p₁ ≤ b₁) (hb₂ : ratio p₂ ≤ b₂) (hb₃ : ratio p₃ ≤ b₃) :
    ∏ p ∈ S, ratio p ≤ b₁ * (b₂ * (b₃ * B)) := by
  have h := split_two (S := S.erase p₁) (fun T hT => hE T (hT.trans (erase_subset _ _)))
    (mem_erase.mpr ⟨h₁₂.symm, h₂⟩) (mem_erase.mpr ⟨h₁₃.symm, h₃⟩) h₂₃ hb₂ hb₃
  rw [← mul_prod_erase S ratio h₁]
  exact mul_le_mul hb₁ h (prod_nonneg fun p _ => ratio_nonneg p) ((ratio_nonneg p₁).trans hb₁)

/- The ratio of a prime whose successor has a known divisor. -/

private lemma weight_mul_le {d n : ℕ} (h : d ∣ n) : d * F n ≤ F d * n := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  calc
    d * (F d * F c) = F d * (d * F c) := by ring
    _ ≤ F d * (d * c) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (multiplierWeight_bounds c).1)

private lemma ratio_le_of_dvd {p d P f : ℕ} {b : ℝ} (hp : p.Prime) (ho : Odd p)
    (hd : d ∣ p + 1) (hf : F d = f) (hd0 : 0 < d) (hP : P ≤ p) (hP1 : 1 < P)
    (hb : (f : ℝ) / d * (((P : ℝ) + 1) / ((P : ℝ) - 1)) ≤ b) : ratio p ≤ b := by
  have hw : (d : ℝ) * F (p + 1) ≤ f * ((p : ℝ) + 1) := by
    have h := weight_mul_le hd
    rw [hf] at h
    exact_mod_cast h
  have hPR : (P : ℝ) ≤ p := by exact_mod_cast hP
  have hP1R : (1 : ℝ) < P := by exact_mod_cast hP1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have h1 : (F (p + 1) : ℝ) ≤ (f : ℝ) / d * ((p : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdR]
    linarith
  have h2 : (p : ℝ) + 1 ≤ ((P : ℝ) + 1) / ((P : ℝ) - 1) * ((p : ℝ) - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hfd : (0 : ℝ) ≤ (f : ℝ) / d := by positivity
  refine le_trans ?_ hb
  rw [ratio, weight_odd_prime hp ho, Nat.cast_sub hp.one_le, Nat.cast_one,
    div_le_iff₀ (by linarith)]
  calc
    (F (p + 1) : ℝ) ≤ (f : ℝ) / d * ((p : ℝ) + 1) := h1
    _ ≤ (f : ℝ) / d * (((P : ℝ) + 1) / ((P : ℝ) - 1) * ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left h2 hfd
    _ = (f : ℝ) / d * (((P : ℝ) + 1) / ((P : ℝ) - 1)) * ((p : ℝ) - 1) := by ring

/- The final comparison with `F k = 4`. -/

private lemma absurd_bound {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) (hFk : F k = 4) {c B : ℝ}
    (hM : (F (mersenne (a + 1)) : ℝ) ≤ c * mersenne (a + 1))
    (hr : ∏ p ∈ m.primeFactors, ratio p ≤ B) (hc : 0 < c) (hB : 0 < B)
    (hcB : 2 * c * B ≤ 4) : False := by
  have h := weight_lt ho hs hn hc hB hM hr
  rw [hFk] at h
  push_cast at h
  linarith

/- Counting the occurrences of a prime in the successors. -/

private lemma exists_dvd_of_sum_pos {S : Finset ℕ} {q : ℕ}
    (h : 0 < ∑ p ∈ S, (p + 1).factorization q) : ∃ p ∈ S, q ∣ p + 1 := by
  by_contra hne
  have hz : ∑ p ∈ S, (p + 1).factorization q = 0 :=
    sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd fun hd => hne ⟨p, hp, hd⟩
  omega

private lemma exists_second {S : Finset ℕ} {q x : ℕ} (hx : x ∈ S)
    (h : (x + 1).factorization q < ∑ p ∈ S, (p + 1).factorization q) :
    ∃ y ∈ S, y ≠ x ∧ q ∣ y + 1 := by
  have hsplit := add_sum_erase S (fun r => (r + 1).factorization q) hx
  obtain ⟨y, hy, hd⟩ := exists_dvd_of_sum_pos (S := S.erase x) (q := q) (by omega)
  exact ⟨y, mem_of_mem_erase hy, ne_of_mem_erase hy, hd⟩

private lemma factorization_eq_one_of_mem {m q : ℕ} (hs : Squarefree m)
    (hq : q ∈ m.primeFactors) : m.factorization q = 1 := by
  have h1 := ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hs.ne_zero).mp
    (Nat.dvd_of_mem_primeFactors hq)
  have h2 := hs.natFactorization_le_one q
  omega

-- With `a` even, `2^(a+1) = 2 y^2`, which is not 1 modulo a prime for which 2 is not a square.
private lemma not_dvd_mersenne {a r : ℕ} (ha : Even a) (hr : 0 < r)
    (h : ∀ y : Fin r, 2 * (y.val * y.val) % r ≠ 1 % r) : ¬ r ∣ mersenne (a + 1) := by
  obtain ⟨j, rfl⟩ := ha
  intro hd
  have hpow : 2 ^ (j + j + 1) = 2 * (2 ^ j * 2 ^ j) := by ring
  have hmod : 1 ≡ 2 ^ (j + j + 1) [MOD r] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hd
  have hmod' : 2 * (2 ^ j * 2 ^ j) ≡ 1 [MOD r] := by
    rw [← hpow]
    exact hmod.symm
  have hy : 2 * (2 ^ j % r * (2 ^ j % r)) ≡ 2 * (2 ^ j * 2 ^ j) [MOD r] :=
    ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul_left 2
  exact h ⟨2 ^ j % r, Nat.mod_lt _ hr⟩ (hy.trans hmod')

/- The smallest primes whose successors are divisible by 5, 7, 11 and 13. -/

private lemma parent_of_five {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 5 ∣ p + 1) :
    19 ≤ p := by
  by_contra h
  obtain ⟨i, hi⟩ := ho
  have hc : p = 9 := by omega
  subst hc
  norm_num at hp

private lemma parent_of_five_not_three {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 5 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) : p = 19 ∨ 79 ≤ p := by
  by_contra h
  obtain ⟨i, hi⟩ := ho
  have hc : p = 9 ∨ p = 39 ∨ p = 49 ∨ p = 69 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma parent_of_seven {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 7 ∣ p + 1)
    (h13 : p ≠ 13) : 41 ≤ p := by
  by_contra h
  obtain ⟨i, hi⟩ := ho
  have hc : p = 27 := by omega
  subst hc
  norm_num at hp

private lemma parent_of_eleven {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 11 ∣ p + 1) :
    43 ≤ p := by
  by_contra h
  obtain ⟨i, hi⟩ := ho
  have hc : p = 21 := by omega
  subst hc
  norm_num at hp

private lemma parent_of_thirteen {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 13 ∣ p + 1) :
    103 ≤ p := by
  by_contra h
  obtain ⟨i, hi⟩ := ho
  have hc : p = 25 ∨ p = 51 ∨ p = 77 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num at hp

/- The chains. -/

-- 11 divides `m`, and 5 divides the successor of another prime of `m`.
private lemma eleven_chain {a m k : ℕ} (ho : Odd m) (hs : Squarefree m) (ha : Even a)
    (hk : 0 < k) (hFk : F k = 4) (hk11 : k.factorization 11 = 0)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) {p₅ : ℕ} (h11 : 11 ∈ m.primeFactors)
    (h₅ : p₅ ∈ m.primeFactors) (hne : p₅ ≠ 11) (hd₅ : 5 ∣ p₅ + 1) : False := by
  have hsupp (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ Odd p := odd_prime_of_mem ho hp
  have hE : ∀ T ⊆ m.primeFactors, ∏ p ∈ T, ratio p ≤ 32 / 11 :=
    fun T hT => prod_ratio_le_all fun p hp => hsupp p (hT hp)
  have hM1 : (F (mersenne (a + 1)) : ℝ) ≤ 1 * mersenne (a + 1) := by
    rw [one_mul]
    exact_mod_cast (multiplierWeight_bounds _).1
  obtain ⟨hpr₅, hodd₅⟩ := hsupp p₅ h₅
  have h19 : 19 ≤ p₅ := parent_of_five hpr₅ hodd₅ hd₅
  have hr11 : ratio 11 ≤ 4 / 5 :=
    ratio_le_of_dvd (d := 3) (P := 11) (f := 2) (hsupp 11 h11).1 (hsupp 11 h11).2
      (by norm_num) (by decide +kernel) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hv := squarefree_odd_part_valuation_away_two (q := 11) (by decide) hk ho hs hn
  have eM : (mersenne (a + 1)).factorization 11 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_mersenne (r := 11) ha (by norm_num) (by decide))
  have em : m.factorization 11 = 1 := factorization_eq_one_of_mem hs h11
  obtain ⟨p, hp, hd⟩ := exists_dvd_of_sum_pos (S := m.primeFactors) (q := 11) (by omega)
  obtain ⟨hpr, hodd⟩ := hsupp p hp
  have hp11 : (11 : ℕ) ≠ p := by
    rintro rfl
    omega
  by_cases he : p = p₅
  · have hd' : 11 ∣ p₅ + 1 := he ▸ hd
    have h55 : 55 ∣ p₅ + 1 := by omega
    have hr : ratio p₅ ≤ 80 / 99 :=
      ratio_le_of_dvd (f := 40) hpr₅ hodd₅ h55 (by decide +kernel) (by norm_num) h19
        (by norm_num) (by norm_num)
    exact absurd_bound ho hs hn hFk hM1 (split_two hE h11 h₅ (Ne.symm hne) hr11 hr)
      (by norm_num) (by norm_num) (by norm_num)
  · have h43 : 43 ≤ p := parent_of_eleven hpr hodd hd
    have hr5 : ratio p₅ ≤ 8 / 9 :=
      ratio_le_of_dvd (f := 4) hpr₅ hodd₅ hd₅ (by decide +kernel) (by norm_num) h19
        (by norm_num) (by norm_num)
    have hr : ratio p ≤ 20 / 21 :=
      ratio_le_of_dvd (f := 10) hpr hodd hd (by decide +kernel) (by norm_num) h43
        (by norm_num) (by norm_num)
    exact absurd_bound ho hs hn hFk hM1
      (split_three hE h11 h₅ hp (Ne.symm hne) hp11 (fun h => he h.symm) hr11 hr5 hr)
      (by norm_num) (by norm_num) (by norm_num)

-- A prime `q ≠ 5` of `m` with `3 ∣ q + 1`, and a prime of `m` whose successor is divisible by 5.
private lemma three_five_chain {a m k : ℕ} (ho : Odd m) (hs : Squarefree m) (ha : Even a)
    (hk : 0 < k) (hFk : F k = 4) (hk11 : k.factorization 11 = 0)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) {q p₅ : ℕ} (hq : q ∈ m.primeFactors)
    (hq5 : q ≠ 5) (hdq : 3 ∣ q + 1) (h₅ : p₅ ∈ m.primeFactors) (hd₅ : 5 ∣ p₅ + 1) :
    False := by
  have hsupp (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ Odd p := odd_prime_of_mem ho hp
  have hE : ∀ T ⊆ m.primeFactors, ∏ p ∈ T, ratio p ≤ 32 / 11 :=
    fun T hT => prod_ratio_le_all fun p hp => hsupp p (hT hp)
  have hM1 : (F (mersenne (a + 1)) : ℝ) ≤ 1 * mersenne (a + 1) := by
    rw [one_mul]
    exact_mod_cast (multiplierWeight_bounds _).1
  obtain ⟨hprq, hoddq⟩ := hsupp q hq
  obtain ⟨hpr₅, hodd₅⟩ := hsupp p₅ h₅
  have hq11 : 11 ≤ q := by
    obtain ⟨i, hi⟩ := hoddq
    have := hprq.two_le
    omega
  by_cases he : p₅ = q
  · have hd' : 5 ∣ q + 1 := he ▸ hd₅
    have h15 : 15 ∣ q + 1 := by omega
    have hr : ratio q ≤ 16 / 25 :=
      ratio_le_of_dvd (f := 8) hprq hoddq h15 (by decide +kernel) (by norm_num) hq11
        (by norm_num) (by norm_num)
    exact absurd_bound ho hs hn hFk hM1 (split_one hE hq hr)
      (by norm_num) (by norm_num) (by norm_num)
  · by_cases hq11' : q = 11
    · subst hq11'
      exact eleven_chain ho hs ha hk hFk hk11 hn hq h₅ he hd₅
    · have h17 : 17 ≤ q := by
        obtain ⟨i, hi⟩ := hoddq
        omega
      have hrq : ratio q ≤ 3 / 4 :=
        ratio_le_of_dvd (f := 2) hprq hoddq hdq (by decide +kernel) (by norm_num) h17
          (by norm_num) (by norm_num)
      have hr5 : ratio p₅ ≤ 8 / 9 :=
        ratio_le_of_dvd (f := 4) hpr₅ hodd₅ hd₅ (by decide +kernel) (by norm_num)
          (parent_of_five hpr₅ hodd₅ hd₅) (by norm_num) (by norm_num)
      exact absurd_bound ho hs hn hFk hM1 (split_two hE hq h₅ (Ne.symm he) hrq hr5)
        (by norm_num) (by norm_num) (by norm_num)

-- Multiplier 5 with 19 in `m` and 5 dividing the successor of a prime of `m` that is at least 79.
private lemma five_chain {a m : ℕ} (ho : Odd m) (hs : Squarefree m) (ha : Even a)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 5) {p₂ : ℕ} (h19 : 19 ∈ m.primeFactors)
    (h₂ : p₂ ∈ m.primeFactors) (h79 : 79 ≤ p₂) (hd₂ : 5 ∣ p₂ + 1) : False := by
  have hF : F 5 = 4 := by decide +kernel
  have hsupp (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ Odd p := odd_prime_of_mem ho hp
  have hE : ∀ T ⊆ m.primeFactors, ∏ p ∈ T, ratio p ≤ 32 / 11 :=
    fun T hT => prod_ratio_le_all fun p hp => hsupp p (hT hp)
  have hM1 : (F (mersenne (a + 1)) : ℝ) ≤ 1 * mersenne (a + 1) := by
    rw [one_mul]
    exact_mod_cast (multiplierWeight_bounds _).1
  obtain ⟨hpr₂, hodd₂⟩ := hsupp p₂ h₂
  have hne : (19 : ℕ) ≠ p₂ := by omega
  have hr19 : ratio 19 ≤ 8 / 9 :=
    ratio_le_of_dvd (d := 5) (P := 19) (f := 4) (hsupp 19 h19).1 (hsupp 19 h19).2
      (by norm_num) (by decide +kernel) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hr₂ : ratio p₂ ≤ 32 / 39 :=
    ratio_le_of_dvd (f := 4) hpr₂ hodd₂ hd₂ (by decide +kernel) (by norm_num) h79
      (by norm_num) (by norm_num)
  by_cases h7 : 7 ∈ m.primeFactors
  · have hv7 := squarefree_odd_part_valuation_away_two (q := 7) (by decide) (by decide) ho hs hn
    have e57 : (5 : ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    have em7 : m.factorization 7 = 1 := factorization_eq_one_of_mem hs h7
    by_cases h7M : 7 ∣ mersenne (a + 1)
    · -- 7 divides `2^(a+1) - 1`, whose weight is then at most 6/7 of it.
      have hM7 : (F (mersenne (a + 1)) : ℝ) ≤ 6 / 7 * mersenne (a + 1) := by
        have h := weight_mul_le h7M
        rw [show F 7 = 6 by decide +kernel] at h
        have h' : (7 : ℝ) * F (mersenne (a + 1)) ≤ 6 * mersenne (a + 1) := by exact_mod_cast h
        linarith
      exact absurd_bound ho hs hn hF hM7 (split_two hE h19 h₂ hne hr19 hr₂)
        (by norm_num) (by norm_num) (by norm_num)
    · have eM7 : (mersenne (a + 1)).factorization 7 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd h7M
      obtain ⟨p₇, hp₇, hd₇⟩ := exists_dvd_of_sum_pos (S := m.primeFactors) (q := 7) (by omega)
      obtain ⟨hpr₇, hodd₇⟩ := hsupp p₇ hp₇
      have hne19 : (19 : ℕ) ≠ p₇ := by
        rintro rfl
        omega
      by_cases he : p₇ = p₂
      · have hd' : 7 ∣ p₂ + 1 := he ▸ hd₇
        have h35 : 35 ∣ p₂ + 1 := by omega
        have hr : ratio p₂ ≤ 64 / 91 :=
          ratio_le_of_dvd (f := 24) hpr₂ hodd₂ h35 (by decide +kernel) (by norm_num) h79
            (by norm_num) (by norm_num)
        exact absurd_bound ho hs hn hF hM1 (split_two hE h19 h₂ hne hr19 hr)
          (by norm_num) (by norm_num) (by norm_num)
      · by_cases h13 : p₇ = 13
        · -- 7 divides the successor of 13, and 13 divides a further successor.
          subst h13
          have hv13 :=
            squarefree_odd_part_valuation_away_two (q := 13) (by decide) (by decide) ho hs hn
          have eM13 : (mersenne (a + 1)).factorization 13 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd
              (not_dvd_mersenne (r := 13) ha (by norm_num) (by decide))
          have e513 : (5 : ℕ).factorization 13 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by norm_num)
          have em13 : m.factorization 13 = 1 := factorization_eq_one_of_mem hs hp₇
          obtain ⟨p, hp, hd⟩ :=
            exists_dvd_of_sum_pos (S := m.primeFactors) (q := 13) (by omega)
          obtain ⟨hpr, hodd⟩ := hsupp p hp
          have h103 : 103 ≤ p := parent_of_thirteen hpr hodd hd
          by_cases he2 : p = p₂
          · have hd'' : 13 ∣ p₂ + 1 := he2 ▸ hd
            have h65 : 65 ∣ p₂ + 1 := by omega
            have hr : ratio p₂ ≤ 128 / 169 :=
              ratio_le_of_dvd (f := 48) hpr₂ hodd₂ h65 (by decide +kernel) (by norm_num) h79
                (by norm_num) (by norm_num)
            exact absurd_bound ho hs hn hF hM1 (split_two hE h19 h₂ hne hr19 hr)
              (by norm_num) (by norm_num) (by norm_num)
          · have hr : ratio p ≤ 16 / 17 :=
              ratio_le_of_dvd (f := 12) hpr hodd hd (by decide +kernel) (by norm_num) h103
                (by norm_num) (by norm_num)
            have hne3 : (19 : ℕ) ≠ p := by omega
            exact absurd_bound ho hs hn hF hM1
              (split_three hE h19 h₂ hp hne hne3 (fun h => he2 h.symm) hr19 hr₂ hr)
              (by norm_num) (by norm_num) (by norm_num)
        · have h41 : 41 ≤ p₇ := parent_of_seven hpr₇ hodd₇ hd₇ h13
          have hr : ratio p₇ ≤ 9 / 10 :=
            ratio_le_of_dvd (f := 6) hpr₇ hodd₇ hd₇ (by decide +kernel) (by norm_num) h41
              (by norm_num) (by norm_num)
          exact absurd_bound ho hs hn hF hM1
            (split_three hE h19 h₂ hp₇ hne hne19 (fun h => he h.symm) hr19 hr₂ hr)
            (by norm_num) (by norm_num) (by norm_num)
  · -- Without 7 the ratios above one multiply to at most 24/11.
    have hE7 : ∀ T ⊆ m.primeFactors, ∏ p ∈ T, ratio p ≤ 24 / 11 :=
      fun T hT => prod_ratio_le_no_seven (fun p hp => hsupp p (hT hp)) fun h => h7 (hT h)
    exact absurd_bound ho hs hn hF hM1 (split_two hE7 h19 h₂ hne hr19 hr₂)
      (by norm_num) (by norm_num) (by norm_num)

/-- No flat multiperfect number has multiplier five. -/
theorem multiplier_ne_five_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≠ 5 := by
  rintro rfl
  obtain ⟨h3, ha⟩ :=
    OMA.PaperStrongerBound.three_dvd_and_even_exponent_of_four_le ho hs (by norm_num) hn
  have hF : F 5 = 4 := by decide +kernel
  have hsupp (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ Odd p := odd_prime_of_mem ho hp
  have hE : ∀ T ⊆ m.primeFactors, ∏ p ∈ T, ratio p ≤ 32 / 11 :=
    fun T hT => prod_ratio_le_all fun p hp => hsupp p (hT hp)
  have hM1 : (F (mersenne (a + 1)) : ℝ) ≤ 1 * mersenne (a + 1) := by
    rw [one_mul]
    exact_mod_cast (multiplierWeight_bounds _).1
  have h3S : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hs.ne_zero⟩
  -- Exactly one successor is divisible by 3, and only once.
  have hv3 := squarefree_odd_part_valuation_away_two (q := 3) (by decide) (by decide) ho hs hn
  have eM3 : (mersenne (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_mersenne (r := 3) ha (by norm_num) (by decide))
  have e53 : (5 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have em3 : m.factorization 3 = 1 := factorization_eq_one_of_mem hs h3S
  obtain ⟨q₀, hq₀, hdq⟩ := exists_dvd_of_sum_pos (S := m.primeFactors) (q := 3) (by omega)
  have huniq : ∀ p ∈ m.primeFactors, 3 ∣ p + 1 → p = q₀ := by
    intro p hp hd
    by_contra hne
    obtain ⟨y, -, hy, hdy⟩ : ∃ y ∈ m.primeFactors, y ≠ p ∧ 3 ∣ y + 1 :=
      ⟨q₀, hq₀, fun h => hne h.symm, hdq⟩
    have h1 := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp hd
    have h2 := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : q₀ + 1 ≠ 0)).mp hdq
    have hsplit := add_sum_erase m.primeFactors (fun r => (r + 1).factorization 3) hp
    have hle := single_le_sum (f := fun r : ℕ => (r + 1).factorization 3)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨fun h => hne h.symm, hq₀⟩ : q₀ ∈ m.primeFactors.erase p)
    omega
  have hv5 := squarefree_odd_part_valuation_away_two (q := 5) (by decide) (by decide) ho hs hn
  have eM5 : (mersenne (a + 1)).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_mersenne (r := 5) ha (by norm_num) (by decide))
  have e55 : (5 : ℕ).factorization 5 = 1 := Nat.prime_five.factorization_self
  by_cases h5 : q₀ = 5
  · -- The prime is 5, so 5 occurs twice in the successors.
    subst h5
    have em5 : m.factorization 5 = 1 := factorization_eq_one_of_mem hs hq₀
    obtain ⟨p₁, hp₁, hd₁⟩ := exists_dvd_of_sum_pos (S := m.primeFactors) (q := 5) (by omega)
    obtain ⟨hpr₁, hodd₁⟩ := hsupp p₁ hp₁
    by_cases h25 : 25 ∣ p₁ + 1
    · have h49 : 49 ≤ p₁ := by
        obtain ⟨i, hi⟩ := hodd₁
        omega
      have hr : ratio p₁ ≤ 2 / 3 :=
        ratio_le_of_dvd (f := 16) hpr₁ hodd₁ h25 (by decide +kernel) (by norm_num) h49
          (by norm_num) (by norm_num)
      exact absurd_bound ho hs hn hF hM1 (split_one hE hp₁ hr)
        (by norm_num) (by norm_num) (by norm_num)
    · have hf1 : (p₁ + 1).factorization 5 = 1 := by
        have h1 := (Nat.prime_five.dvd_iff_one_le_factorization (by omega : p₁ + 1 ≠ 0)).mp hd₁
        have h2 : ¬ 5 ^ 2 ∣ p₁ + 1 := h25
        rw [Nat.prime_five.pow_dvd_iff_le_factorization (by omega : p₁ + 1 ≠ 0)] at h2
        omega
      obtain ⟨p₂, hp₂, hne, hd₂⟩ := exists_second (q := 5) hp₁ (by omega)
      have key : ∀ p ∈ m.primeFactors, 5 ∣ p + 1 → p = 19 ∨ 79 ≤ p := by
        intro p hp hd
        have h3' : ¬ 3 ∣ p + 1 := by
          intro h
          have := huniq p hp h
          omega
        exact parent_of_five_not_three (hsupp p hp).1 (hsupp p hp).2 hd h3'
      rcases key p₁ hp₁ hd₁ with rfl | h₁ <;> rcases key p₂ hp₂ hd₂ with rfl | h₂
      · exact hne rfl
      · exact five_chain ho hs ha hn hp₁ hp₂ h₂ hd₂
      · exact five_chain ho hs ha hn hp₂ hp₁ h₁ hd₁
      · obtain ⟨hpr₂, hodd₂⟩ := hsupp p₂ hp₂
        have hr₁ : ratio p₁ ≤ 32 / 39 :=
          ratio_le_of_dvd (f := 4) hpr₁ hodd₁ hd₁ (by decide +kernel) (by norm_num) h₁
            (by norm_num) (by norm_num)
        have hr₂ : ratio p₂ ≤ 32 / 39 :=
          ratio_le_of_dvd (f := 4) hpr₂ hodd₂ hd₂ (by decide +kernel) (by norm_num) h₂
            (by norm_num) (by norm_num)
        exact absurd_bound ho hs hn hF hM1 (split_two hE hp₁ hp₂ (Ne.symm hne) hr₁ hr₂)
          (by norm_num) (by norm_num) (by norm_num)
  · -- The prime is not 5, so 5 does not divide `m` and occurs once in the successors.
    have h5S : 5 ∉ m.primeFactors := fun h => h5 (huniq 5 h (by norm_num)).symm
    have em5 : m.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
      h5S (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hd, hs.ne_zero⟩)
    obtain ⟨p₅, hp₅, hd₅⟩ := exists_dvd_of_sum_pos (S := m.primeFactors) (q := 5) (by omega)
    exact three_five_chain ho hs ha (by norm_num) hF
      (Nat.factorization_eq_zero_of_not_dvd (by norm_num)) hn hq₀ h5 hdq hp₅ hd₅

/-- No flat multiperfect number has multiplier six. -/
theorem multiplier_ne_six_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≠ 6 := by
  rintro rfl
  obtain ⟨h3, ha⟩ :=
    OMA.PaperStrongerBound.three_dvd_and_even_exponent_of_four_le ho hs (by norm_num) hn
  have hF : F 6 = 4 := by decide +kernel
  have hsupp (p : ℕ) (hp : p ∈ m.primeFactors) : p.Prime ∧ Odd p := odd_prime_of_mem ho hp
  have hE : ∀ T ⊆ m.primeFactors, ∏ p ∈ T, ratio p ≤ 32 / 11 :=
    fun T hT => prod_ratio_le_all fun p hp => hsupp p (hT hp)
  have hM1 : (F (mersenne (a + 1)) : ℝ) ≤ 1 * mersenne (a + 1) := by
    rw [one_mul]
    exact_mod_cast (multiplierWeight_bounds _).1
  have h3S : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hs.ne_zero⟩
  have hk11 : (6 : ℕ).factorization 11 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  -- The 3-adic valuations of the successors add up to two.
  have hv3 := squarefree_odd_part_valuation_away_two (q := 3) (by decide) (by decide) ho hs hn
  have eM3 : (mersenne (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_mersenne (r := 3) ha (by norm_num) (by decide))
  have e63 : (6 : ℕ).factorization 3 = 1 := by
    have h1 := (Nat.prime_three.dvd_iff_one_le_factorization (by norm_num : (6 : ℕ) ≠ 0)).mp
      (by norm_num)
    have h2 : ¬ 3 ^ 2 ∣ 6 := by norm_num
    rw [Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num : (6 : ℕ) ≠ 0)] at h2
    omega
  have em3 : m.factorization 3 = 1 := factorization_eq_one_of_mem hs h3S
  -- The prime 5, once known to divide `m`, occurs once in the successors.
  have five (h5S : 5 ∈ m.primeFactors) : ∃ p₅ ∈ m.primeFactors, 5 ∣ p₅ + 1 := by
    have hv5 := squarefree_odd_part_valuation_away_two (q := 5) (by decide) (by decide) ho hs hn
    have eM5 : (mersenne (a + 1)).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
        (not_dvd_mersenne (r := 5) ha (by norm_num) (by decide))
    have e65 : (6 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    have em5 : m.factorization 5 = 1 := factorization_eq_one_of_mem hs h5S
    exact exists_dvd_of_sum_pos (S := m.primeFactors) (q := 5) (by omega)
  obtain ⟨q₁, hq₁, hd₁⟩ := exists_dvd_of_sum_pos (S := m.primeFactors) (q := 3) (by omega)
  obtain ⟨hpr₁, hodd₁⟩ := hsupp q₁ hq₁
  by_cases h9 : 9 ∣ q₁ + 1
  · have h17 : 17 ≤ q₁ := by
      obtain ⟨i, hi⟩ := hodd₁
      omega
    have hr : ratio q₁ ≤ 1 / 2 :=
      ratio_le_of_dvd (f := 4) hpr₁ hodd₁ h9 (by decide +kernel) (by norm_num) h17
        (by norm_num) (by norm_num)
    exact absurd_bound ho hs hn hF hM1 (split_one hE hq₁ hr)
      (by norm_num) (by norm_num) (by norm_num)
  · have hf1 : (q₁ + 1).factorization 3 = 1 := by
      have h1 := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : q₁ + 1 ≠ 0)).mp hd₁
      have h2 : ¬ 3 ^ 2 ∣ q₁ + 1 := h9
      rw [Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q₁ + 1 ≠ 0)] at h2
      omega
    obtain ⟨q₂, hq₂, hne, hd₂⟩ := exists_second (q := 3) hq₁ (by omega)
    obtain ⟨hpr₂, hodd₂⟩ := hsupp q₂ hq₂
    by_cases ha5 : q₁ = 5
    · subst ha5
      obtain ⟨p₅, hp₅, hd₅⟩ := five hq₁
      exact three_five_chain ho hs ha (by norm_num) hF hk11 hn hq₂ hne hd₂ hp₅ hd₅
    · by_cases hb5 : q₂ = 5
      · subst hb5
        obtain ⟨p₅, hp₅, hd₅⟩ := five hq₂
        exact three_five_chain ho hs ha (by norm_num) hF hk11 hn hq₁ ha5 hd₁ hp₅ hd₅
      · -- Neither prime is 5, so both are at least 11.
        have h11a : 11 ≤ q₁ := by
          obtain ⟨i, hi⟩ := hodd₁
          have := hpr₁.two_le
          omega
        have h11b : 11 ≤ q₂ := by
          obtain ⟨i, hi⟩ := hodd₂
          have := hpr₂.two_le
          omega
        have hr₁ : ratio q₁ ≤ 4 / 5 :=
          ratio_le_of_dvd (f := 2) hpr₁ hodd₁ hd₁ (by decide +kernel) (by norm_num) h11a
            (by norm_num) (by norm_num)
        have hr₂ : ratio q₂ ≤ 4 / 5 :=
          ratio_le_of_dvd (f := 2) hpr₂ hodd₂ hd₂ (by decide +kernel) (by norm_num) h11b
            (by norm_num) (by norm_num)
        exact absurd_bound ho hs hn hF hM1 (split_two hE hq₁ hq₂ (Ne.symm hne) hr₁ hr₂)
          (by norm_num) (by norm_num) (by norm_num)

/-- Every flat multiperfect number has multiplier at most four. -/
theorem multiplier_le_four_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≤ 4 := by
  have h6 := OMA.PaperStrongerBound.multiplier_le_six_of_squarefree_odd_part ho hs hn
  have h5 := multiplier_ne_five_of_squarefree_odd_part ho hs hn
  have h6' := multiplier_ne_six_of_squarefree_odd_part ho hs hn
  omega

/-- The index `a + 1` of every flat multiperfect number has at most two prime factors,
counted with multiplicity. -/
theorem cardFactors_exponent_succ_le_two {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : Ω (a + 1) ≤ 2 := by
  have hk0 : 0 < k := by
    obtain ⟨hpos, he⟩ := hn
    have hσ : 0 < σ 1 (2 ^ a * m) := sigma_pos 1 _ hpos.ne'
    have he' : σ 1 (2 ^ a * m) = k * (2 ^ a * m) := by simpa using he
    rw [he'] at hσ
    exact Nat.pos_of_mul_pos_right hσ
  have hk := multiplier_le_four_of_squarefree_odd_part ho hs hn
  have hcheck : ∀ j : Fin 5, 0 < j.val → dedekindHeight j.val ≤ 2 := by
    decide +kernel
  exact (cardFactors_exponent_succ_le hk0 ho hs hn).trans (hcheck ⟨k, by omega⟩ hk0)

end OMA.FlatAbundancyFour
