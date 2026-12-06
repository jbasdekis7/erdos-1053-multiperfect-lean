import GuyTriperfectChains

/-!
# Common factors of a triperfect index and its Mersenne number

Write `t = a + 1` and `M_t = 2^t - 1`. For a triperfect number
`2^a * m` with odd squarefree `m`, the only index with `gcd(t, M_t) > 1`
is six. Its gcd is three and the number is 672.

The square-divisor restriction on `M_t` appears in Lemma 6(ii) of Cohen and
Sorli, *On odd perfect numbers and even 3-perfect numbers*. Here that
restriction and the proper-divisor theorem yield the index classification.
-/

namespace OMA.GuyH2

/-- Oddness of the Mersenne number lets us remove the full power of two
from the product identity at any multiplier. -/
theorem mersenne_dvd_multiplier_mul_odd_part {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : mersenne (a + 1) ∣ k * m := by
  have hd : mersenne (a + 1) ∣ k * (2 ^ a * m) := by
    rw [← squarefree_odd_part_product ho hs hn]
    exact dvd_mul_right _ _
  rw [Nat.mul_left_comm] at hd
  have hodd := mersenne_odd.mpr (Nat.succ_ne_zero a)
  exact (hodd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left hd

/-- Any prime whose square divides the Mersenne number divides the multiplier
when the odd part is squarefree. -/
theorem prime_dvd_multiplier_of_sq_dvd_mersenne {a m k r : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) (hr : r.Prime) (hd : r ^ 2 ∣ mersenne (a + 1)) :
    r ∣ k := by
  by_contra h
  have hc := (hr.coprime_iff_not_dvd.mpr h).pow_left 2
  have hm := hc.dvd_of_dvd_mul_left (hd.trans (mersenne_dvd_multiplier_mul_odd_part ho hs hn))
  exact (Nat.squarefree_iff_prime_squarefree.mp hs r hr) (by simpa only [pow_two] using hm)

private lemma two_pow_eq_one_iff (r d : ℕ) :
    (2 : ZMod r) ^ d = 1 ↔ r ∣ mersenne d := by
  rw [← ZMod.natCast_eq_zero_iff, mersenne, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

/-- Write `M_(d*r)` as `M_d` times a sum of `r` powers of `2^d`. If
`r ∣ M_d`, every summand is one modulo `r`, giving a second factor of
`r` at every multiple of `r * d`. This also holds for composite `r`. -/
theorem sq_dvd_mersenne_of_mul_dvd_index {r d t : ℕ} (hr : r ∣ mersenne d)
    (ht : r * d ∣ t) : r ^ 2 ∣ mersenne t := by
  have hpow := (two_pow_eq_one_iff r d).mpr hr
  have hsum : r ∣ ∑ i ∈ Finset.range r, ((2 : ℕ) ^ d) ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [hpow]
  have hlift : r ^ 2 ∣ mersenne (d * r) := by
    rw [mersenne, pow_mul, ← geom_sum_mul_of_one_le Nat.one_le_two_pow, pow_two]
    exact Nat.mul_dvd_mul hsum hr
  exact hlift.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (by rwa [Nat.mul_comm]))

/-- A prime `r > 3` and the order of two modulo `r` give an excluded
divisor of every passing index. -/
theorem triperfect_excludes_prime_mul_order {a m r : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) (hr : r.Prime) (hr₃ : 3 < r) :
    ¬ r * orderOf (2 : ZMod r) ∣ a + 1 := by
  intro ht
  have hd := (two_pow_eq_one_iff r _).mp (pow_orderOf_eq_one (2 : ZMod r))
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hr₃)
    (prime_dvd_multiplier_of_sq_dvd_mersenne ho hs hn hr (sq_dvd_mersenne_of_mul_dvd_index hd ht))

/-- The exact gcd of a passing index with its Mersenne number. -/
theorem triperfect_index_gcd {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) :
    (a + 1).gcd (mersenne (a + 1)) = if a + 1 = 6 then 3 else 1 := by
  split
  next h₆ =>
    rw [h₆]
    decide
  next h₆ =>
    by_contra hne
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hne
    have hrt := hd.trans (Nat.gcd_dvd_left _ _)
    have hrM := hd.trans (Nat.gcd_dvd_right _ _)
    have hord := orderOf_dvd_iff_pow_eq_one.mpr ((two_pow_eq_one_iff r _).mpr hrM)
    have hodd := (mersenne_odd.mpr (Nat.succ_ne_zero a)).of_dvd_nat hrM
    by_cases he : r = 3
    · subst r
      have h₂ := (order_of_prime_index_mersenne_factor Nat.prime_two Nat.prime_three
        (by decide : 3 ∣ mersenne 2)).1
      rw [h₂] at hord
      exact h₆ (triperfect_index_eq_of_not_mersenne_prime ho hs hn (by decide : 1 < 6)
        (by omega) (by decide))
    · have hr₃ : 3 < r := by
        obtain ⟨j, hj⟩ := hodd
        have := hr.two_le
        omega
      have : Fact r.Prime := ⟨hr⟩
      have hz : (2 : ZMod r) ≠ 0 := by
        intro h
        exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < r))
          ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h))
      have hcop : r.Coprime (r - 1) :=
        (Nat.coprime_self_sub_right hr.one_le).mpr r.coprime_one_right
      have hcopOrd := hcop.of_dvd_right (ZMod.orderOf_dvd_card_sub_one hz)
      exact triperfect_excludes_prime_mul_order ho hs hn hr hr₃
        (hcopOrd.mul_dvd_of_dvd_of_dvd hrt hord)

/-- Exactly one solution has nontrivial index gcd. It has index six,
odd part 21, and value `2^5 * 21 = 672`. -/
theorem triperfect_nontrivial_index_gcd_iff (a m : ℕ) :
    (Odd m ∧ Squarefree m ∧ Nat.IsPerfectFor (2 ^ a * m) 1 3 ∧
      1 < (a + 1).gcd (mersenne (a + 1))) ↔ a + 1 = 6 ∧ m = 21 := by
  constructor
  · rintro ⟨ho, hs, hn, hg⟩
    rw [triperfect_index_gcd ho hs hn] at hg
    have h₆ : a + 1 = 6 := by
      by_contra h
      simp [h] at hg
    have hm := tree_product_of_squarefree_odd_part (by decide) ho hs hn
    rw [h₆, show oddPrimeTreeProduct (mersenne 6) = 63 by decide +kernel,
      show oddPrimeTreeProduct 3 = 3 by decide +kernel] at hm
    exact ⟨h₆, by omega⟩
  · rintro ⟨ha, rfl⟩
    obtain rfl : a = 5 := by omega
    change Odd 21 ∧ Squarefree 21 ∧ Nat.IsPerfectFor 672 1 3 ∧ 1 < Nat.gcd 6 63
    exact ⟨by decide, by decide +kernel, ⟨by decide, by decide +kernel⟩, by decide⟩

/-- Under the two Mersenne-primality prerequisites for a semiprime index,
coprimality can be decided from the two factors alone. This includes `p = q`. -/
theorem coprime_semiprime_index_iff {p q : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) :
    (p * q).Coprime (mersenne (p * q)) ↔ p ≠ mersenne q ∧ q ≠ mersenne p := by
  have reduce {r s : ℕ} (hr : r.Prime) : r ∣ mersenne (r * s) ↔ r ∣ mersenne s := by
    have : Fact r.Prime := ⟨hr⟩
    rw [← two_pow_eq_one_iff, ← two_pow_eq_one_iff, pow_mul, ZMod.pow_card]
  have hqdiv : q ∣ mersenne (p * q) ↔ q ∣ mersenne p := by
    simpa only [Nat.mul_comm q p] using (reduce (s := p) hq.of_mersenne)
  rw [Nat.coprime_mul_iff_left, hp.of_mersenne.coprime_iff_not_dvd,
    hq.of_mersenne.coprime_iff_not_dvd, reduce hp.of_mersenne, hqdiv,
    Nat.prime_dvd_prime_iff_eq hp.of_mersenne hq, Nat.prime_dvd_prime_iff_eq hq.of_mersenne hp]

/-- No multiple of `d * M_d` passes when `d ≥ 3`. If `M_d` is prime,
`d * M_d` itself is a semiprime, since primality of `M_d` implies primality
of `d`. The result also applies to composite `M_d`. -/
theorem triperfect_excludes_index_mul_mersenne {a m d : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) (hd : 3 ≤ d) : ¬ d * mersenne d ∣ a + 1 := by
  intro ht
  have hdt := (dvd_mul_right d (mersenne d)).trans ht
  have hM := Nat.dvd_gcd ((dvd_mul_left (mersenne d) d).trans ht)
    (Nat.pow_sub_one_dvd_pow_sub_one 2 hdt)
  have hlarge : 3 < mersenne d := strictMono_mersenne (show 2 < d by omega)
  change mersenne d ∣ (a + 1).gcd (mersenne (a + 1)) at hM
  rw [triperfect_index_gcd ho hs hn] at hM
  split at hM
  · exact (Nat.not_dvd_of_pos_of_lt (by decide) hlarge) hM
  · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 1 < mersenne d)) hM

/-- Both pairs `(5,31)` and `(7,127)` meet the Mersenne-primality tests
on the proper divisors. Every multiple of either product is excluded. -/
theorem triperfect_excludes_155_and_889 :
    (mersenne 5).Prime ∧ (mersenne 31).Prime ∧ (mersenne 7).Prime ∧ (mersenne 127).Prime ∧
      ∀ a m, Odd m → Squarefree m → Nat.IsPerfectFor (2 ^ a * m) 1 3 →
        (¬ 155 ∣ a + 1) ∧ ¬ 889 ∣ a + 1 := by
  refine ⟨by decide, lucas_lehmer_sufficiency _ (by decide) (by norm_num),
    by decide, lucas_lehmer_sufficiency _ (by decide) (by norm_num), fun a m ho hs hn => ?_⟩
  exact ⟨triperfect_excludes_index_mul_mersenne ho hs hn (by decide : 3 ≤ 5),
    triperfect_excludes_index_mul_mersenne ho hs hn (by decide : 3 ≤ 7)⟩

end OMA.GuyH2
