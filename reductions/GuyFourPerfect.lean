import GuyTriperfectSmall

/-!
# Four-perfect multiples of three with squarefree odd part

Multiplying a triperfect number coprime to three by three gives a four-perfect
number. For a squarefree odd part divisible by three, division by three reverses
this construction and preserves the exponent of two. The six-exponent theorem
and the odd-prime tree formula then identify both solutions with 11-smooth index.

Broughan and Zhou use the correspondence in the proof of Theorem 3 of
[*Divisibility by 3 of Even Multiperfect Numbers of Abundancy 3 and 4*](https://cs.uwaterloo.ca/journals/JIS/VOL13/Broughan/broughan17d.pdf).
-/

open ArithmeticFunction OMA.GuyH2
open scoped ArithmeticFunction.sigma

namespace OMA.GuyFourPerfect

/-- For a number coprime to three, multiplication by three takes multiplier
three to multiplier four in both directions. -/
theorem triperfect_iff_fourperfect_three_mul {u : ℕ} (hu : Nat.Coprime 3 u) :
    Nat.IsPerfectFor u 1 3 ↔ Nat.IsPerfectFor (3 * u) 1 4 := by
  change (0 < u ∧ σ 1 u = 3 * u) ↔ (0 < 3 * u ∧ σ 1 (3 * u) = 4 * (3 * u))
  rw [isMultiplicative_sigma.map_mul_of_coprime hu, show σ 1 3 = 4 by decide]
  omega

/-- Dividing the odd part by three preserves the exponent of two and identifies
the squarefree four-perfect branch with the triperfect branch coprime to three. -/
theorem fourperfect_iff_triperfect_div_three {a m : ℕ} (hd : 3 ∣ m) :
    (Odd m ∧ Squarefree m ∧ Nat.IsPerfectFor (2 ^ a * m) 1 4) ↔
      Odd (m / 3) ∧ Squarefree (m / 3) ∧ Nat.Coprime 3 (m / 3) ∧
        Nat.IsPerfectFor (2 ^ a * (m / 3)) 1 3 := by
  obtain ⟨v, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left v (by decide : 0 < 3)]
  have lift (hc : Nat.Coprime 3 v) :
      Nat.IsPerfectFor (2 ^ a * v) 1 3 ↔ Nat.IsPerfectFor (2 ^ a * (3 * v)) 1 4 := by
    rw [mul_left_comm (2 ^ a) 3 v]
    exact triperfect_iff_fourperfect_three_mul
      (Nat.coprime_mul_iff_right.mpr ⟨(show Nat.Coprime 3 2 by decide).pow_right a, hc⟩)
  rw [Nat.odd_mul, Nat.squarefree_mul_iff]
  constructor
  · rintro ⟨⟨_, ho⟩, ⟨hc, _, hs⟩, hn⟩
    exact ⟨ho, hs, hc, (lift hc).mpr hn⟩
  · rintro ⟨ho, hs, hc, hn⟩
    exact ⟨⟨by decide, ho⟩, ⟨hc, Nat.prime_three.prime.squarefree, hs⟩, (lift hc).mp hn⟩

/-- The exact exponent and odd part of every four-perfect multiple of three
with squarefree odd part and all primes dividing the index `a + 1` at most 11. -/
theorem fourperfect_pairs_of_small_index_primes {a m : ℕ} :
    (Odd m ∧ Squarefree m ∧ 3 ∣ m ∧ (∀ p ∈ (a + 1).primeFactors, p ≤ 11) ∧
      Nat.IsPerfectFor (2 ^ a * m) 1 4) ↔
      (a = 8 ∧ m = 5388495) ∨ (a = 14 ∧ m = 9338595) := by
  constructor
  · rintro ⟨ho, hs, hd, hb, hn⟩
    obtain ⟨ho', hs', hc, hn'⟩ := (fourperfect_iff_triperfect_div_three hd).mp ⟨ho, hs, hn⟩
    have ha := (triperfect_exponents_of_small_index_primes hb).mp ⟨m / 3, ho', hs', hn'⟩
    have ht := tree_product_of_squarefree_odd_part (by decide) ho' hs' hn'
    rw [show oddPrimeTreeProduct 3 = 3 by decide +kernel, Nat.mul_div_cancel' hd] at ht
    rw [← ht] at hc ⊢
    revert hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro h
    have cert : Odd m ∧ Squarefree m ∧ 3 ∣ m ∧ (∀ p ∈ (a + 1).primeFactors, p ≤ 11) ∧
        dedekindHeight (mersenne (a + 1)) = a + dedekindHeight 4 ∧
        oddPrimeTreeProduct (mersenne (a + 1)) = oddPrimeTreeProduct 4 * m := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
    obtain ⟨ho, hs, hd, hb, ht⟩ := cert
    exact ⟨ho, hs, hd, hb, (squarefree_odd_part_iff_height_and_tree (by decide) ho hs).mpr ht⟩

/-- The two four-perfect numbers in this family are three times the triperfect
numbers 459818240 and 51001180160, respectively. -/
theorem fourperfect_numbers_of_small_index_primes {n : ℕ} :
    (∃ a m : ℕ, n = 2 ^ a * m ∧ Odd m ∧ Squarefree m ∧ 3 ∣ m ∧
      (∀ p ∈ (a + 1).primeFactors, p ≤ 11) ∧ Nat.IsPerfectFor n 1 4) ↔
      n = 1379454720 ∨ n = 153003540480 := by
  constructor
  · rintro ⟨a, m, rfl, h⟩
    rcases fourperfect_pairs_of_small_index_primes.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rintro (rfl | rfl)
    · exact ⟨8, 5388495, by decide,
        (fourperfect_pairs_of_small_index_primes (a := 8) (m := 5388495)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨14, 9338595, by decide,
        (fourperfect_pairs_of_small_index_primes (a := 14) (m := 9338595)).mpr (Or.inr ⟨rfl, rfl⟩)⟩

end OMA.GuyFourPerfect
