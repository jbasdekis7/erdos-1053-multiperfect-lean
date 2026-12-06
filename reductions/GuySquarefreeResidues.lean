import GuyTriperfect

/-!
# Prime residues in the squarefree odd part of a multiperfect number

In the divisor-sum product for `2 ^ a * m`, each prime `p ∣ m` with
`p % 3 = 2` contributes a factor of three through `p + 1`. Squarefreeness
allows at most one factor of three in `m` itself.
-/

open Finset

namespace OMA.GuyH2

/-- Valuing the squarefree product identity away from two removes the power
of two on the right. In particular this holds at every odd prime. -/
theorem squarefree_odd_part_valuation_away_two {a m k q : ℕ} (hq : q ≠ 2) (hk : 0 < k)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    (mersenne (a + 1)).factorization q + (∑ p ∈ m.primeFactors, (p + 1).factorization q) =
      k.factorization q + m.factorization q := by
  have hf : ∀ p ∈ m.primeFactors, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hpow : (2 : ℕ) ^ a ≠ 0 := by positivity
  have he := congrArg (fun x : ℕ => x.factorization q) (squarefree_odd_part_product ho hs hn)
  simpa only [Nat.factorization_mul (by positivity : mersenne (a + 1) ≠ 0)
    (Finset.prod_ne_zero_iff.mpr hf), Nat.factorization_mul hk.ne' (mul_ne_zero hpow hs.ne_zero),
    Nat.factorization_mul hpow hs.ne_zero, Finsupp.add_apply, Nat.factorization_prod_apply hf,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq, zero_add] using he

private lemma two_mod_three_iff (p : ℕ) : p % 3 = 2 ↔ 1 ≤ (p + 1).factorization 3 := by
  rw [← Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)]
  omega

/-- The multiplier bounds the number of distinct primes of the odd part
congruent to two modulo three. -/
theorem card_primeFactors_two_mod_three_le {a m k : ℕ} (hk : 0 < k)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    (m.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 1 + k.factorization 3 := by
  have hcard : (m.primeFactors.filter (fun p => p % 3 = 2)).card ≤
      ∑ p ∈ m.primeFactors, (p + 1).factorization 3 := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hp
    · exact (two_mod_three_iff p).mp hp
    · exact Nat.zero_le _
  have hval := squarefree_odd_part_valuation_away_two (q := 3) (by decide) hk ho hs hn
  have hm := hs.natFactorization_le_one 3
  omega

/-- At multiplier three each successor has at most two factors of three.
The two filtered cardinalities count its first and second factors separately. -/
theorem triperfect_residues_mod_three_powers {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) :
    (∀ p ∈ m.primeFactors, p % 27 ≠ 26) ∧
      (mersenne (a + 1)).factorization 3 + (m.primeFactors.filter (fun p => p % 3 = 2)).card +
        (m.primeFactors.filter (fun p => p % 9 = 8)).card = 1 + m.factorization 3 := by
  have hval := squarefree_odd_part_valuation_away_two (q := 3) (by decide) (by decide) ho hs hn
  rw [Nat.prime_three.factorization_self] at hval
  have hle (p : ℕ) (hp : p ∈ m.primeFactors) : (p + 1).factorization 3 ≤ 2 := by
    have hsum := Finset.single_le_sum (f := fun r : ℕ => (r + 1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp
    have hm := hs.natFactorization_le_one 3
    omega
  constructor
  · intro p hp hmod
    have hd : 3 ^ 3 ∣ p + 1 := by
      change 27 ∣ p + 1
      omega
    have hlo := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hd
    exact (by decide : ¬ 3 ≤ 2) (hlo.trans (hle p hp))
  · have hsplit : (∑ p ∈ m.primeFactors, (p + 1).factorization 3) =
        (m.primeFactors.filter (fun p => p % 3 = 2)).card +
        (m.primeFactors.filter (fun p => p % 9 = 8)).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h₁ := two_mod_three_iff p
      have h₂ : p % 9 = 8 ↔ 2 ≤ (p + 1).factorization 3 := by
        rw [← Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)]
        change p % 9 = 8 ↔ 9 ∣ p + 1
        omega
      have hb := hle p hp
      split_ifs <;> omega
    rw [add_assoc, ← hsplit]
    exact hval

end OMA.GuyH2
