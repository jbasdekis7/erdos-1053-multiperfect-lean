import GuyTriperfect

/-!
# Triperfect numbers with small prime factors in the exponent plus one

The general height bound reduces the case of an 11-smooth index to a finite
check. The two large primes at index 49 have short Lucas certificates. The
factorizations at that index also appear in Cohen and Sorli, *On odd perfect
numbers and even 3-perfect numbers*, Integers 12A (2012), case 4(i).
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega

namespace OMA.GuyH2

private lemma lucas_of_factors {n a : ℕ} (s : List ℕ) (hs : s.prod = n - 1)
    (hp : ∀ q ∈ s, q.Prime) (h1 : (a : ZMod n) ^ (n - 1) = 1)
    (h2 : ∀ q ∈ s, (a : ZMod n) ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  apply lucas_primality n a h1
  intro q hq hd
  obtain ⟨r, hr, hdq⟩ := hq.prime.dvd_prod_iff.mp (hs.symm ▸ hd : q ∣ s.prod)
  exact h2 q (((Nat.prime_dvd_prime_iff_eq hq (hp r hr)).mp hdq).symm ▸ hr)

local macro "lucas_certificate " a:term "," xs:term : tactic =>
  `(tactic|
    (apply lucas_of_factors (a := $a) $xs (by decide)
     · simp only [List.forall_mem_cons]
       repeat' apply And.intro
       all_goals first | assumption | exact List.forall_mem_nil _ | norm_num1
     · reduce_mod_char
     · simp only [List.forall_mem_cons]
       repeat' apply And.intro
       all_goals first | exact List.forall_mem_nil _ | (reduce_mod_char <;> decide)))

private lemma large_root : Nat.Prime 4432676798593 := by
  lucas_certificate 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419]

private lemma large_child : Nat.Prime 201485309027 := by
  have h₁ : Nat.Prime 6296415907 := by lucas_certificate 3, [2, 3, 11, 127, 751183]
  have h₂ : Nat.Prime 100742654513 := by lucas_certificate 3, [2, 2, 2, 2, 6296415907]
  lucas_certificate 2, [2, 100742654513]

private lemma height_at_forty_nine : 50 < dedekindHeight (mersenne 49) := by
  have lower {e n : ℕ} (h : 2 ^ e < n) : e < dedekindHeight n :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_le (le_two_pow_dedekindHeight n))
  have h₁ := lower (by decide : 2 ^ 12 < 7589)
  have h₂ := lower (by decide : 2 ^ 21 < 2212471)
  rw [show mersenne 49 = 127 * 4432676798593 by decide,
    dedekindHeight_mul (by decide : 127 ≠ 0) large_root.ne_zero,
    dedekindHeight_odd_prime large_root (by decide),
    show 4432676798593 + 1 = 22 * 201485309027 by decide,
    dedekindHeight_mul (by decide : 22 ≠ 0) large_child.ne_zero,
    dedekindHeight_odd_prime large_child (by decide),
    show 201485309027 + 1 = 12 * 7589 * 2212471 by decide,
    dedekindHeight_mul (by decide : 12 * 7589 ≠ 0) (by decide : 2212471 ≠ 0),
    dedekindHeight_mul (by decide : 12 ≠ 0) (by decide : 7589 ≠ 0),
    show dedekindHeight 127 = 7 by decide +kernel, show dedekindHeight 22 = 5 by decide +kernel,
    show dedekindHeight 12 = 4 by decide +kernel]
  omega

/-- No triperfect number with squarefree odd part and 11-smooth index has
exponent greater than 14, however many odd primes divide the number. -/
theorem triperfect_exponent_le_fourteen_of_small_index_primes {a m : ℕ}
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3)
    (hb : ∀ p ∈ (a + 1).primeFactors, p ≤ 11) : a ≤ 14 := by
  by_contra! ha
  have hthree : dedekindHeight 3 = 2 := by decide +kernel
  have hmax := exponent_succ_le_of_index_primes_le (by decide) (by decide) ho hs hn hb
  have hcount := cardFactors_exponent_succ_le (by decide) ho hs hn
  rw [hthree] at hmax hcount
  have indices : ∀ t ∈ Finset.Icc 16 121, (∀ p ∈ t.primeFactors, p ≤ 11) → Ω t ≤ 2 →
      t = 21 ∨ t = 25 ∨ t = 35 ∨ t = 49 ∨ 11 ∣ t := by decide +kernel
  have hh : dedekindHeight (mersenne (a + 1)) = (a + 1) + 1 := by
    simpa only [hthree] using mersenne_height_of_squarefree_odd_part (by decide) ho hs hn
  rcases indices (a + 1) (Finset.mem_Icc.mpr ⟨by omega, hmax⟩) hb hcount with h | h | h | h | h
  · have hd := ((exists_triperfect_squarefree_odd_part_iff a).mp ⟨m, ho, hs, hn⟩).2.1
    rw [h] at hd
    exact (by decide +kernel : ¬ 3 ∣ oddPrimeTreeProduct (mersenne 21)) hd
  · rw [h] at hh
    exact (by decide +kernel : dedekindHeight (mersenne 25) ≠ 26) hh
  · rw [h] at hh
    exact (by decide +kernel : dedekindHeight (mersenne 35) ≠ 36) hh
  · rw [h] at hh
    exact (Nat.ne_of_gt height_at_forty_nine) hh
  · have := triperfect_index_eq_of_not_mersenne_prime ho hs hn (by decide : 1 < 11) h
      (by norm_num [mersenne])
    omega

/-- The exponent test identifies all six exponents in the 11-smooth-index
family. In particular, the bound 14 is attained. -/
theorem triperfect_exponents_of_small_index_primes {a : ℕ}
    (hb : ∀ p ∈ (a + 1).primeFactors, p ≤ 11) :
    (∃ m, Odd m ∧ Squarefree m ∧ Nat.IsPerfectFor (2 ^ a * m) 1 3) ↔
      a ∈ ({3, 5, 8, 9, 13, 14} : Finset ℕ) := by
  by_cases ha : a ≤ 14
  · rw [exists_triperfect_squarefree_odd_part_iff]
    have table : ∀ j ∈ Finset.range 15,
        (dedekindHeight (mersenne (j + 1)) = j + 2 ∧
          3 ∣ oddPrimeTreeProduct (mersenne (j + 1)) ∧
          Squarefree (oddPrimeTreeProduct (mersenne (j + 1)) / 3)) ↔
          j ∈ ({3, 5, 8, 9, 13, 14} : Finset ℕ) := by decide +kernel
    exact table a (Finset.mem_range.mpr (by omega))
  · constructor
    · rintro ⟨m, ho, hs, hn⟩
      exact (ha (triperfect_exponent_le_fourteen_of_small_index_primes ho hs hn hb)).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

end OMA.GuyH2
