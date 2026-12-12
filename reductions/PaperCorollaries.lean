import GuyFourPerfect
import GuySmallPrimeCover

/-!
# Corollaries for the paper on flat multiperfect numbers

Three consequences of the archive's theorems, stated for `n = 2^a * m` with `m`
odd and squarefree and `σ(n) = k n`. As in the archive, `a = 0` and `m = 1` are
allowed.

* The weight bound `F(k) < 8` excludes `k = 8`, since `F(8) = 8`.
* A flat four-perfect number has `3 ∣ m`. Dividing by three gives a flat
  triperfect number coprime to three with the same exponent, so `a` is even.
* The height inequality `Ω(a+1) ≤ D(k)` and `k ≤ 9` give `Ω(a+1) ≤ 4`, since
  `D(k) ≤ 4` for `1 ≤ k ≤ 9`.
-/

open ArithmeticFunction OMA.GuyH2
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega

namespace OMA.PaperCorollaries

/-- Every flat multiperfect number has multiplier at most seven or exactly nine. -/
theorem multiplier_le_seven_or_eq_nine_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≤ 7 ∨ k = 9 := by
  have hw := multiplierWeight_lt_eight_of_squarefree_odd_part ho hs hn
  have hk := multiplier_le_nine_of_squarefree_odd_part ho hs hn
  have hcheck : ∀ j : Fin 10, multiplierWeight j.val < 8 → j.val ≤ 7 ∨ j.val = 9 := by
    decide +kernel
  exact hcheck ⟨k, by omega⟩ hw

/-- No flat multiperfect number has multiplier eight. -/
theorem multiplier_ne_eight_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≠ 8 := by
  rcases multiplier_le_seven_or_eq_nine_of_squarefree_odd_part ho hs hn with h | h <;> omega

/-- The exponent of two in every flat four-perfect number is even. -/
theorem fourperfect_even_exponent {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 4) : Even a := by
  have hd := OMA.GuySmallPrimeCover.three_dvd_of_fourperfect ho hs hn
  obtain ⟨ho', hs', hc, hn'⟩ :=
    (OMA.GuyFourPerfect.fourperfect_iff_triperfect_div_three hd).mp ⟨ho, hs, hn⟩
  exact OMA.GuySmallPrimeCover.triperfect_even_exponent_of_three_not_dvd ho' hs'
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hc) hn'

/-- The index `a + 1` of every flat multiperfect number has at most four prime
factors, counted with multiplicity. -/
theorem cardFactors_exponent_succ_le_four {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : Ω (a + 1) ≤ 4 := by
  have hk0 : 0 < k := by
    obtain ⟨hpos, he⟩ := hn
    have hσ : 0 < σ 1 (2 ^ a * m) := sigma_pos 1 _ hpos.ne'
    have he' : σ 1 (2 ^ a * m) = k * (2 ^ a * m) := by simpa using he
    rw [he'] at hσ
    exact Nat.pos_of_mul_pos_right hσ
  have hk := multiplier_le_nine_of_squarefree_odd_part ho hs hn
  have hcheck : ∀ j : Fin 10, 0 < j.val → dedekindHeight j.val ≤ 4 := by
    decide +kernel
  exact (cardFactors_exponent_succ_le hk0 ho hs hn).trans (hcheck ⟨k, by omega⟩ hk0)

end OMA.PaperCorollaries
