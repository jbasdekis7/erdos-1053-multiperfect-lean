import FormalConjecturesForMathlib.NumberTheory.PerfectNumber

/-!
# Odd perfect numbers and their triperfect doubles

For odd `u`, multiplicativity gives `σ 1 (2 * u) = 3 * σ 1 u`.
Doubling therefore maps the odd perfect numbers onto the triperfect
numbers congruent to two modulo four.

See Lemma 1 of G. L. Cohen and R. M. Sorli, [*On odd perfect numbers and even
3-perfect numbers*](https://math.colgate.edu/~integers/a6self/a6self.pdf),
Integers 12A (2012).
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.GuyOddPerfect

/-- For an odd natural number, doubling takes multiplier two to multiplier three. -/
theorem isPerfectFor_two_iff_triperfect_double {u : ℕ} (hu : Odd u) :
    Nat.IsPerfectFor u 1 2 ↔ Nat.IsPerfectFor (2 * u) 1 3 := by
  change (0 < u ∧ σ 1 u = 2 * u) ↔ (0 < 2 * u ∧ σ 1 (2 * u) = 3 * (2 * u))
  rw [isMultiplicative_sigma.map_mul_of_coprime hu.coprime_two_left, show σ 1 2 = 3 by decide]
  omega

/-- Cohen and Sorli's Lemma 1, using Mathlib's predicate for perfect numbers. -/
theorem perfect_iff_triperfect_double {u : ℕ} (hu : Odd u) :
    Nat.Perfect u ↔ Nat.IsPerfectFor (2 * u) 1 3 := by
  rw [← isPerfectFor_two_iff_triperfect_double hu]
  simpa [Nat.IsPerfectFor, hu.pos, sigma_one_apply] using
    Nat.perfect_iff_sum_divisors_eq_two_mul hu.pos

/-- The triperfect numbers congruent to two modulo four are exactly the doubles of odd
perfect numbers. -/
theorem image_double_odd_perfect :
    (fun u : ℕ => 2 * u) '' {u | Odd u ∧ Nat.Perfect u} =
      {n | Nat.IsPerfectFor n 1 3 ∧ n % 4 = 2} := by
  ext n
  constructor
  · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
    refine ⟨(perfect_iff_triperfect_double hu).mp hp, ?_⟩
    change (2 * u) % (2 * 2) = 2
    rw [Nat.mul_mod_mul_left, Nat.odd_iff.mp hu, Nat.mul_one]
  · rintro ⟨htri, hmod⟩
    have hu : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
    have hn : 2 * (n / 2) = n := by omega
    refine ⟨n / 2, ⟨hu, (perfect_iff_triperfect_double hu).mpr ?_⟩, hn⟩
    simpa only [hn] using htri

/-- Finiteness of all triperfect numbers implies finiteness of the odd perfect numbers. -/
theorem finite_odd_perfect_of_finite_triperfect
    (h : {n : ℕ | Nat.IsPerfectFor n 1 3}.Finite) :
    {u : ℕ | Odd u ∧ Nat.Perfect u}.Finite := by
  apply (Set.finite_image_iff (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)).injOn).mp
  rw [image_double_odd_perfect]
  exact h.subset fun _ hn => hn.1

end OMA.GuyOddPerfect
