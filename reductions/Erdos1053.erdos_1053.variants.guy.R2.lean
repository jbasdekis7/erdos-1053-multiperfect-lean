import FormalConjectures.ErdosProblems.«1053»

/-!
# Repeated prime powers in multiperfect numbers

A bound on the full powers of repeated primes yields a finite family.
At bound eight, 120 is the unique member with multiplier at least three.
-/

-- Credit: @jbasdekis7

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R2

/-- For fixed multiplicity, the primes occurring at least twice are bounded. -/
def H1 : Prop :=
  ∀ k ≥ 3, ∃ B : ℕ, ∀ n, Nat.IsPerfectFor n 1 k →
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ≤ B

/-- For fixed multiplicity, the exponents at any bounded set of primes are bounded. -/
def H2 : Prop :=
  ∀ k ≥ 3, ∀ B : ℕ, ∃ E : ℕ, ∀ n, Nat.IsPerfectFor n 1 k →
    ∀ p ∈ n.primeFactors, p ≤ B → n.factorization p ≤ E

lemma prime_dvd_succ_of_smaller_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hle : q ≤ p) (hd : p ∣ q + 1) : p ≤ 3 := by
  have hlow := Nat.le_of_dvd (Nat.succ_pos q) hd
  by_cases heq : q = p
  · subst q
    have hone : p ∣ 1 := by simpa using Nat.dvd_sub hd (dvd_refl p)
    exact (Nat.le_of_dvd Nat.one_pos hone).trans (by decide)
  · rcases hp.eq_two_or_odd with h | h <;>
      rcases hq.eq_two_or_odd with h' | h' <;> omega

/-- A largest prime divisor divides the divisor sum of some prime power in n.
If that power has exponent one, the largest prime is at most three. -/
lemma largest_prime_alternative {n P : ℕ} (hn : n ≠ 0) (hd : n ∣ σ 1 n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ P) :
    P ≤ 3 ∨ ∃ q ∈ n.primeFactors, 2 ≤ n.factorization q ∧ P ∣ σ 1 (q ^ n.factorization q) := by
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hsig := (Nat.dvd_of_mem_primeFactors hP).trans hd
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn] at hsig
  obtain ⟨q, hq, hterm⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hsig
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqpos := hqprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
  by_cases ha : 2 ≤ n.factorization q
  · exact Or.inr ⟨q, hq, ha, by simpa [sigma_one_apply_prime_pow hqprime] using hterm⟩
  · have he : n.factorization q = 1 := by omega
    have hsucc : P ∣ q + 1 := by simpa [he, Finset.sum_range_succ, Nat.add_comm] using hterm
    exact Or.inl (prime_dvd_succ_of_smaller_prime hprime hqprime (hmax q hq) hsucc)

lemma all_prime_powers_bounded {n B : ℕ} (hn : n ≠ 0) (hd : n ∣ σ 1 n)
    (hrep : ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q → q ^ n.factorization q ≤ B) :
    ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ max B (max 3 (B ^ 2)) := by
  intro p hp
  let P := n.primeFactors.max' ⟨p, hp⟩
  have hP : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hmax (q) (hq : q ∈ n.primeFactors) : q ≤ P := Finset.le_max' _ _ hq
  have hPbound : P ≤ max 3 (B ^ 2) := by
    rcases largest_prime_alternative hn hd hP hmax with h | ⟨q, hq, ha, hdq⟩
    · exact le_max_of_le_left h
    · have hpos := sigma_pos 1 (q ^ n.factorization q)
          (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)
      exact le_max_of_le_right <| (Nat.le_of_dvd hpos hdq).trans <|
        (sigma_le_pow_succ 1 _).trans (Nat.pow_le_pow_left (hrep q hq ha) 2)
  by_cases ha : 2 ≤ n.factorization p
  · exact le_max_of_le_left (hrep p hp ha)
  · have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
    have he : n.factorization p = 1 := by omega
    rw [he, pow_one]
    exact le_max_of_le_right ((hmax p hp).trans hPbound)

lemma divides_of_full_prime_powers {n m : ℕ} (hn : n ≠ 0)
    (hb : ∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ m) : n ∣ m := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd m n).mpr ?_
  intro p a hprime hpa
  cases a with
  | zero => simp
  | succ a =>
    have hpn : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero a)).trans hpa
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn⟩
    have he : a + 1 ≤ n.factorization p := (hprime.pow_dvd_iff_le_factorization hn).mp hpa
    exact (pow_dvd_pow p he).trans (hb p hmem)

/-- A bound on the full powers of repeated primes gives finiteness even when the
integer multiplier of the sum of divisors is allowed to vary. -/
lemma finite_of_repeated_prime_powers_bounded (B : ℕ) :
    {n : ℕ | 0 < n ∧ n ∣ σ 1 n ∧
      ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ^ n.factorization p ≤ B}.Finite := by
  let M := max B (max 3 (B ^ 2))
  refine (Set.finite_Iic M.factorial).subset ?_
  rintro n ⟨hn, hd, hrep⟩
  apply Nat.le_of_dvd (Nat.factorial_pos M)
  apply divides_of_full_prime_powers hn.ne'
  intro p hp
  exact Nat.dvd_factorial (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) <|
    all_prime_powers_bounded hn.ne' hd hrep p hp

lemma case_120 : Nat.IsPerfectFor 120 1 3 ∧
    ∀ p ∈ (120 : ℕ).primeFactors, 2 ≤ (120 : ℕ).factorization p →
      p ^ (120 : ℕ).factorization p ≤ 8 := by
  constructor
  · exact ⟨by decide, by decide⟩
  · intro p hp hrep
    have hprime := Nat.prime_of_mem_primeFactors hp
    have table : ∀ q ∈ (120 : ℕ).divisors, q.Prime → q ^ 2 ∣ 120 → q = 2 := by decide
    have heq := table p (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by decide⟩)
      hprime ((hprime.pow_dvd_iff_le_factorization (by decide : 120 ≠ 0)).mpr hrep)
    subst p
    have h4 : ¬ 4 ≤ (120 : ℕ).factorization 2 := fun h =>
      (by decide : ¬ (2 ^ 4 ∣ (120 : ℕ)))
        ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 120 ≠ 0)).mpr h)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show (120 : ℕ).factorization 2 ≤ 3 by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- If every full prime power with exponent at least two is at most eight,
the only solution with k ≥ 3 is 120. -/
lemma classify_through_eight {n k : ℕ} (hk : 3 ≤ k) (hn : Nat.IsPerfectFor n 1 k)
    (h8 : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ^ n.factorization p ≤ 8) :
    n = 120 ∧ k = 3 := by
  have heq : σ 1 n = k * n := by simpa using hn.2
  have hd : n ∣ σ 1 n := heq ▸ dvd_mul_left n k
  have tiny : ∀ t ∈ Finset.Icc 1 8, ∀ p ∈ (σ 1 t).divisors, p.Prime → p ≤ 7 := by decide
  have h840 : n ∣ 840 := by
    apply divides_of_full_prime_powers hn.1.ne'
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn.1.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hle : p ^ n.factorization p ≤ 8 := by
      by_cases ha : 2 ≤ n.factorization p
      · exact h8 p hp ha
      · have he : n.factorization p = 1 := by omega
        rw [he, pow_one]
        let P := n.primeFactors.max' ⟨p, hp⟩
        have hP : P ∈ n.primeFactors := Finset.max'_mem _ _
        have hmax (q) (hq : q ∈ n.primeFactors) : q ≤ P := Finset.le_max' _ _ hq
        apply (hmax p hp).trans
        rcases largest_prime_alternative hn.1.ne' hd hP hmax with h | ⟨q, hq, ha, hdiv⟩
        · omega
        · have hqpos := pow_pos (Nat.prime_of_mem_primeFactors hq).pos (n.factorization q)
          have ht := Finset.mem_Icc.mpr ⟨hqpos, h8 q hq ha⟩
          have hm := Nat.mem_divisors.mpr ⟨hdiv, (sigma_pos 1 _ hqpos.ne').ne'⟩
          exact (tiny _ ht _ hm (Nat.prime_of_mem_primeFactors hP)).trans (by decide)
    have all8 : ∀ t ∈ Finset.Icc 1 8, t ∣ (840 : ℕ) := by decide
    exact all8 _ (Finset.mem_Icc.mpr ⟨pow_pos hprime.pos _, hle⟩)
  have table : ∀ t ∈ (840 : ℕ).divisors, t ∣ σ 1 t → 3 * t ≤ σ 1 t → t = 120 := by decide
  have h120 := table n (Nat.mem_divisors.mpr ⟨h840, by decide⟩) hd
    (heq ▸ Nat.mul_le_mul_right n hk)
  refine ⟨h120, ?_⟩
  rw [h120] at heq
  have hsum : σ 1 120 = 360 := by decide
  rw [hsum] at heq
  omega

theorem main : H1 → H2 → type_of% @Erdos1053.erdos_1053.variants.guy := by
  intro h1 h2 k hk
  obtain ⟨B, hB⟩ := h1 k hk
  obtain ⟨E, hE⟩ := h2 k hk B
  let T := (B + 1) ^ E
  refine (finite_of_repeated_prime_powers_bounded T).subset ?_
  intro n hn
  change Nat.IsPerfectFor n 1 k at hn
  have heq : σ 1 n = k * n := by simpa using hn.2
  refine ⟨hn.1, heq ▸ dvd_mul_left n k, ?_⟩
  intro p hp ha
  have hle := hB n hn p hp ha
  have hexp := hE n hn p hp hle
  exact (Nat.pow_le_pow_left (show p ≤ B + 1 by omega) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos B) hexp)

end OMA.R_Erdos1053_erdos_1053_variants_guy_R2
