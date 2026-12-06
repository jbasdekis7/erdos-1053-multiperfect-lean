import FormalConjecturesForMathlib.NumberTheory.PerfectNumber
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Multiperfect numbers with few repeated odd primes

Let `S` be the odd primes whose squares divide a positive integer `n`, and put
`W = ∏ p ∈ S, p / (p - 1)`. If `σ 1 n = k * n`, then
`k ≤ (2 * W * exp (4 * W)) ^ 2`. This gives the Erdős 1053 little-o relation
on each family with bounded `W`, in particular when the cardinality of `S` is bounded.

The proof applies a completely multiplicative weight to the divisor-sum equation.
It fixes the primes in `insert 2 S` and takes every other prime to its predecessor.
The exceptional single-prime factors have distinct half-successors supported on
`insert 2 S`. Their reciprocal sum is bounded by the finite Euler product `2 * W`.
-/

open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.sigma

namespace OMA.GuyH2

/-- The distinct odd primes occurring to exponent at least two in `n`. -/
def repeatedOddPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => Odd p ∧ 2 ≤ n.factorization p

/-- For positive `n`, membership amounts to being an odd prime whose square divides `n`. -/
theorem mem_repeatedOddPrimes {n p : ℕ} (hn : n ≠ 0) :
    p ∈ repeatedOddPrimes n ↔ p.Prime ∧ Odd p ∧ p ^ 2 ∣ n := by
  constructor
  · intro h
    obtain ⟨hp, ho, he⟩ := mem_filter.mp h
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact ⟨hprime, ho, (hprime.pow_dvd_iff_le_factorization hn).2 he⟩
  · rintro ⟨hp, ho, hd⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd, hn⟩, ho,
      (hp.pow_dvd_iff_le_factorization hn).1 hd⟩

private noncomputable def eulerFactor (p : ℕ) : ℝ := (p : ℝ) / (p - 1)

/-- The product of `p / (p - 1)` over the repeated odd primes of `n`. -/
noncomputable def repeatedOddPrimeProduct (n : ℕ) : ℝ :=
  ∏ p ∈ repeatedOddPrimes n, (p : ℝ) / (p - 1)

private lemma one_le_eulerFactor {p : ℕ} (hp : p.Prime) : 1 ≤ eulerFactor p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [eulerFactor, le_div_iff₀ (sub_pos.mpr h)]
  linarith

private lemma repeated_prime {n p : ℕ} (hp : p ∈ repeatedOddPrimes n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

private lemma repeated_product_pos (n : ℕ) : 0 < repeatedOddPrimeProduct n :=
  zero_lt_one.trans_le (one_le_prod fun _ hp => one_le_eulerFactor (repeated_prime hp))

/-- Each repeated odd prime contributes at most `3 / 2` to the Euler product. -/
theorem repeatedOddPrimeProduct_le_pow_card (n : ℕ) :
    repeatedOddPrimeProduct n ≤ (3 / 2 : ℝ) ^ (repeatedOddPrimes n).card := by
  classical
  calc
    _ ≤ ∏ _p ∈ repeatedOddPrimes n, (3 / 2 : ℝ) := by
      apply prod_le_prod (fun p hp => (one_le_eulerFactor (repeated_prime hp)).trans' zero_le_one)
      intro p hp
      have htwo := (repeated_prime hp).two_le
      obtain ⟨j, hj⟩ := (mem_filter.mp hp).2.1
      have hthree : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      change (p : ℝ) / (p - 1) ≤ 3 / 2
      rw [div_le_iff₀ (by linarith)]
      linarith
    _ = _ := prod_const _

private def weight (s : Finset ℕ) : ℕ →*₀ ℕ where
  toFun n := if n = 0 then 0 else (n.primeFactorsList.map fun p => if p ∈ s then p else p - 1).prod
  map_zero' := rfl
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simpa [hx, hy] using
      ((Nat.perm_primeFactorsList_mul hx hy).map fun p => if p ∈ s then p else p - 1).prod_eq

private lemma weight_prime (s : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    weight s p = if p ∈ s then p else p - 1 := by
  simp [weight, hp.ne_zero, Nat.primeFactorsList_prime hp]

private lemma weight_bounds {s : Finset ℕ} (h₂ : 2 ∈ s) (n : ℕ) :
    weight s n ≤ n ∧ n ≤ weight s n ^ 2 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    rw [weight_prime s hp]
    split_ifs with h
    · exact ⟨le_rfl, le_self_pow₀ hp.one_le (by decide)⟩
    · have htwo := hp.two_le
      have hne : p ≠ 2 := fun he => h (he ▸ h₂)
      have hmul := Nat.mul_le_mul_left (p - 1) (by omega : 2 ≤ p - 1)
      rw [pow_two]
      omega
  | mul x y hx hy =>
    rw [map_mul, mul_pow]
    exact ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩

private lemma weight_pos {s : Finset ℕ} (h₂ : 2 ∈ s) {n : ℕ} (hn : 0 < n) :
    0 < weight s n := by
  have h := (weight_bounds h₂ n).2
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at h
  omega

-- One prime outside s already costs at least one unit of weight.
private lemma weight_lt_of_not_factored {s : Finset ℕ} (h₂ : 2 ∈ s) {n : ℕ}
    (hn : n ≠ 0) (hout : n ∉ Nat.factoredNumbers s) : weight s n < n := by
  rw [Nat.mem_factoredNumbers'] at hout
  push Not at hout
  obtain ⟨p, hp, ⟨c, hc⟩, hps⟩ := hout
  have hcpos : 0 < c := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hc
    exact hn hc
  rw [hc, map_mul, weight_prime s hp, if_neg hps]
  exact (Nat.mul_le_mul_left _ (weight_bounds h₂ c).1).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp.pos Nat.one_pos) hcpos)

-- Sum the reciprocal on positive integers with prime factors in a fixed finite set.
private lemma reciprocal_sum_le_euler_product {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ b ∈ t, b ∈ Nat.factoredNumbers s) :
    (∑ b ∈ t, (b : ℝ)⁻¹) ≤ ∏ p ∈ s, eulerFactor p := by
  classical
  let f : ℕ →* ℝ := (invMonoidHom : ℝ →* ℝ).comp (Nat.castRingHom ℝ).toMonoidHom
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hf s).2
  change HasSum (fun b : Nat.factoredNumbers s => ((b : ℕ) : ℝ)⁻¹)
    (∏ p ∈ s with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹) at he
  rw [filter_true_of_mem hs] at he
  rw [← sum_subtype_of_mem (fun b : ℕ => (b : ℝ)⁻¹) ht]
  apply (sum_le_hasSum _ (fun _ _ => by positivity) he).trans_eq
  apply prod_congr rfl
  intro p hp
  have hne : (p : ℝ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
  rw [show 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p by field_simp]
  exact inv_div _ _

-- The factor left by the full power p^e after dividing the weighted sigma identity.
private noncomputable def localRatio (s : Finset ℕ) (p e : ℕ) : ℝ :=
  (weight s (σ 1 (p ^ e)) : ℝ) / weight s (p ^ e)

private lemma localRatio_nonneg (s : Finset ℕ) (p e : ℕ) : 0 ≤ localRatio s p e := by
  unfold localRatio
  positivity

private lemma weight_multiplier_eq_prod {s : Finset ℕ} (h₂ : 2 ∈ s) {n k : ℕ}
    (hn : Nat.IsPerfectFor n 1 k) :
    (weight s k : ℝ) = ∏ p ∈ n.primeFactors, localRatio s p (n.factorization p) := by
  have he : σ 1 n = k * n := by simpa using hn.2
  have hsigma : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn.1.ne',
      Nat.prod_factorization_eq_prod_primeFactors]
  have hnum : (∏ p ∈ n.primeFactors, weight s (σ 1 (p ^ n.factorization p))) =
      weight s k * weight s n := by rw [← map_prod, ← hsigma, he, map_mul]
  have hden : (∏ p ∈ n.primeFactors, weight s (p ^ n.factorization p)) = weight s n := by
    rw [← map_prod, ← Nat.prod_primeFactors_pow_factorization hn.1.ne']
  unfold localRatio
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hnum, hden, Nat.cast_mul,
    mul_div_cancel_right₀ _ (by exact_mod_cast (weight_pos h₂ hn.1).ne')]

private lemma localRatio_fixed_le {s : Finset ℕ} (h₂ : 2 ∈ s) {p : ℕ}
    (hp : p.Prime) (hps : p ∈ s) (e : ℕ) : localRatio s p e ≤ eulerFactor p := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  calc
    _ ≤ (σ 1 (p ^ e) : ℝ) / (p : ℝ) ^ e := by
      rw [localRatio, map_pow (weight s) p e, weight_prime s hp, if_pos hps, Nat.cast_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (weight_bounds h₂ _).1) (by positivity)
    _ ≤ eulerFactor p := by
      rw [sigma_one_apply_prime_pow hp, Nat.cast_sum, eulerFactor,
        div_le_div_iff₀ (by positivity) (sub_pos.mpr hp₁)]
      simp only [Nat.cast_pow]
      rw [geom_sum_mul, pow_succ]
      linarith [mul_comm ((p : ℝ) ^ e) p]

private def halfSucc (p : ℕ) : ℕ := (p + 1) / 2

private lemma twice_halfSucc {p : ℕ} (ho : Odd p) : p + 1 = 2 * halfSucc p := by
  obtain ⟨i, hi⟩ := ho
  unfold halfSucc
  omega

private lemma singleRatio_eq {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hps : p ∉ s) :
    localRatio s p 1 = (weight s (p + 1) : ℝ) / ((p : ℝ) - 1) := by
  have he : σ 1 (p ^ 1) = p + 1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [sum_range_succ, add_comm]
  rw [localRatio, he, pow_one, weight_prime s hp, if_neg hps, Nat.cast_sub hp.one_le, Nat.cast_one]

-- If b = (p+1)/2 has a prime factor outside s, then F(p+1) = 2 F(b) ≤ 2(b-1) = F(p).
private lemma singleRatio_le_one {s : Finset ℕ} (h₂ : 2 ∈ s) {p : ℕ}
    (hp : p.Prime) (hps : p ∉ s) (hout : halfSucc p ∉ Nat.factoredNumbers s) :
    localRatio s p 1 ≤ 1 := by
  have ho := hp.odd_of_ne_two (fun e => hps (e ▸ h₂))
  have he := twice_halfSucc ho
  have hw := weight_lt_of_not_factored h₂ (by omega : halfSucc p ≠ 0) hout
  have hnat : weight s (p + 1) ≤ p - 1 := by
    rw [he, map_mul, weight_prime s Nat.prime_two, if_pos h₂]
    omega
  rw [singleRatio_eq hp hps, div_le_one (sub_pos.mpr (by exact_mod_cast hp.one_lt))]
  calc
    _ ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = _ := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]

private lemma singleRatio_le_exp {s : Finset ℕ} (h₂ : 2 ∈ s) {p : ℕ}
    (hp : p.Prime) (hps : p ∉ s) :
    localRatio s p 1 ≤ Real.exp (2 * (halfSucc p : ℝ)⁻¹) := by
  have ho := hp.odd_of_ne_two (fun e => hps (e ▸ h₂))
  have he := twice_halfSucc ho
  have hp₂ := hp.two_le
  have hb : (2 : ℝ) ≤ halfSucc p := by exact_mod_cast (show 2 ≤ halfSucc p by omega)
  have he' : (p : ℝ) + 1 = 2 * (halfSucc p : ℝ) := by exact_mod_cast he
  calc
    _ ≤ ((p : ℝ) + 1) / (p - 1) := by
      rw [singleRatio_eq hp hps]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (weight_bounds h₂ (p + 1)).1)
        (by linarith)
    _ = (halfSucc p : ℝ) / (halfSucc p - 1) := by
      apply (div_eq_div_iff (by linarith) (by linarith)).2
      nlinarith
    _ ≤ 2 * (halfSucc p : ℝ)⁻¹ + 1 := by
      rw [← div_eq_mul_inv, div_add_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    _ ≤ _ := Real.add_one_le_exp _

private lemma prod_singleRatio_le {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (h₂ : 2 ∈ s) (ht : ∀ p ∈ t, p.Prime ∧ p ∉ s) :
    (∏ p ∈ t, localRatio s p 1) ≤ Real.exp (2 * ∏ p ∈ s, eulerFactor p) := by
  classical
  let u := t.filter fun p => halfSucc p ∈ Nat.factoredNumbers s
  have hodd {p : ℕ} (hp : p ∈ u) : Odd p := by
    obtain ⟨hprime, hps⟩ := ht p (mem_filter.mp hp).1
    exact hprime.odd_of_ne_two fun e => hps (e ▸ h₂)
  have hinj : Set.InjOn halfSucc u := by
    intro p hp q hq he
    have h₁ := twice_halfSucc (hodd hp)
    have h₂' := twice_halfSucc (hodd hq)
    omega
  have himage : ∀ b ∈ u.image halfSucc, b ∈ Nat.factoredNumbers s := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hp).2
  calc
    _ ≤ ∏ p ∈ u, localRatio s p 1 := by
      apply prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => localRatio_nonneg s p 1)
      intro p hp hpu
      exact singleRatio_le_one h₂ (ht p hp).1 (ht p hp).2 (fun h => hpu (mem_filter.mpr ⟨hp, h⟩))
    _ ≤ ∏ p ∈ u, Real.exp (2 * (halfSucc p : ℝ)⁻¹) := by
      apply prod_le_prod fun p _ => localRatio_nonneg s p 1
      intro p hp
      obtain ⟨hprime, hps⟩ := ht p (mem_filter.mp hp).1
      exact singleRatio_le_exp h₂ hprime hps
    _ = Real.exp (2 * ∑ b ∈ u.image halfSucc, (b : ℝ)⁻¹) := by
      rw [← Real.exp_sum, sum_image hinj, mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (reciprocal_sum_le_euler_product hs himage) (by norm_num))

-- Split off all powers at the fixed primes. Enlarging their product to all of s
-- also covers odd n, for which 2 is fixed but absent from the factorization.
private lemma weight_multiplier_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h₂ : 2 ∈ s)
    {n k : ℕ} (hn : Nat.IsPerfectFor n 1 k)
    (hsingle : ∀ p ∈ n.primeFactors, p ∉ s → n.factorization p = 1) :
    (weight s k : ℝ) ≤ (∏ p ∈ s, eulerFactor p) * Real.exp (2 * ∏ p ∈ s, eulerFactor p) := by
  let r := fun p => localRatio s p (n.factorization p)
  have hfixed : (∏ p ∈ n.primeFactors ∩ s, r p) ≤ ∏ p ∈ s, eulerFactor p := by
    calc
      _ ≤ ∏ p ∈ n.primeFactors ∩ s, eulerFactor p := by
        apply prod_le_prod (fun p _ => localRatio_nonneg s p _)
        intro p hp
        have hps := (mem_inter.mp hp).2
        exact localRatio_fixed_le h₂ (hs p hps) hps _
      _ ≤ _ := prod_le_prod_of_subset_of_one_le inter_subset_right
        (fun p hp => zero_le_one.trans (one_le_eulerFactor (hs p (mem_inter.mp hp).2)))
        (fun p hp _ => one_le_eulerFactor (hs p hp))
  have hsing : (∏ p ∈ n.primeFactors \ s, r p) ≤ Real.exp (2 * ∏ p ∈ s, eulerFactor p) := by
    calc
      _ = ∏ p ∈ n.primeFactors \ s, localRatio s p 1 := by
        apply prod_congr rfl
        intro p hp
        change localRatio s p (n.factorization p) = localRatio s p 1
        rw [hsingle p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2]
      _ ≤ _ := prod_singleRatio_le hs h₂ fun _ hp =>
        ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  rw [weight_multiplier_eq_prod h₂ hn, ← prod_inter_mul_prod_sdiff n.primeFactors s r]
  exact mul_le_mul hfixed hsing (prod_nonneg fun p _ => localRatio_nonneg s p _)
    (zero_le_one.trans (one_le_prod fun p hp => one_le_eulerFactor (hs p hp)))

/-- A quantitative bound on the multiplier of every positive multiperfect number.
The right side depends only on the Euler product of its repeated odd primes. -/
theorem multiplier_le_of_repeated_odd_primes {n k : ℕ} (hn : Nat.IsPerfectFor n 1 k) :
    (k : ℝ) ≤ (2 * repeatedOddPrimeProduct n * Real.exp (4 * repeatedOddPrimeProduct n)) ^ 2 := by
  let s := insert 2 (repeatedOddPrimes n)
  have h₂ : 2 ∈ s := mem_insert_self ..
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := by
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact repeated_prime h
  have hsingle (p : ℕ) (hp : p ∈ n.primeFactors) (hps : p ∉ s) : n.factorization p = 1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have ho := hprime.odd_of_ne_two (fun e => hps (e ▸ h₂))
    have hpos := hprime.factorization_pos_of_dvd hn.1.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hsmall : ¬ 2 ≤ n.factorization p := fun he =>
      hps (mem_insert_of_mem (mem_filter.mpr ⟨hp, ho, he⟩))
    omega
  have hprod : (∏ p ∈ s, eulerFactor p) = 2 * repeatedOddPrimeProduct n := by
    have hnot : 2 ∉ repeatedOddPrimes n := fun h => (by decide : ¬ Odd 2) (mem_filter.mp h).2.1
    rw [show s = insert 2 (repeatedOddPrimes n) from rfl, prod_insert hnot,
      show eulerFactor 2 = 2 by norm_num [eulerFactor]]
    rfl
  have hw := weight_multiplier_le hs h₂ hn hsingle
  rw [hprod, show 2 * (2 * repeatedOddPrimeProduct n) = 4 * repeatedOddPrimeProduct n by ring] at hw
  calc
    (k : ℝ) ≤ (weight s k : ℝ) ^ 2 := by exact_mod_cast (weight_bounds h₂ k).2
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2

/-- A common upper bound on the Euler products gives a common multiplier bound. -/
theorem multiplier_le_of_repeated_odd_prime_product_le {B : ℝ} {n k : ℕ}
    (hn : Nat.IsPerfectFor n 1 k) (hB : repeatedOddPrimeProduct n ≤ B) :
    (k : ℝ) ≤ (2 * B * Real.exp (4 * B)) ^ 2 := by
  apply (multiplier_le_of_repeated_odd_primes hn).trans
  have hw := repeated_product_pos n
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_nonneg _) (by linarith)

private lemma repeated_product_le_of_count {n h : ℕ} (hh : (repeatedOddPrimes n).card ≤ h) :
    repeatedOddPrimeProduct n ≤ (3 / 2 : ℝ) ^ h :=
  (repeatedOddPrimeProduct_le_pow_card n).trans (pow_le_pow_right₀ (by norm_num) hh)

/-- For each count bound `h`, one natural number bounds all the multipliers. -/
theorem exists_multiplier_bound_of_repeated_odd_prime_count (h : ℕ) :
    ∃ K : ℕ, ∀ {n k : ℕ}, Nat.IsPerfectFor n 1 k → (repeatedOddPrimes n).card ≤ h → k ≤ K := by
  let B := (3 / 2 : ℝ) ^ h
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 * B * Real.exp (4 * B)) ^ 2)
  refine ⟨K, fun hn hh => ?_⟩
  exact_mod_cast (multiplier_le_of_repeated_odd_prime_product_le hn
    (repeated_product_le_of_count hh)).trans hK

/-- Erdős 1053 on the family of multiperfect numbers with Euler product at most `B`
over the odd primes occurring to exponent at least two. -/
theorem erdos_1053_bounded_repeated_odd_prime_product (B : ℝ) :
    (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓
      𝓟 {n : ℕ | (∃ k, Nat.IsPerfectFor n 1 k) ∧ repeatedOddPrimeProduct n ≤ B}]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  rw [eventually_inf_principal]
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop ((2 * B * Real.exp (4 * B)) ^ 2 / ε)] with n hlog hmem
  obtain ⟨⟨k, hk⟩, hB⟩ := hmem
  have he : σ 1 n = k * n := by simpa using hk.2
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hk.1.ne'
  rw [he, Nat.cast_mul, mul_div_cancel_right₀ _ hn, Real.norm_of_nonneg (Nat.cast_nonneg k),
    Real.norm_eq_abs]
  calc
    (k : ℝ) ≤ _ := multiplier_le_of_repeated_odd_prime_product_le hk hB
    _ ≤ ε * Real.log (Real.log (n : ℝ)) := by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp hlog
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le

/-- The upstream little-o statement restricted only by the count of repeated odd primes. -/
theorem erdos_1053_bounded_repeated_odd_prime_count (h : ℕ) :
    (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓
      𝓟 {n : ℕ | (∃ k, Nat.IsPerfectFor n 1 k) ∧ (repeatedOddPrimes n).card ≤ h}]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  apply (erdos_1053_bounded_repeated_odd_prime_product ((3 / 2 : ℝ) ^ h)).mono
  exact inf_le_inf_left _ (principal_mono.mpr (fun _ hn => ⟨hn.1, repeated_product_le_of_count hn.2⟩))

end OMA.GuyH2
