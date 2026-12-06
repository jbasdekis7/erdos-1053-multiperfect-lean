import GuyTriperfect

/-!
# Multipliers of multiperfect numbers with squarefree odd part

The completely multiplicative weight `multiplierWeight` fixes two and takes
an odd prime to its predecessor. Apply it to `squarefree_odd_part_product`.
Only primes whose successor is a power of two can increase the weight, and
the product of all their increases is uniformly bounded.
-/

open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.sigma

namespace OMA.GuyH2

private def primeWeight (p : ℕ) : ℕ := if p = 2 then 2 else p - 1

/-- The completely multiplicative weight with `F(2) = 2` and `F(p) = p - 1`
at odd primes. The empty prime factor list gives `F(1) = 1`. -/
def multiplierWeight : ℕ →*₀ ℕ where
  toFun n := if n = 0 then 0 else (n.primeFactorsList.map primeWeight).prod
  map_zero' := rfl
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simpa [hx, hy] using ((Nat.perm_primeFactorsList_mul hx hy).map primeWeight).prod_eq

/-- The value of the weight on any prime. -/
theorem multiplierWeight_prime {p : ℕ} (hp : p.Prime) :
    multiplierWeight p = if p = 2 then 2 else p - 1 := by
  simp [multiplierWeight, hp.ne_zero, Nat.primeFactorsList_prime hp, primeWeight]

private lemma weight_two : multiplierWeight 2 = 2 := by
  simp [multiplierWeight_prime Nat.prime_two]

private lemma weight_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    multiplierWeight p = p - 1 := by
  have h : p ≠ 2 := by obtain ⟨i, hi⟩ := ho; omega
  simp [multiplierWeight_prime hp, h]

/-- The weight lies below its argument and its square lies above it. -/
theorem multiplierWeight_bounds (n : ℕ) :
    multiplierWeight n ≤ n ∧ n ≤ multiplierWeight n ^ 2 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    rcases hp.eq_two_or_odd' with rfl | ho
    · norm_num [weight_two]
    · rw [weight_odd_prime hp ho]
      have hthree : 3 ≤ p := by
        have := hp.two_le
        obtain ⟨i, hi⟩ := ho
        omega
      have h := Nat.mul_le_mul_left (p - 1) (by omega : 2 ≤ p - 1)
      rw [pow_two]
      omega
  | mul x y hx hy =>
    rw [map_mul, mul_pow]
    exact ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩

private lemma weight_pos {n : ℕ} (hn : 0 < n) : 0 < multiplierWeight n := by
  by_contra! h
  have he := (multiplierWeight_bounds n).2
  rw [Nat.eq_zero_of_le_zero h] at he
  simp at he
  omega

private lemma weight_succ_le {p r : ℕ} (hp : p.Prime) (ho : Odd p) (hr : r.Prime)
    (hro : Odd r) (hd : r ∣ p + 1) : multiplierWeight (p + 1) ≤ multiplierWeight p := by
  obtain ⟨c, he⟩ := hd
  have hc : 2 ≤ c := by
    by_contra! hc
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · simp at he
    · rw [mul_one] at he
      obtain ⟨i, hi⟩ := ho
      obtain ⟨j, hj⟩ := hro
      omega
  rw [he, map_mul, weight_odd_prime hr hro, weight_odd_prime hp ho]
  calc
    _ ≤ (r - 1) * c := Nat.mul_le_mul_left _ (multiplierWeight_bounds c).1
    _ ≤ p - 1 := by rw [Nat.sub_mul, one_mul, ← he]; omega

-- Index j represents the exponent e = j + 2. Its factor is 2^e / (2^e - 2).
private noncomputable def mersenneFactor (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (j + 2) / (2 ^ (j + 2) - 2)

private lemma mersenneFactor_eq (j : ℕ) :
    mersenneFactor j = (2 : ℝ) ^ (j + 1) / (2 ^ (j + 1) - 1) := by
  rw [mersenneFactor, pow_succ (2 : ℝ) (j + 1)]
  rw [show (2 : ℝ) ^ (j + 1) * 2 - 2 = (2 ^ (j + 1) - 1) * 2 by ring]
  exact mul_div_mul_right _ _ (by norm_num)

private lemma one_le_mersenneFactor (j : ℕ) : 1 ≤ mersenneFactor j := by
  have h : (1 : ℝ) < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j)
  rw [mersenneFactor_eq, one_le_div (sub_pos.mpr h)]
  linarith

-- The partial product through exponent n+2 is at most 4(1 - 2^(-(n+1))).
private lemma range_mersenneFactor_bound (n : ℕ) :
    (∏ j ∈ range (n + 1), mersenneFactor j) ≤
      4 * ((2 : ℝ) ^ (n + 1) - 1) / (2 ^ (n + 1)) := by
  induction n with
  | zero => norm_num [mersenneFactor]
  | succ n ih =>
    rw [prod_range_succ, mersenneFactor_eq, pow_succ (2 : ℝ) (n + 1)]
    let x := (2 : ℝ) ^ (n + 1)
    have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
    have hd : 0 < x * 2 - 1 := by linarith
    calc
      _ ≤ 4 * (x - 1) / x * (x * 2 / (x * 2 - 1)) :=
        mul_le_mul_of_nonneg_right ih (div_nonneg (by positivity) hd.le)
      _ ≤ 4 * (x * 2 - 1) / (x * 2) := by
        have hxpos : 0 < x := by linarith
        field_simp
        nlinarith

/-- For every finite set of distinct exponents `j + 2`, the product of the
exceptional ratios is at most four. -/
theorem mersenne_multiplier_product_le_four (s : Finset ℕ) :
    (∏ j ∈ s, (2 : ℝ) ^ (j + 2) / (2 ^ (j + 2) - 2)) ≤ 4 := by
  change (∏ j ∈ s, mersenneFactor j) ≤ 4
  obtain ⟨n, hn⟩ := exists_nat_subset_range s
  refine (prod_le_prod_of_subset_of_one_le hn (fun j _ => (one_le_mersenneFactor j).trans' zero_le_one)
    (fun j _ _ => one_le_mersenneFactor j)).trans ?_
  cases n with
  | zero => norm_num
  | succ n =>
    apply (range_mersenneFactor_bound n).trans
    rw [div_le_iff₀ (by positivity)]
    linarith

private noncomputable def successorRatio (p : ℕ) : ℝ :=
  (multiplierWeight (p + 1) : ℝ) / multiplierWeight p

private lemma successorRatio_nonneg (p : ℕ) : 0 ≤ successorRatio p := by
  unfold successorRatio
  positivity

private def exponentIndex (p : ℕ) := Nat.log 2 (p + 1) - 2

private lemma eq_two_pow_of_ratio_gt_one {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : 1 < successorRatio p) : p + 1 = 2 ^ (exponentIndex p + 2) := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨e, he⟩ | ⟨r, hr, hd, hro⟩
  · have htwo : 2 ≤ e := by
      have := hp.two_le
      by_contra! hsmall
      interval_cases e <;> simp at he <;> omega
    simp only [exponentIndex, he, Nat.log_pow (by decide : 1 < 2), Nat.sub_add_cancel htwo]
  · have hw := weight_succ_le hp ho hr hro hd
    have hdpos : 0 < (multiplierWeight p : ℝ) := by exact_mod_cast weight_pos hp.pos
    exact (not_lt_of_ge ((div_le_one hdpos).mpr (by exact_mod_cast hw)) h).elim

private lemma successorRatio_of_two_pow {p j : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : p + 1 = 2 ^ (j + 2)) : successorRatio p = mersenneFactor j := by
  have he' : (p : ℝ) + 1 = 2 ^ (j + 2) := by exact_mod_cast he
  rw [successorRatio, he, map_pow, weight_two, weight_odd_prime hp ho, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_sub hp.one_le, Nat.cast_one, mersenneFactor]
  congr 1
  linarith

private lemma prod_successorRatio_le_four {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) : (∏ p ∈ s, successorRatio p) ≤ 4 := by
  classical
  let t := s.filter (fun p => 1 < successorRatio p)
  have ht {p : ℕ} (hp : p ∈ t) : p + 1 = 2 ^ (exponentIndex p + 2) := by
    obtain ⟨hmem, hgt⟩ := mem_filter.mp hp
    exact eq_two_pow_of_ratio_gt_one (hs p hmem).1 (hs p hmem).2 hgt
  have hinj : Set.InjOn exponentIndex t := by
    intro p hp q hq he
    have heq := (ht hp).trans ((congrArg (fun j : ℕ => 2 ^ (j + 2)) he).trans (ht hq).symm)
    omega
  calc
    _ ≤ ∏ p ∈ t, successorRatio p := by
      apply prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => successorRatio_nonneg p)
      intro p hp hpt
      exact le_of_not_gt (fun h => hpt (mem_filter.mpr ⟨hp, h⟩))
    _ = ∏ p ∈ t, mersenneFactor (exponentIndex p) := by
      apply prod_congr rfl
      intro p hp
      have h := hs p (mem_filter.mp hp).1
      exact successorRatio_of_two_pow h.1 h.2 (ht hp)
    _ = ∏ j ∈ t.image exponentIndex, mersenneFactor j := (prod_image hinj).symm
    _ ≤ 4 := mersenne_multiplier_product_le_four _

/-- The weight of every multiplier is strictly below eight when the odd part
is squarefree. The bound is independent of the exponent of two. -/
theorem multiplierWeight_lt_eight_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : multiplierWeight k < 8 := by
  let s := m.primeFactors
  have hm : multiplierWeight m = ∏ p ∈ s, multiplierWeight p := by
    calc
      _ = multiplierWeight (∏ p ∈ s, p) := congrArg multiplierWeight
        (Nat.prod_primeFactors_of_squarefree hs).symm
      _ = _ := map_prod _ _ _
  have hs' (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p :=
    ⟨Nat.prime_of_mem_primeFactors hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩
  let P := ∏ p ∈ s, (multiplierWeight p : ℝ)
  have hP : 0 < P := prod_pos fun p hp => by exact_mod_cast weight_pos (hs' p hp).1.pos
  have hratio := prod_successorRatio_le_four hs'
  simp only [successorRatio, prod_div_distrib] at hratio
  have hnum := (div_le_iff₀ hP).mp hratio
  have he := congrArg multiplierWeight (squarefree_odd_part_product ho hs hn)
  simp only [map_mul, map_prod, map_pow, weight_two, hm] at he
  have he' : (multiplierWeight (mersenne (a + 1)) : ℝ) * (∏ p ∈ s, (multiplierWeight (p + 1) : ℝ)) =
      (multiplierWeight k : ℝ) * ((2 : ℝ) ^ a * P) := by
    dsimp only [P, s]
    exact_mod_cast he
  have hM : (multiplierWeight (mersenne (a + 1)) : ℝ) < (2 : ℝ) ^ (a + 1) := by
    exact_mod_cast (multiplierWeight_bounds _).1.trans_lt
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (succ_mersenne (a + 1)).le)
  have hlt : (multiplierWeight k : ℝ) * ((2 : ℝ) ^ a * P) < 8 * ((2 : ℝ) ^ a * P) := by
    calc
      _ = _ := he'.symm
      _ ≤ (multiplierWeight (mersenne (a + 1)) : ℝ) * (4 * P) :=
        mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ < (2 : ℝ) ^ (a + 1) * (4 * P) := mul_lt_mul_of_pos_right hM (by positivity)
      _ = _ := by rw [pow_succ]; ring
  exact_mod_cast (lt_of_mul_lt_mul_right hlt (by positivity))

/-- Every multiperfect number with squarefree odd part has multiplier at most
nine. The final finite check uses `k ≤ F(k)^2 ≤ 49`. -/
theorem multiplier_le_nine_of_squarefree_odd_part {a m k : ℕ} (ho : Odd m)
    (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) : k ≤ 9 := by
  have hw := multiplierWeight_lt_eight_of_squarefree_odd_part ho hs hn
  have hk := (multiplierWeight_bounds k).2.trans
    (Nat.pow_le_pow_left (by omega : multiplierWeight k ≤ 7) 2)
  have hcheck : ∀ j : Fin 50, multiplierWeight j.val < 8 → j.val ≤ 9 := by decide +kernel
  exact hcheck ⟨k, by omega⟩ hw

/-- The uniform multiplier bound on the canonical odd part of an integer. -/
theorem multiplier_le_nine_of_squarefree_ordCompl {n k : ℕ} (hn : Nat.IsPerfectFor n 1 k)
    (hs : Squarefree (ordCompl[2] n)) : k ≤ 9 := by
  have ho : Odd (ordCompl[2] n) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn.1.ne'
  apply multiplier_le_nine_of_squarefree_odd_part (a := n.factorization 2) ho hs
  rwa [Nat.ordProj_mul_ordCompl_eq_self]

/-- Erdős 1053 on the filter of multiperfect numbers whose odd part is squarefree. -/
theorem erdos_1053_squarefree_odd_part :
    (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓
      𝓟 {n : ℕ | (∃ k, Nat.IsPerfectFor n 1 k) ∧ Squarefree (ordCompl[2] n)}]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  rw [eventually_inf_principal]
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (9 / ε)] with n hlog hmem
  obtain ⟨⟨k, hk⟩, hs⟩ := hmem
  have he : σ 1 n = k * n := by simpa using hk.2
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hk.1.ne'
  rw [he, Nat.cast_mul, mul_div_cancel_right₀ _ hn, Real.norm_of_nonneg (Nat.cast_nonneg k),
    Real.norm_eq_abs]
  calc
    (k : ℝ) ≤ 9 := by exact_mod_cast multiplier_le_nine_of_squarefree_ordCompl hk hs
    _ ≤ ε * Real.log (Real.log (n : ℝ)) := by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp hlog
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le

end OMA.GuyH2
