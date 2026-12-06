import GuyH2

/-!
# The exponent of two in multiperfect numbers with squarefree odd part

Defant's completely additive function `D` takes the same value on an odd
prime and its successor. Applying it to the divisor-sum equation cancels
the entire odd part. Divisibility among Mersenne numbers then restricts
the factorization of the exponent plus one. The product of the odd primes
in the recursive factorization of each `p+1` recovers the unique candidate
odd part and gives an exact test for an exponent.

Reference: Colin Defant, *An arithmetic function arising from the Dedekind
ψ function*, Math. J. Okayama Univ. 59 (2017), 81–92.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega

namespace OMA.GuyH2

private def primeHeight (p : ℕ) : ℕ :=
  if 2 < p then
    1 + (((p + 1) / 2).primeFactorsList.attach.map (fun q => primeHeight q.val)).sum
  else 1
termination_by p
decreasing_by
  have hd := Nat.dvd_of_mem_primeFactorsList q.property
  have := Nat.le_of_dvd (by omega : 0 < (p + 1) / 2) hd
  omega

/-- Defant's completely additive function `D`, extended by zero at zero. -/
def dedekindHeight (n : ℕ) : ℕ := (n.primeFactorsList.map primeHeight).sum

theorem dedekindHeight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    dedekindHeight (x * y) = dedekindHeight x + dedekindHeight y := by
  simpa [dedekindHeight] using ((Nat.perm_primeFactorsList_mul hx hy).map primeHeight).sum_eq

private lemma height_prime {p : ℕ} (hp : p.Prime) : dedekindHeight p = primeHeight p := by
  simp [dedekindHeight, Nat.primeFactorsList_prime hp]

private lemma height_one : dedekindHeight 1 = 0 := by simp [dedekindHeight]

private lemma height_two : dedekindHeight 2 = 1 := by
  rw [height_prime Nat.prime_two, primeHeight]
  decide

private lemma height_two_pow (a : ℕ) : dedekindHeight (2 ^ a) = a := by
  induction a with
  | zero => simpa using height_one
  | succ a ih => rw [pow_succ, dedekindHeight_mul (by positivity) (by decide), ih, height_two]

private lemma height_odd_prime_half {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    dedekindHeight p = 1 + dedekindHeight ((p + 1) / 2) := by
  have hgt : 2 < p := by have := hp.two_le; obtain ⟨u, hu⟩ := ho; omega
  rw [height_prime hp, primeHeight, if_pos hgt]
  simp [dedekindHeight]

/-- Replacing an odd prime by its successor preserves its height. -/
theorem dedekindHeight_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    dedekindHeight p = dedekindHeight (p + 1) := by
  obtain ⟨u, hu⟩ := ho
  have he : p + 1 = 2 * ((p + 1) / 2) := by omega
  calc
    _ = 1 + dedekindHeight ((p + 1) / 2) := height_odd_prime_half hp ⟨u, hu⟩
    _ = dedekindHeight (2 * ((p + 1) / 2)) := by
      rw [dedekindHeight_mul (by decide) (by omega), height_two]
    _ = _ := congrArg dedekindHeight he.symm

private lemma height_three : dedekindHeight 3 = 2 := by
  exact (dedekindHeight_odd_prime (by decide : Nat.Prime 3) (by decide)).trans (height_two_pow 2)

private lemma height_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    dedekindHeight (∏ i ∈ s, f i) = ∑ i ∈ s, dedekindHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_one]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, dedekindHeight_mul (hf i (mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private lemma sigma_two_pow_mul_squarefree (a : ℕ) {m : ℕ} (ho : Odd m) (hs : Squarefree m) :
    σ 1 (2 ^ a * m) = mersenne (a + 1) * (∏ p ∈ m.primeFactors, (p + 1)) := by
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa [← even_iff_two_dvd] using ho)
  have htwo : σ 1 (2 ^ a) = mersenne (a + 1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2)]
    simp [mersenne]
  have hm : σ 1 m = ∏ p ∈ m.primeFactors, (p + 1) := by
    rw [← isMultiplicative_sigma.prod_primeFactors hs]
    apply Finset.prod_congr rfl
    intro p hp
    simpa using (sigma_one_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hp)).trans
      geom_sum_two
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a), htwo, hm]

/-- The exact product identity for a squarefree odd part and any multiplier. -/
theorem squarefree_odd_part_product {a m k : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    mersenne (a + 1) * (∏ p ∈ m.primeFactors, (p + 1)) = k * (2 ^ a * m) := by
  rw [← sigma_two_pow_mul_squarefree a ho hs]
  simpa using hn.2

/-- The exact valuation identity. For odd multipliers the summands add to `a`. -/
theorem squarefree_odd_part_valuation_sum {a m k : ℕ} (hk : 0 < k)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    (∑ p ∈ m.primeFactors, (p + 1).factorization 2) = k.factorization 2 + a := by
  have hz {x : ℕ} (hx : Odd x) : x.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by simpa [← even_iff_two_dvd] using hx)
  have hf : ∀ p ∈ m.primeFactors, p + 1 ≠ 0 := by simp
  have he := congrArg (fun x : ℕ => x.factorization 2) (squarefree_odd_part_product ho hs hn)
  simpa only [Nat.factorization_mul (by positivity : mersenne (a + 1) ≠ 0)
    (Finset.prod_ne_zero_iff.mpr hf),
    Nat.factorization_mul hk.ne' (mul_ne_zero (by positivity : 2 ^ a ≠ 0) hs.ne_zero),
    Nat.factorization_mul (by positivity : 2 ^ a ≠ 0) hs.ne_zero,
    Finsupp.add_apply, hz (mersenne_odd.mpr (Nat.succ_ne_zero a)), hz ho,
    Nat.factorization_prod_apply hf,
    Nat.factorization_pow_self Nat.prime_two, zero_add, add_zero] using he

/-- The Mersenne height is determined by the exponent and multiplier alone. -/
theorem mersenne_height_of_squarefree_odd_part {a m k : ℕ} (hk : 0 < k)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    dedekindHeight (mersenne (a + 1)) = a + dedekindHeight k := by
  have hm := hs.ne_zero
  have hsum : (∑ p ∈ m.primeFactors, dedekindHeight (p + 1)) = dedekindHeight m := by
    calc
      _ = ∑ p ∈ m.primeFactors, dedekindHeight p := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (dedekindHeight_odd_prime (Nat.prime_of_mem_primeFactors hp)
          (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))).symm
      _ = _ := by
        rw [← height_prod _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
          Nat.prod_primeFactors_of_squarefree hs]
  have he := congrArg dedekindHeight (squarefree_odd_part_product ho hs hn)
  rw [dedekindHeight_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (by simp)),
    height_prod _ _ (by simp), hsum, dedekindHeight_mul hk.ne' (mul_ne_zero (by positivity) hm),
    dedekindHeight_mul (by positivity) hm, height_two_pow] at he
  omega

/-- An integer of height `h` is at most `2^h`. -/
theorem le_two_pow_dedekindHeight (n : ℕ) : n ≤ 2 ^ dedekindHeight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · exact hn.trans (Nat.one_le_pow _ _ (by decide))
    by_cases hp : n.Prime
    · by_cases htwo : n = 2
      · simp [htwo, height_two]
      · obtain ⟨v, hv⟩ := hp.odd_of_ne_two htwo
        have hhalf := ih ((n + 1) / 2) (by omega)
        rw [height_odd_prime_half hp ⟨v, hv⟩, pow_add, pow_one]
        omega
    · obtain ⟨u, v, hu, hv, he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have hpos : u * v ≠ 0 := by omega
      calc
        n = u * v := he.symm
        _ ≤ 2 ^ dedekindHeight u * 2 ^ dedekindHeight v := Nat.mul_le_mul (ih u hu) (ih v hv)
        _ = 2 ^ dedekindHeight n := by
          rw [← he, dedekindHeight_mul (left_ne_zero_of_mul hpos) (right_ne_zero_of_mul hpos),
            pow_add]

private lemma mersenne_height_lower {t : ℕ} (ht : 1 < t) :
    t ≤ dedekindHeight (mersenne t) ∧
      (dedekindHeight (mersenne t) = t ↔ (mersenne t).Prime) := by
  have hodd := mersenne_odd.mpr (by omega : t ≠ 0)
  have hpos := (one_lt_mersenne.mpr ht)
  obtain ⟨p, hp, v, hv⟩ := Nat.exists_prime_and_dvd hpos.ne'
  have hvpos : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hv; omega
  have hpo := hodd.of_dvd_nat (show p ∣ mersenne t from ⟨v, hv⟩)
  have hgain : (p + 1) * v ≤ 2 ^ dedekindHeight (mersenne t) := by
    rw [hv, dedekindHeight_mul hp.ne_zero hvpos.ne', pow_add]
    exact Nat.mul_le_mul (dedekindHeight_odd_prime hp hpo ▸ le_two_pow_dedekindHeight (p + 1))
      (le_two_pow_dedekindHeight v)
  have hpow := succ_mersenne t
  rw [add_mul, one_mul, ← hv] at hgain
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega), ?_⟩
  constructor
  · intro he
    rw [he] at hgain
    have : v = 1 := by omega
    simpa [hv, this] using hp
  · intro hm
    rw [dedekindHeight_odd_prime hm hodd, succ_mersenne, height_two_pow]

/-- On passing to a proper multiple of a positive index, the height of the
Mersenne number grows by strictly more than the index difference. -/
theorem mersenne_height_step {d t : ℕ} (hd : 0 < d) (hdvd : d ∣ t) (hlt : d < t) :
    dedekindHeight (mersenne d) + (t - d) < dedekindHeight (mersenne t) := by
  obtain ⟨v, hv⟩ : mersenne d ∣ mersenne t := Nat.pow_sub_one_dvd_pow_sub_one 2 hdvd
  have hvpos : 0 < v := by
    have := mersenne_pos.mpr (hd.trans hlt)
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hv
    omega
  have hleft := succ_mersenne d
  have hright := succ_mersenne t
  have hpow : 2 ^ d * 2 ^ (t - d) = 2 ^ t := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
  have hdiff : 1 < 2 ^ (t - d) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega : 0 < t - d)
  have hbig : 2 ^ (t - d) < v := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (mersenne d) h
    rw [← hleft, add_mul, one_mul] at hpow
    omega
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hbig.trans_le (le_two_pow_dedekindHeight v))
  rw [hv, dedekindHeight_mul (mersenne_pos.mpr hd).ne' hvpos.ne']
  omega

private lemma cardFactors_le_mersenne_height {t : ℕ} (ht : 0 < t) :
    t + Ω t ≤ dedekindHeight (mersenne t) + 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t = 1
    · simp [ht1, mersenne, height_one]
    obtain ⟨p, hp, d, he⟩ := Nat.exists_prime_and_dvd ht1
    have hd : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
    have hlt : d < t := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    have hs := mersenne_height_step hd (show d ∣ t from he ▸ dvd_mul_left d p) hlt
    have hi := ih d hlt hd
    have hcount : Ω t = 1 + Ω d := by
      rw [he, cardFactors_mul hp.ne_zero hd.ne', cardFactors_apply_prime hp]
    omega

/-- The number of prime factors of `a + 1`, counted with multiplicity, is
bounded by a function of the multiplier, independently of the odd part. -/
theorem cardFactors_exponent_succ_le {a m k : ℕ} (hk : 0 < k)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    Ω (a + 1) ≤ dedekindHeight k := by
  have he := mersenne_height_of_squarefree_odd_part hk ho hs hn
  have hi := cardFactors_le_mersenne_height (t := a + 1) (Nat.succ_pos a)
  omega

/-- A bound on the prime divisors of the index gives an explicit bound on the
index itself. There is no restriction on the primes dividing the odd part. -/
theorem exponent_succ_le_of_index_primes_le {a m k B : ℕ} (hk : 0 < k) (hB : 0 < B)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k)
    (hb : ∀ p ∈ (a + 1).primeFactors, p ≤ B) : a + 1 ≤ B ^ dedekindHeight k := by
  have hprod (l : List ℕ) (h : ∀ p ∈ l, p ≤ B) : l.prod ≤ B ^ l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simpa [pow_succ', List.prod_cons] using
        Nat.mul_le_mul (h p List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  calc
    a + 1 = (a + 1).primeFactorsList.prod := (Nat.prod_primeFactorsList (Nat.succ_ne_zero a)).symm
    _ ≤ B ^ Ω (a + 1) := hprod _ fun p hp =>
      hb p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
        Nat.dvd_of_mem_primeFactorsList hp, Nat.succ_ne_zero a⟩)
    _ ≤ _ := Nat.pow_le_pow_right hB (cardFactors_exponent_succ_le hk ho hs hn)

/-- For multiplier three, every nontrivial proper divisor of the exponent
plus one is the exponent of a Mersenne prime. -/
theorem triperfect_proper_divisor_mersenne_prime {a m d : ℕ}
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3)
    (hd : 1 < d) (hdvd : d ∣ a + 1) (hlt : d < a + 1) : (mersenne d).Prime := by
  have he := mersenne_height_of_squarefree_odd_part (by decide) ho hs hn
  rw [height_three] at he
  have hstep := mersenne_height_step (by omega : 0 < d) hdvd hlt
  obtain ⟨hlo, hiff⟩ := mersenne_height_lower hd
  exact hiff.mp (by omega)

/-- The Mersenne number at the full index is composite. The index is either
prime or a product of two exponents of Mersenne primes, with repetition allowed. -/
theorem triperfect_exponent_shape {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) :
    1 < mersenne (a + 1) ∧ ¬ (mersenne (a + 1)).Prime ∧
      ((a + 1).Prime ∨ ∃ p q, a + 1 = p * q ∧ (mersenne p).Prime ∧ (mersenne q).Prime) := by
  have he := mersenne_height_of_squarefree_odd_part (by decide) ho hs hn
  rw [height_three] at he
  have ha : 1 < a + 1 := by
    by_contra! h
    have : a = 0 := by omega
    simp [this, mersenne, height_one] at he
  refine ⟨one_lt_mersenne.mpr ha, fun hp => ?_, ?_⟩
  · have := (mersenne_height_lower ha).2.mpr hp
    omega
  · by_cases h : (a + 1).Prime
    · exact Or.inl h
    obtain ⟨p, q, hp, hq, heq⟩ := (Nat.not_prime_iff_exists_mul_eq ha).mp h
    have hp' : 1 < p := by
      by_contra! hle
      have := Nat.mul_le_mul_right q hle
      omega
    have hq' : 1 < q := by
      by_contra! hle
      have := Nat.mul_le_mul_left p hle
      omega
    exact Or.inr ⟨p, q, heq.symm, triperfect_proper_divisor_mersenne_prime ho hs hn hp'
      ⟨q, heq.symm⟩ hp, triperfect_proper_divisor_mersenne_prime ho hs hn hq'
      (heq ▸ dvd_mul_left q p) hq⟩

/-- A divisor whose Mersenne number is composite can occur only as the full index. -/
theorem triperfect_index_eq_of_not_mersenne_prime {a m d : ℕ}
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3)
    (hd : 1 < d) (hdvd : d ∣ a + 1) (hc : ¬ (mersenne d).Prime) : a + 1 = d := by
  have hle := Nat.le_of_dvd (Nat.succ_pos a) hdvd
  by_contra h
  exact hc (triperfect_proper_divisor_mersenne_prime ho hs hn hd hdvd (by omega))

/-- Every proper divisor of the full Mersenne number has the least height
compatible with its size. In particular, the test applies at prime indices too. -/
theorem triperfect_mersenne_divisor_height {a m d : ℕ}
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3)
    (hd : d ∣ mersenne (a + 1)) (hlt : d < mersenne (a + 1)) :
    d ≤ 2 ^ dedekindHeight d ∧ 2 ^ dedekindHeight d < 2 * d := by
  refine ⟨le_two_pow_dedekindHeight d, ?_⟩
  obtain ⟨v, hv⟩ := hd
  have hodd := mersenne_odd.mpr (Nat.succ_ne_zero a)
  rw [hv] at hodd
  obtain ⟨hod, hov⟩ := Nat.odd_mul.mp hodd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hod
  have hvgt : 2 < v := by
    by_contra! hh
    obtain ⟨u, hu⟩ := hov
    have hv1 : v = 1 := by omega
    simp [hv, hv1] at hlt
  have hh := mersenne_height_of_squarefree_odd_part (by decide) ho hs hn
  rw [height_three, hv, dedekindHeight_mul hd0 (by omega)] at hh
  have hpow : 2 ^ dedekindHeight d * 2 ^ dedekindHeight v = 2 * (mersenne (a + 1) + 1) := by
    rw [← pow_add, hh, succ_mersenne, show a + 2 = (a + 1) + 1 by omega, pow_succ, mul_comm]
  by_contra! hbad
  by_cases he : 2 ^ dedekindHeight d = 2 * d
  · cases ht : dedekindHeight d with
    | zero => simp [ht] at he; omega
    | succ j =>
      rw [ht, pow_succ] at he
      have hdj : d = 2 ^ j := by omega
      rw [hdj, height_two_pow] at ht
      omega
  · have hle := Nat.mul_le_mul (by omega : 2 * d + 1 ≤ 2 ^ dedekindHeight d)
      (le_two_pow_dedekindHeight v)
    rw [hpow, hv] at hle
    nlinarith

/- Recovering the odd part from the Mersenne number. -/

private def primeProduct (f : ℕ → ℕ) (n : ℕ) : ℕ := (n.primeFactorsList.map f).prod

private lemma primeProduct_mul (f : ℕ → ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeProduct f (x * y) = primeProduct f x * primeProduct f y := by
  simpa [primeProduct] using ((Nat.perm_primeFactorsList_mul hx hy).map f).prod_eq

private lemma primeProduct_prime (f : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    primeProduct f p = f p := by simp [primeProduct, Nat.primeFactorsList_prime hp]

private lemma primeProduct_squarefree (f : ℕ → ℕ) {m : ℕ} (hs : Squarefree m) :
    primeProduct f m = ∏ p ∈ m.primeFactors, f p := by
  rw [← Nat.toFinset_factors, List.prod_toFinset _ hs.nodup_primeFactorsList, primeProduct]

private def primeTree (p : ℕ) : ℕ :=
  if 2 < p then
    p * (((p + 1) / 2).primeFactorsList.attach.map (fun q => primeTree q.val)).prod
  else 1
termination_by p
decreasing_by
  have hd := Nat.dvd_of_mem_primeFactorsList q.property
  have := Nat.le_of_dvd (by omega : 0 < (p + 1) / 2) hd
  omega

/-- Multiply the odd primes encountered while recursively replacing each odd
prime `p` by the factors of `p+1`. Include roots and count every occurrence. -/
def oddPrimeTreeProduct : ℕ → ℕ := primeProduct primeTree

private lemma tree_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    oddPrimeTreeProduct (x * y) = oddPrimeTreeProduct x * oddPrimeTreeProduct y :=
  primeProduct_mul _ hx hy

private lemma tree_one : oddPrimeTreeProduct 1 = 1 := by simp [oddPrimeTreeProduct, primeProduct]

private lemma tree_two : oddPrimeTreeProduct 2 = 1 := by
  rw [oddPrimeTreeProduct, primeProduct_prime _ Nat.prime_two, primeTree]
  decide

private lemma tree_two_pow (a : ℕ) : oddPrimeTreeProduct (2 ^ a) = 1 := by
  induction a with
  | zero => simpa using tree_one
  | succ a ih => rw [pow_succ, tree_mul (by positivity) (by decide), ih, tree_two, mul_one]

private lemma tree_odd_prime_half {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    oddPrimeTreeProduct p = p * oddPrimeTreeProduct ((p + 1) / 2) := by
  have hgt : 2 < p := by have := hp.two_le; obtain ⟨u, hu⟩ := ho; omega
  rw [oddPrimeTreeProduct, primeProduct_prime _ hp, primeTree, if_pos hgt]
  simp [primeProduct]

private lemma tree_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    oddPrimeTreeProduct p = p * oddPrimeTreeProduct (p + 1) := by
  obtain ⟨u, hu⟩ := ho
  have he : p + 1 = 2 * ((p + 1) / 2) := by omega
  have hmul := tree_mul (x := 2) (y := (p + 1) / 2) (by decide) (by omega)
  rw [← he, tree_two, one_mul] at hmul
  rw [tree_odd_prime_half hp ⟨u, hu⟩, hmul]

private lemma tree_three : oddPrimeTreeProduct 3 = 3 := by
  simpa only [show 3 + 1 = 2 ^ 2 by decide, tree_two_pow, mul_one] using
    tree_odd_prime (by decide : Nat.Prime 3) (by decide)

private abbrev successorProduct := primeProduct (fun p => p + 1)

private lemma successorProduct_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    successorProduct (x * y) = successorProduct x * successorProduct y :=
  primeProduct_mul _ hx hy

private lemma successorProduct_prime {p : ℕ} (hp : p.Prime) : successorProduct p = p + 1 :=
  primeProduct_prime _ hp

private lemma successorProduct_ne_zero (n : ℕ) : successorProduct n ≠ 0 :=
  List.prod_ne_zero (by simp)

private lemma ne_zero_of_odd {x : ℕ} (h : Odd x) : x ≠ 0 := by
  rintro rfl
  simp at h

-- The contributions of internal odd primes cancel. Each remaining factor
-- of two occurs in the height, while the root factors reconstruct x.
private lemma tree_identity {x : ℕ} (hx : x ≠ 0) :
    Odd (oddPrimeTreeProduct x) ∧
      x * successorProduct (oddPrimeTreeProduct x) = 2 ^ dedekindHeight x * oddPrimeTreeProduct x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx1 : x = 1
    · simp [hx1, tree_one, height_one, primeProduct]
    by_cases hp : x.Prime
    · by_cases hx2 : x = 2
      · simp [hx2, tree_two, height_two, primeProduct]
      have ho := hp.odd_of_ne_two hx2
      let y := (x + 1) / 2
      obtain ⟨u, hu⟩ := ho
      have hy : 0 < y := by dsimp [y]; omega
      have hlt : y < x := by dsimp [y]; omega
      have he : x + 1 = 2 * y := by dsimp [y]; omega
      obtain ⟨hodd, hid⟩ := ih y hlt hy.ne'
      rw [tree_odd_prime_half hp ⟨u, hu⟩, height_odd_prime_half hp ⟨u, hu⟩]
      refine ⟨(show Odd x from ⟨u, hu⟩).mul hodd, ?_⟩
      rw [successorProduct_mul hp.ne_zero (ne_zero_of_odd hodd), successorProduct_prime hp,
        pow_add, pow_one]
      change x * ((x + 1) * successorProduct (oddPrimeTreeProduct y)) =
        2 * 2 ^ dedekindHeight y * (x * oddPrimeTreeProduct y)
      rw [he]
      calc
        _ = (2 * x) * (y * successorProduct (oddPrimeTreeProduct y)) := by ac_rfl
        _ = _ := by rw [hid]; ac_rfl
    · obtain ⟨u, v, hu, hv, he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have hn : u * v ≠ 0 := he ▸ hx
      have hu0 := left_ne_zero_of_mul hn
      have hv0 := right_ne_zero_of_mul hn
      obtain ⟨hou, hfu⟩ := ih u hu hu0
      obtain ⟨hov, hfv⟩ := ih v hv hv0
      rw [← he, tree_mul hu0 hv0, dedekindHeight_mul hu0 hv0, pow_add,
        successorProduct_mul (ne_zero_of_odd hou) (ne_zero_of_odd hov)]
      refine ⟨hou.mul hov, ?_⟩
      calc
        _ = (u * successorProduct (oddPrimeTreeProduct u)) *
          (v * successorProduct (oddPrimeTreeProduct v)) := by ac_rfl
        _ = _ := by rw [hfu, hfv]; ac_rfl

private lemma tree_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    oddPrimeTreeProduct (∏ i ∈ s, f i) = ∏ i ∈ s, oddPrimeTreeProduct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tree_one]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, tree_mul (hf i (mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- The Mersenne number and multiplier determine the entire squarefree odd part. -/
theorem tree_product_of_squarefree_odd_part {a m k : ℕ} (hk : 0 < k)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 k) :
    oddPrimeTreeProduct (mersenne (a + 1)) = oddPrimeTreeProduct k * m := by
  let P := ∏ p ∈ m.primeFactors, (p + 1)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have hm : oddPrimeTreeProduct m = m * oddPrimeTreeProduct P := by
    calc
      _ = ∏ p ∈ m.primeFactors, oddPrimeTreeProduct p := by
        rw [← tree_prod _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
          Nat.prod_primeFactors_of_squarefree hs]
      _ = ∏ p ∈ m.primeFactors, p * oddPrimeTreeProduct (p + 1) := by
        exact Finset.prod_congr rfl fun p hp => tree_odd_prime (Nat.prime_of_mem_primeFactors hp)
          (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      _ = _ := by
        rw [Finset.prod_mul_distrib, Nat.prod_primeFactors_of_squarefree hs,
          tree_prod _ _ (fun p _ => Nat.succ_ne_zero p)]
  have he := congrArg oddPrimeTreeProduct (squarefree_odd_part_product ho hs hn)
  change oddPrimeTreeProduct (mersenne (a + 1) * P) = oddPrimeTreeProduct (k * (2 ^ a * m)) at he
  rw [tree_mul (by positivity) hP, tree_mul hk.ne' (mul_ne_zero (by positivity) hs.ne_zero),
    tree_mul (by positivity) hs.ne_zero, tree_two_pow, one_mul, hm, ← mul_assoc] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (ne_zero_of_odd (tree_identity hP).1)) he

/-- Height and odd-prime multiplicities together recover the full divisor-sum
equation. Both functions on the Mersenne number are computable from `a`. -/
theorem squarefree_odd_part_iff_height_and_tree {a m k : ℕ} (hk : 0 < k)
    (ho : Odd m) (hs : Squarefree m) :
    Nat.IsPerfectFor (2 ^ a * m) 1 k ↔
      dedekindHeight (mersenne (a + 1)) = a + dedekindHeight k ∧
      oddPrimeTreeProduct (mersenne (a + 1)) = oddPrimeTreeProduct k * m := by
  refine ⟨fun hn => ⟨mersenne_height_of_squarefree_odd_part hk ho hs hn,
    tree_product_of_squarefree_odd_part hk ho hs hn⟩, ?_⟩
  rintro ⟨hh, hf⟩
  obtain ⟨hok, hidk⟩ := tree_identity hk.ne'
  have hid := (tree_identity (by positivity : mersenne (a + 1) ≠ 0)).2
  rw [hf, hh, pow_add, successorProduct_mul (ne_zero_of_odd hok) hs.ne_zero] at hid
  have hprod : mersenne (a + 1) * successorProduct m = k * (2 ^ a * m) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (successorProduct_ne_zero (oddPrimeTreeProduct k)))
    calc
      _ = mersenne (a + 1) * (successorProduct (oddPrimeTreeProduct k) * successorProduct m) := by ac_rfl
      _ = _ := hid
      _ = (2 ^ a * m) * (2 ^ dedekindHeight k * oddPrimeTreeProduct k) := by ac_rfl
      _ = _ := by rw [← hidk]; ac_rfl
  refine ⟨Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hs.ne_zero), ?_⟩
  simpa [sigma_two_pow_mul_squarefree a ho hs, primeProduct_squarefree _ hs] using hprod

/-- A test on the exponent alone. When it succeeds, the unique odd part is
`oddPrimeTreeProduct (mersenne (a + 1)) / 3`. -/
theorem exists_triperfect_squarefree_odd_part_iff (a : ℕ) :
    (∃ m, Odd m ∧ Squarefree m ∧ Nat.IsPerfectFor (2 ^ a * m) 1 3) ↔
      dedekindHeight (mersenne (a + 1)) = a + 2 ∧
      3 ∣ oddPrimeTreeProduct (mersenne (a + 1)) ∧
      Squarefree (oddPrimeTreeProduct (mersenne (a + 1)) / 3) := by
  constructor
  · rintro ⟨m, ho, hs, hn⟩
    obtain ⟨hh, hf⟩ := (squarefree_odd_part_iff_height_and_tree (by decide) ho hs).mp hn
    rw [tree_three] at hf
    simp [height_three, hf, hh, hs]
  · rintro ⟨hh, hd, hs⟩
    let x := oddPrimeTreeProduct (mersenne (a + 1))
    have ho : Odd x := (tree_identity (by positivity : mersenne (a + 1) ≠ 0)).1
    have he : 3 * (x / 3) = x := Nat.mul_div_cancel' hd
    have hm : Odd (x / 3) := ho.of_dvd_nat (Nat.div_dvd_of_dvd hd)
    refine ⟨x / 3, hm, hs, (squarefree_odd_part_iff_height_and_tree (by decide) hm hs).mpr ?_⟩
    rw [height_three, tree_three]
    exact ⟨hh, he.symm⟩

end OMA.GuyH2
