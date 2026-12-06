import «Erdos1053.erdos_1053.variants.guy.R2»

/-!
# Local exponent bounds for the Guy variant of Erdős 1053

Under the repeated-prime bound R2.H1, R2.H2 is equivalent to bounding the
exponent at 2. For squarefree odd parts we give an explicit exponent bound
in terms of their prime count alone. For odd multipliers we also treat odd
parts whose prime count and individual exponents are bounded.
-/

open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.sigma Topology
open OMA.R_Erdos1053_erdos_1053_variants_guy_R2

namespace OMA.GuyH2

private abbrev v₂ (n : ℕ) := n.factorization 2

private lemma v₂_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    v₂ (a * b) = v₂ a + v₂ b := by
  simp [v₂, Nat.factorization_mul ha hb]

private lemma v₂_of_odd {n : ℕ} (hn : Odd n) : v₂ n = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by simpa [← even_iff_two_dvd] using hn)

private lemma odd_part_odd {n : ℕ} (hn : n ≠ 0) : Odd (ordCompl[2] n) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hn

private noncomputable def ratio (n : ℕ) : ℝ := (σ 1 n : ℝ) / n

private lemma self_le_sigma (n : ℕ) : n ≤ σ 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma eq_one_of_sigma_eq {n : ℕ} (hn : 0 < n) (he : n = σ 1 n) : n = 1 := by
  by_contra! h
  have hm : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  have hle : 1 ≤ ∑ d ∈ n.properDivisors, d := Finset.single_le_sum (fun d _ => d.zero_le) hm
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  omega

private lemma ratio_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ratio (p ^ a) = ((p : ℝ) - (p : ℝ)⁻¹ ^ a) / (p - 1) := by
  have hgeom := geom_sum_mul (p : ℝ) (a + 1)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hp.one_lt)).ne'
  rw [ratio, sigma_one_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow]
  simp only [Nat.cast_pow] at *
  rw [inv_pow, div_eq_div_iff (pow_ne_zero _ hp0) hp1, sub_mul, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
  simpa [pow_succ, mul_comm] using hgeom

private lemma tendsto_ratio_fixed_prime {p : ℕ} (hp : p.Prime) :
    Tendsto (fun a => ratio (p ^ a)) atTop (𝓝 ((p : ℝ) / (p - 1))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hzero := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hp1)
  simpa only [ratio_prime_pow hp, sub_zero] using
    (tendsto_const_nhds (x := (p : ℝ))).sub hzero |>.div_const ((p : ℝ) - 1)

private lemma tendsto_ratio_large_prime {f : Filter ℕ} {p a : ℕ → ℕ}
    (hp : ∀ i, (p i).Prime) (ht : Tendsto p f atTop) :
    Tendsto (fun i => ratio (p i ^ a i)) f (𝓝 1) := by
  have ht' : Tendsto (fun i => (p i : ℝ) - 1) f atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.comp ht).eventually_ge_atTop (b + 1)] with i hi
    exact le_sub_iff_add_le.mpr hi
  have hupper : Tendsto (fun i => 1 + ((p i : ℝ) - 1)⁻¹) f (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp ht')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro i
    change 1 ≤ ratio (p i ^ a i)
    rw [ratio, le_div_iff₀ (by exact_mod_cast pow_pos (hp i).pos (a i)), one_mul]
    exact_mod_cast self_le_sigma (p i ^ a i)
  · intro i
    change ratio (p i ^ a i) ≤ 1 + ((p i : ℝ) - 1)⁻¹
    have hp1 : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
    rw [ratio_prime_pow (hp i), div_le_iff₀ (by linarith), add_mul, one_mul,
      inv_mul_cancel₀ (by linarith)]
    have : 0 ≤ (p i : ℝ)⁻¹ ^ a i := by positivity
    linarith

-- A single ultrafilter makes the limiting choices compatible across factors.
private noncomputable abbrev 𝒰 : Filter ℕ := (hyperfilter ℕ).toFilter

private lemma constant_or_infinite (a : ℕ → ℕ) :
    (∃ c, ∀ᶠ i in 𝒰, a i = c) ∨ Tendsto a 𝒰 atTop := by
  rcases ((hyperfilter ℕ).map a).le_cofinite_or_eq_pure with h | ⟨c, hc⟩
  · exact Or.inr (h.trans_eq Nat.cofinite_eq_atTop)
  · refine Or.inl ⟨c, ?_⟩
    have hs : ({c} : Set ℕ) ∈ (hyperfilter ℕ).map a := by simp [hc]
    exact hs

/-- A limit of divisor-sum ratios, with the valuation and equality information
needed to exclude an infinite family of odd numbers of fixed abundancy. -/
private structure RatioLimit (x : ℕ → ℕ) where
  num : ℕ
  den : ℕ
  num_pos : 0 < num
  den_pos : 0 < den
  tends : Tendsto (fun i => ratio (x i)) 𝒰 (𝓝 ((num : ℝ) / den))
  valuation : ∀ᶠ i in 𝒰, v₂ num ≤ v₂ (σ 1 (x i))
  rigid : Odd den → ∀ᶠ i in 𝒰, num * x i ≤ σ 1 (x i) * den ∧
    (num * x i = σ 1 (x i) * den → x i = den)

private lemma limit_constant {x : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (h : ∀ᶠ i in 𝒰, x i = c) : Nonempty (RatioLimit x) := by
  refine ⟨⟨σ 1 c, c, sigma_pos 1 c hc.ne', hc, ?_, ?_, ?_⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [h] with i hi
    simp [ratio, hi]
  · filter_upwards [h] with i hi
    simp [hi]
  · intro _
    filter_upwards [h] with i hi
    simp [hi]

private lemma limit_prime_powers (p a : ℕ → ℕ) (hp : ∀ i, (p i).Prime)
    (hodd : ∀ i, Odd (p i)) : Nonempty (RatioLimit fun i => p i ^ a i) := by
  rcases constant_or_infinite p with ⟨q, hq⟩ | hpinf
  · obtain ⟨j, hj⟩ := hq.exists
    have hprime : q.Prime := hj ▸ hp j
    have hqodd : Odd q := hj ▸ hodd j
    rcases constant_or_infinite a with ⟨e, he⟩ | hainf
    · apply limit_constant (pow_pos hprime.pos e)
      filter_upwards [hq, he] with i hi hi'
      rw [hi, hi']
    · refine ⟨⟨q, q - 1, hprime.pos, by have := hprime.one_lt; omega, ?_, ?_, ?_⟩⟩
      · rw [Nat.cast_sub (by have := hprime.one_lt; omega), Nat.cast_one]
        apply ((tendsto_ratio_fixed_prime hprime).comp hainf).congr'
        filter_upwards [hq] with i hi
        simp [hi]
      · simp [v₂_of_odd hqodd]
      · intro hd
        obtain ⟨u, hu⟩ := hqodd
        obtain ⟨v, hv⟩ := hd
        omega
  · refine ⟨⟨1, 1, by decide, by decide, ?_, ?_, ?_⟩⟩
    · simpa using tendsto_ratio_large_prime hp hpinf (a := a)
    · simp [v₂]
    · intro _
      apply Eventually.of_forall
      intro i
      simpa only [one_mul, mul_one] using
        And.intro (self_le_sigma (p i ^ a i)) (eq_one_of_sigma_eq (pow_pos (hp i).pos (a i)))

private lemma mul_equality {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (he : a * b = c * d) : a = c ∧ b = d := by
  constructor
  · by_contra! h
    have := (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hac h) hb).trans_le
      (Nat.mul_le_mul_left c hbd)
    omega
  · by_contra! h
    have := (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hbd h) ha).trans_le
      (Nat.mul_le_mul_right d hac)
    omega

private lemma limit_mul {x y : ℕ → ℕ} (X : RatioLimit x) (Y : RatioLimit y)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hcop : ∀ i, (x i).Coprime (y i)) :
    Nonempty (RatioLimit fun i => x i * y i) := by
  have hs i : σ 1 (x i * y i) = σ 1 (x i) * σ 1 (y i) :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop i)
  refine ⟨⟨X.num * Y.num, X.den * Y.den, Nat.mul_pos X.num_pos Y.num_pos,
    Nat.mul_pos X.den_pos Y.den_pos, ?_, ?_, ?_⟩⟩
  · simpa only [ratio, hs, Nat.cast_mul, ← div_mul_div_comm] using X.tends.mul Y.tends
  · filter_upwards [X.valuation, Y.valuation] with i hi hj
    rw [hs, v₂_mul X.num_pos.ne' Y.num_pos.ne',
      v₂_mul (sigma_pos 1 _ (hx i).ne').ne' (sigma_pos 1 _ (hy i).ne').ne']
    exact Nat.add_le_add hi hj
  · intro hd
    obtain ⟨hdx, hdy⟩ := Nat.odd_mul.mp hd
    filter_upwards [X.rigid hdx, Y.rigid hdy] with i hxi hyi
    rw [hs]
    simp only [mul_mul_mul_comm X.num Y.num, mul_mul_mul_comm (σ 1 (x i)) (σ 1 (y i))]
    refine ⟨Nat.mul_le_mul hxi.1 hyi.1, fun he => ?_⟩
    obtain ⟨hex, hey⟩ := mul_equality (Nat.mul_pos X.num_pos (hx i))
      (Nat.mul_pos Y.num_pos (hy i)) hxi.1 hyi.1 he
    rw [hxi.2 hex, hyi.2 hey]

private lemma remove_prime {n r : ℕ} (ho : Odd n) (hc : n.primeFactors.card ≤ r + 1) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (ordCompl[p] n).primeFactors.card ≤ r := by
  by_cases h : n = 1
  · subst n
    exact ⟨3, by decide, by decide, by simp⟩
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h, Nat.minFac_dvd n, hn⟩
  refine ⟨n.minFac, Nat.minFac_prime h, ho.of_dvd_nat (Nat.minFac_dvd n), ?_⟩
  rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
    Nat.support_factorization, card_erase_of_mem hm]
  omega

private lemma limit_bounded_factors (r : ℕ) (x : ℕ → ℕ) (ho : ∀ i, Odd (x i))
    (hc : ∀ i, (x i).primeFactors.card ≤ r) : Nonempty (RatioLimit x) := by
  induction r generalizing x with
  | zero =>
    apply limit_constant (c := 1) (by decide)
    apply Eventually.of_forall
    intro i
    have h := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hc i)))
    exact h.resolve_left (by rintro hz; simpa [hz] using ho i)
  | succ r ih =>
    choose p hp hop hrest using fun i => remove_prime (ho i) (hc i)
    let a i := (x i).factorization (p i)
    let y i := ordCompl[p i] (x i)
    have hn i : x i ≠ 0 := by rintro hz; simpa [hz] using ho i
    obtain ⟨X⟩ := limit_prime_powers p a hp hop
    obtain ⟨Y⟩ := ih y (fun i => (ho i).of_dvd_nat (Nat.ordCompl_dvd _ _)) hrest
    have hm : (fun i => p i ^ a i * y i) = x :=
      funext fun i => Nat.ordProj_mul_ordCompl_eq_self _ _
    rw [← hm]
    exact limit_mul X Y (fun i => pow_pos (hp i).pos _) (fun i => Nat.ordCompl_pos _ (hn i))
      (fun i => (Nat.coprime_ordCompl (hp i) (hn i)).pow_left _)

/-- For a fixed positive rational abundancy and a fixed bound on the number
of distinct prime factors, there are only finitely many odd solutions. -/
theorem finite_odd_of_bounded_prime_count (a b r : ℕ) (ha : 0 < a) (hb : 0 < b) :
    {n : ℕ | Odd n ∧ n.primeFactors.card ≤ r ∧ b * σ 1 n = a * n}.Finite := by
  by_contra hinf
  change Set.Infinite _ at hinf
  choose x hmem hgt using hinf.exists_gt
  have ho i : Odd (x i) := (hmem i).1
  have hn i : x i ≠ 0 := by rintro hz; simpa [hz] using ho i
  have he i : b * σ 1 (x i) = a * x i := (hmem i).2.2
  obtain ⟨L⟩ := limit_bounded_factors r x ho (fun i => (hmem i).2.1)
  have hr i : ratio (x i) = (a : ℝ) / b := by
    apply (div_eq_div_iff (by exact_mod_cast hn i) (by exact_mod_cast hb.ne')).2
    exact_mod_cast (mul_comm _ _).trans (he i)
  have hl := tendsto_nhds_unique L.tends (tendsto_const_nhds.congr fun i => (hr i).symm)
  have hcross : L.num * b = a * L.den := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast L.den_pos.ne') (by exact_mod_cast hb.ne')).mp hl
  -- Any denominator contributed by an odd prime of unbounded exponent is even.
  -- The actual divisor sums cannot supply an extra factor of 2 in the limit.
  have hdodd : Odd L.den := by
    obtain ⟨i, hv⟩ := L.valuation.exists
    have h₁ := congrArg v₂ hcross
    have h₂ := congrArg v₂ (he i)
    rw [v₂_mul L.num_pos.ne' hb.ne', v₂_mul ha.ne' L.den_pos.ne'] at h₁
    rw [v₂_mul hb.ne' (sigma_pos 1 _ (hn i)).ne', v₂_mul ha.ne' (hn i), v₂_of_odd (ho i)] at h₂
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    have := Nat.prime_two.factorization_pos_of_dvd L.den_pos.ne' hd
    change 0 < v₂ L.den at this
    omega
  obtain ⟨i, hrig, hlarge⟩ :=
    ((L.rigid hdodd).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop L.den))).exists
  have heq : L.num * x i = σ 1 (x i) * L.den := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc
      b * (L.num * x i) = (L.num * b) * x i := by ac_rfl
      _ = (a * x i) * L.den := by rw [hcross]; ac_rfl
      _ = b * (σ 1 (x i) * L.den) := by rw [← he i]; ac_rfl
  have := hrig.2 heq
  have := hgt i
  omega

/-- A bound on the exponent of two extends the odd finiteness result to all
positive integers of fixed multiplicity and bounded prime count. -/
theorem finite_of_bounded_prime_count_and_two (k r A : ℕ) (hk : 0 < k) :
    {n : ℕ | Nat.IsPerfectFor n 1 k ∧ n.primeFactors.card ≤ r ∧ n.factorization 2 ≤ A}.Finite := by
  let S (t : ℕ) := {m : ℕ | Odd m ∧ m.primeFactors.card ≤ r ∧
    σ 1 (2 ^ t) * σ 1 m = (k * 2 ^ t) * m}
  have hS t : (S t).Finite := finite_odd_of_bounded_prime_count _ _ r
    (Nat.mul_pos hk (pow_pos (by decide) _)) (sigma_pos 1 _ (pow_ne_zero _ (by decide)))
  refine ((Set.finite_Iic A).biUnion (t := fun t => (fun m => 2 ^ t * m) '' S t)
    fun t _ => (hS t).image _).subset ?_
  rintro n ⟨hn, hc, ht⟩
  let t := n.factorization 2
  let m := ordCompl[2] n
  have hprod : 2 ^ t * m = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  refine Set.mem_biUnion ht ⟨m, ?_, hprod⟩
  refine ⟨?_, (Finset.card_le_card (Nat.primeFactors_mono (Nat.ordCompl_dvd n 2) hn.1.ne')).trans hc, ?_⟩
  · exact odd_part_odd hn.1.ne'
  · have hcop : (2 ^ t).Coprime m := (Nat.coprime_ordCompl Nat.prime_two hn.1.ne').pow_left _
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hprod, Nat.mul_assoc, hprod]
    simpa using hn.2

private lemma even_sigma_of_odd_exponent {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : Odd a) :
    Even (σ 1 (p ^ a)) := by
  rw [sigma_one_apply_prime_pow hp, Finset.even_sum_iff_even_card_odd]
  simpa [ho.pow, Nat.even_add_one] using ha

/-- Every odd prime with odd exponent supplies a factor of two to the divisor
sum. Only the odd primes with even exponent need a separate count. -/
theorem prime_count_le {n k : ℕ} (hk : 0 < k) (hn : Nat.IsPerfectFor n 1 k) :
    n.primeFactors.card ≤
      (n.primeFactors.filter fun p => p ≠ 2 ∧ Even (n.factorization p)).card +
        1 + k.factorization 2 + n.factorization 2 := by
  let E := n.primeFactors.filter fun p => p ≠ 2 ∧ Even (n.factorization p)
  let O := n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)
  let f p := σ 1 (p ^ n.factorization p)
  have hpos p (hp : p ∈ n.primeFactors) : 0 < f p :=
    sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hsig : σ 1 n = ∏ p ∈ n.primeFactors, f p :=
    isMultiplicative_sigma.multiplicative_factorization (σ 1) hn.1.ne'
  have hsum : O.card ≤ v₂ (σ 1 n) := by
    rw [hsig, v₂, Nat.factorization_prod_apply (fun p hp => (hpos p hp).ne')]
    calc
      O.card = ∑ _p ∈ O, 1 := by simp
      _ ≤ ∑ p ∈ O, (f p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hm, hne, ha⟩ := Finset.mem_filter.mp hp
        have hprime := Nat.prime_of_mem_primeFactors hm
        exact Nat.prime_two.factorization_pos_of_dvd (hpos p hm).ne'
          (even_iff_two_dvd.mp (even_sigma_of_odd_exponent hprime (hprime.odd_of_ne_two hne) ha))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
  have hall : n.primeFactors ⊆ insert 2 (E ∪ O) := by
    intro p hp
    by_cases h : p = 2
    · simp [h]
    · rcases Nat.even_or_odd (n.factorization p) with he | ho <;>
        simp [E, O, *]
  have hc := Finset.card_le_card hall
  have hu := Finset.card_union_le E O
  have hi := Finset.card_insert_le 2 (E ∪ O)
  have heq : σ 1 n = k * n := by simpa using hn.2
  rw [heq, v₂_mul hk.ne' hn.1.ne'] at hsum
  change n.primeFactors.card ≤ E.card + 1 + v₂ k + v₂ n
  omega

/-- It suffices to bound the number of odd primes with positive even exponent
and the exponent of two. Their bases and their individual exponents may vary. -/
theorem finite_of_bounded_even_exponent_count_and_two (k c A : ℕ) (hk : 0 < k) :
    {n : ℕ | Nat.IsPerfectFor n 1 k ∧
      (n.primeFactors.filter fun p => p ≠ 2 ∧ Even (n.factorization p)).card ≤ c ∧
      n.factorization 2 ≤ A}.Finite := by
  refine (finite_of_bounded_prime_count_and_two k (c + 1 + k.factorization 2 + A) A hk).subset ?_
  rintro n ⟨hn, hc, ht⟩
  exact ⟨hn, (prime_count_le hk hn).trans (by omega), ht⟩

/-- A fixed repeated-prime bound and a bound at the single prime 2 give a
finite family, even with no assumed exponent bound at odd primes. -/
theorem finite_of_bounded_repeated_primes_and_two (k B A : ℕ) (hk : 0 < k) :
    {n : ℕ | Nat.IsPerfectFor n 1 k ∧
      (∀ p ∈ n.primeFactors, 2 ≤ n.factorization p → p ≤ B) ∧ n.factorization 2 ≤ A}.Finite := by
  refine (finite_of_bounded_even_exponent_count_and_two k (B + 1) A hk).subset ?_
  rintro n ⟨hn, hB, ht⟩
  refine ⟨hn, ?_, ht⟩
  have hs : (n.primeFactors.filter fun p => p ≠ 2 ∧ Even (n.factorization p)) ⊆
      range (B + 1) := by
    intro p hp
    obtain ⟨hm, _, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hp
    have hpos := (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd hn.1.ne'
      (Nat.dvd_of_mem_primeFactors hm)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB p hm (by omega)))
  simpa using Finset.card_le_card hs

/-- The single-prime part of R2.H2 at 2. The valuation is zero for odd n. -/
def BoundAtTwo : Prop :=
  ∀ k ≥ 3, ∃ A : ℕ, ∀ n, Nat.IsPerfectFor n 1 k → n.factorization 2 ≤ A

/-- Under the original R2.H1, all of R2.H2 is equivalent to its instance at 2. -/
theorem h2_iff_bound_at_two (h₁ : H1) : H2 ↔ BoundAtTwo := by
  constructor
  · intro h₂ k hk
    obtain ⟨A, hA⟩ := h₂ k hk 2
    refine ⟨A, fun n hn => ?_⟩
    by_cases hm : 2 ∈ n.primeFactors
    · exact hA n hn 2 hm le_rfl
    · have hz := Finsupp.notMem_support_iff.mp (show 2 ∉ n.factorization.support from hm)
      simp [hz]
  · intro ht k hk B
    obtain ⟨b, hb⟩ := h₁ k hk
    obtain ⟨A, hA⟩ := ht k hk
    obtain ⟨M, hM⟩ := (finite_of_bounded_repeated_primes_and_two k b A (by omega)).bddAbove
    exact ⟨M, fun n hn p _ _ => (Nat.factorization_lt p hn.1.ne').le.trans
      (hM (show _ ∈ _ from ⟨hn, hb n hn, hA n hn⟩))⟩

theorem guy_of_h1_and_bound_at_two (h₁ : H1) (ht : BoundAtTwo) :
    type_of% @Erdos1053.erdos_1053.variants.guy :=
  OMA.R_Erdos1053_erdos_1053_variants_guy_R2.main h₁ ((h2_iff_bound_at_two h₁).2 ht)

/- Bounding the exponent at 2. -/

private lemma odd_squarefree_core_eq_one {m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hd : m ∣ 2 * σ 1 m) : m = 1 := by
  have hm : m ≠ 0 := by rintro rfl; simp at ho
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa [← even_iff_two_dvd] using ho)
  have hsigma := hcop.symm.dvd_of_dvd_mul_left hd
  have hsmall := (Nat.squarefree_iff_factorization_le_one hm).mp hs
  have h6 : m ∣ (3 : ℕ).factorial := by
    apply divides_of_full_prime_powers hm
    intro p hp
    refine Nat.dvd_factorial (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) ?_
    exact all_prime_powers_bounded (B := 1) hm hsigma
      (fun q _ hq => False.elim ((not_lt_of_ge (hsmall q)) hq)) p hp
  have table : ∀ j ∈ (6 : ℕ).divisors, Odd j → j ∣ σ 1 j → j = 1 := by decide
  exact table m (Nat.mem_divisors.mpr ⟨h6, by decide⟩) ho hsigma

/-- If the odd part has at most r prime factors of exponent at most E,
this exponent measures the possible gap between twice its abundancy and an
integer k, provided no divisor has abundancy exactly k/2. -/
def gapExponent (E : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let g := gapExponent E r
    max (g + 1) ((r + 2 + g) * E * (r + 1))

private lemma ratio_mul_of_coprime {u v : ℕ} (hc : u.Coprime v) :
    ratio (u * v) = ratio u * ratio v := by
  simp only [ratio, isMultiplicative_sigma.map_mul_of_coprime hc, Nat.cast_mul, div_mul_div_comm]

private lemma one_le_ratio {n : ℕ} (hn : 0 < n) : 1 ≤ ratio n := by
  rw [ratio, le_div_iff₀ (by exact_mod_cast hn), one_mul]
  exact_mod_cast self_le_sigma n

private lemma prime_power_increment {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (ratio (p ^ e) - 1) * ((p : ℝ) - 1) ≤ 1 := by
  have hpos : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [sub_mul, ratio_prime_pow hp, div_mul_cancel₀ _ (sub_pos.mpr hpos).ne', one_mul]
  have : 0 ≤ (p : ℝ)⁻¹ ^ e := by positivity
  linarith

private lemma ratio_le_pow_prime_count {n : ℕ} (hn : n ≠ 0) :
    ratio n ≤ (2 : ℝ) ^ n.primeFactors.card := by
  have hterm (p : ℕ) (hp : p.Prime) (e : ℕ) : σ 1 (p ^ e) ≤ 2 * p ^ e := by
    have hinc : 0 ≤ ratio (p ^ e) - 1 := sub_nonneg.mpr (one_le_ratio (pow_pos hp.pos _))
    have hbase : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    have hle : ratio (p ^ e) ≤ 2 := by
      linarith [prime_power_increment hp e, mul_le_mul_of_nonneg_left hbase hinc]
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast pow_pos hp.pos e)).mp hle
  have hsig : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization (σ 1) hn
  have hle : σ 1 n ≤ 2 ^ n.primeFactors.card * n := by
    calc
      _ = _ := hsig
      _ ≤ ∏ p ∈ n.primeFactors, 2 * p ^ n.factorization p :=
        Finset.prod_le_prod' fun p hp => hterm p (Nat.prime_of_mem_primeFactors hp) _
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Nat.prod_primeFactors_pow_factorization hn]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
  exact_mod_cast hle

private lemma integer_gap {k m : ℕ} (hm : m ≠ 0) (hne : 2 * σ 1 m ≠ k * m) :
    1 ≤ (m : ℝ) * |2 * ratio m - k| := by
  have hunit : (1 : ℝ) ≤ |2 * (σ 1 m : ℝ) - (k : ℝ) * m| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (2 : ℝ) * (σ 1 m : ℝ) + 1 ≤ (k : ℝ) * m := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (k : ℝ) * m + 1 ≤ 2 * (σ 1 m : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have he : (m : ℝ) * (2 * ratio m - k) = 2 * (σ 1 m : ℝ) - (k : ℝ) * m := by
    unfold ratio
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm]
  simpa only [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] using hunit

private lemma gap_of_bounded_primes (r E k m : ℕ) (hm : m ≠ 0)
    (hc : m.primeFactors.card ≤ r) (hE : ∀ p, m.factorization p ≤ E)
    (hne : ∀ d, d ∣ m → 2 * σ 1 d ≠ k * d) :
    1 ≤ (2 : ℝ) ^ gapExponent E r * |2 * ratio m - k| := by
  induction r generalizing m with
  | zero =>
    have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    have hm1 := (Nat.primeFactors_eq_empty.mp hempty).resolve_left hm
    simpa [hm1, gapExponent] using integer_gap hm (hne m (dvd_refl m))
  | succ r ih =>
    let g := gapExponent E r
    let Q := 2 ^ (r + 2 + g)
    have hstep : g + 1 ≤ gapExponent E (r + 1) := le_max_left _ _
    have hsize : (r + 2 + g) * E * (r + 1) ≤ gapExponent E (r + 1) := le_max_right _ _
    by_cases hsmall : ∀ p ∈ m.primeFactors, p ≤ Q
    -- Small bases bound the entire denominator m, so integer separation suffices.
    · have hQpos : 0 < Q := pow_pos (by decide) _
      have hmp : m ≤ 2 ^ ((r + 2 + g) * E * (r + 1)) := by
        calc
          m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
            Nat.prod_primeFactors_pow_factorization hm
          _ ≤ ∏ _p ∈ m.primeFactors, Q ^ E := Finset.prod_le_prod' fun p hp =>
            (Nat.pow_le_pow_left (hsmall p hp) _).trans (Nat.pow_le_pow_right hQpos (hE p))
          _ ≤ (Q ^ E) ^ (r + 1) := by simpa using Nat.pow_le_pow_right (pow_pos hQpos E) hc
          _ = _ := by simp [Q, pow_mul]
      have hreal : (m : ℝ) ≤ 2 ^ gapExponent E (r + 1) := by
        exact_mod_cast hmp.trans (Nat.pow_le_pow_right (by decide) hsize)
      exact (integer_gap hm (hne m (dvd_refl m))).trans
        (mul_le_mul_of_nonneg_right hreal (abs_nonneg _))
    · push Not at hsmall
      -- Removing a base above Q changes twice the abundancy by at most half
      -- the gap already proved for the remaining prime powers.
      obtain ⟨P, hP, hlarge⟩ := hsmall
      let z := ordCompl[P] m
      have hp := Nat.prime_of_mem_primeFactors hP
      have hz : z ≠ 0 := (Nat.ordCompl_pos P hm).ne'
      have hdvd : z ∣ m := Nat.ordCompl_dvd _ _
      have hcount : z.primeFactors.card ≤ r := by
        dsimp [z]
        rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
          Nat.support_factorization, card_erase_of_mem hP]
        omega
      have hprev := ih z hz hcount
        (fun p => ((Nat.factorization_le_iff_dvd hz hm).mpr hdvd p).trans (hE p))
        (fun d h => hne d (h.trans hdvd))
      let e := m.factorization P
      have hprod : ratio m = ratio (P ^ e) * ratio z := by
        calc
          ratio m = ratio (P ^ e * z) := congrArg ratio (Nat.ordProj_mul_ordCompl_eq_self m P).symm
          _ = _ := ratio_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)
      let C := (2 : ℝ) ^ g
      let R := (2 : ℝ) ^ r
      have hC : 0 < C := pow_pos (by norm_num) _
      have hR : ratio z ≤ R := (ratio_le_pow_prime_count hz).trans
        (pow_le_pow_right₀ (by norm_num) hcount)
      have hQ : 4 * C * R ≤ (P : ℝ) - 1 := by
        have hh : (Q : ℝ) + 1 ≤ P := by exact_mod_cast hlarge
        have heQ : (Q : ℝ) = 4 * C * R := by simp [Q, C, R, pow_add]; ring
        linarith
      have hinc := sub_nonneg.mpr (one_le_ratio (pow_pos hp.pos e))
      have hnear := (mul_le_mul_of_nonneg_left hQ hinc).trans (prime_power_increment hp e)
      have hdiff : (2 * C) * (2 * ratio m - 2 * ratio z) ≤ 1 := by
        rw [hprod]
        nlinarith only [hnear, mul_le_mul_of_nonneg_left hR
          (mul_nonneg (by positivity : 0 ≤ 4 * C) hinc)]
      have hzpos := one_le_ratio (Nat.pos_of_ne_zero hz)
      have hdir : 0 ≤ 2 * ratio m - 2 * ratio z := by
        rw [hprod]
        nlinarith only [mul_nonneg hinc (by linarith : 0 ≤ ratio z)]
      have htriangle := abs_sub_le (2 * ratio z) (2 * ratio m) (k : ℝ)
      rw [abs_sub_comm (2 * ratio z) (2 * ratio m), abs_of_nonneg hdir] at htriangle
      change 1 ≤ C * |2 * ratio z - k| at hprev
      have hnew : 1 ≤ 2 * C * |2 * ratio m - k| := by
        nlinarith only [hprev, hdiff, mul_le_mul_of_nonneg_left htriangle hC.le]
      have hc' : 2 * C ≤ (2 : ℝ) ^ gapExponent E (r + 1) := by
        simpa [C, pow_succ, mul_comm] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hstep
      exact hnew.trans (mul_le_mul_of_nonneg_right hc' (abs_nonneg _))

/-- An explicit bound at 2. The only excluded case is a divisor of the odd
part whose abundancy is exactly half the multiplier. -/
theorem two_exponent_le_of_no_odd_core {n k r E : ℕ} (hn : Nat.IsPerfectFor n 1 k)
    (hc : (ordCompl[2] n).primeFactors.card ≤ r)
    (hE : ∀ p, (ordCompl[2] n).factorization p ≤ E)
    (hne : ∀ d, d ∣ ordCompl[2] n → 2 * σ 1 d ≠ k * d) :
    n.factorization 2 ≤ gapExponent E r + r := by
  let m := ordCompl[2] n
  let a := n.factorization 2
  have hm : m ≠ 0 := (Nat.ordCompl_pos 2 hn.1.ne').ne'
  have hprod : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hcop : (2 ^ a).Coprime m := (Nat.coprime_ordCompl Nat.prime_two hn.1.ne').pow_left _
  have heq : σ 1 n = k * n := by simpa using hn.2
  have hrat : ratio (2 ^ a) * ratio m = k := by
    rw [← ratio_mul_of_coprime hcop, hprod, ratio, heq, Nat.cast_mul,
      mul_div_cancel_right₀ _ (by exact_mod_cast hn.1.ne')]
  have htwo : ratio (2 ^ a) = 2 - ((2 : ℝ) ^ a)⁻¹ := by
    simpa only [Nat.cast_ofNat, inv_pow, show (2 : ℝ) - 1 = 1 by norm_num, div_one] using
      ratio_prime_pow Nat.prime_two a
  have hdiff : (2 : ℝ) ^ a * (2 * ratio m - k) = ratio m := by
    rw [← hrat, htwo]
    field_simp
    ring
  have hpos := one_le_ratio (Nat.pos_of_ne_zero hm)
  have hnonneg : 0 ≤ 2 * ratio m - k := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 2 ^ a) h
    linarith
  have hgap := gap_of_bounded_primes r E k m hm hc hE hne
  rw [abs_of_nonneg hnonneg] at hgap
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  change (2 : ℝ) ^ a ≤ 2 ^ (gapExponent E r + r)
  calc
    _ ≤ 2 ^ a * (2 ^ gapExponent E r * (2 * ratio m - k)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 ^ a)
    _ = 2 ^ gapExponent E r * ratio m := by rw [mul_left_comm, hdiff]
    _ ≤ 2 ^ gapExponent E r * 2 ^ r := by
      exact mul_le_mul_of_nonneg_left ((ratio_le_pow_prime_count hm).trans
        (pow_le_pow_right₀ (by norm_num) hc)) (by positivity)
    _ = _ := (pow_add _ _ _).symm

/-- Exceeding the explicit bound forces a divisor of the odd part of abundancy
exactly k/2. -/
theorem odd_core_of_large_two_exponent {n k r E : ℕ} (hn : Nat.IsPerfectFor n 1 k)
    (hc : (ordCompl[2] n).primeFactors.card ≤ r)
    (hE : ∀ p, (ordCompl[2] n).factorization p ≤ E)
    (ha : gapExponent E r + r < n.factorization 2) :
    ∃ d, d ∣ ordCompl[2] n ∧ 2 * σ 1 d = k * d := by
  by_contra! h
  exact ha.not_ge (two_exponent_le_of_no_odd_core hn hc hE h)

/-- For odd k the exceptional equality at an odd divisor is impossible by parity. -/
theorem two_exponent_le_odd_multiplier {n k r E : ℕ} (hn : Nat.IsPerfectFor n 1 k) (hk : Odd k)
    (hc : (ordCompl[2] n).primeFactors.card ≤ r)
    (hE : ∀ p, (ordCompl[2] n).factorization p ≤ E) :
    n.factorization 2 ≤ gapExponent E r + r := by
  apply two_exponent_le_of_no_odd_core hn hc hE
  intro d hd he
  have ho := odd_part_odd hn.1.ne'
  exact (Nat.not_even_iff_odd.mpr (hk.mul (ho.of_dvd_nat hd)))
    (he ▸ (show Even (2 * σ 1 d) from ⟨σ 1 d, by omega⟩))

/-- For squarefree odd parts, the bound at 2 depends only on the number of
odd primes and works for every multiplier k ≥ 3. -/
theorem two_exponent_le_squarefree_odd_part {n k r : ℕ} (hk : 3 ≤ k)
    (hn : Nat.IsPerfectFor n 1 k) (hs : Squarefree (ordCompl[2] n))
    (hc : (ordCompl[2] n).primeFactors.card ≤ r) :
    n.factorization 2 ≤ gapExponent 1 r + r := by
  apply two_exponent_le_of_no_odd_core hn hc
    ((Nat.squarefree_iff_factorization_le_one (Nat.ordCompl_pos 2 hn.1.ne').ne').mp hs)
  intro d hd he
  have ho := odd_part_odd hn.1.ne'
  have hm := odd_squarefree_core_eq_one (ho.of_dvd_nat hd) (hs.squarefree_of_dvd hd)
    (he ▸ dvd_mul_left d k)
  simp [hm] at he
  omega

private lemma exponent_le_one_off_two {n p : ℕ} (hn : n ≠ 0) (hs : Squarefree (ordCompl[2] n))
    (hp : p ≠ 2) : n.factorization p ≤ 1 := by
  have hle := (Nat.squarefree_iff_factorization_le_one (Nat.ordCompl_pos 2 hn).ne').mp hs p
  rwa [Nat.factorization_ordCompl, Finsupp.erase_ne hp] at hle

/-- An explicit H2 bound for every prime in this family, independent of k and B. -/
theorem exponent_le_squarefree_odd_part {n k r : ℕ} (hk : 3 ≤ k)
    (hn : Nat.IsPerfectFor n 1 k) (hs : Squarefree (ordCompl[2] n))
    (hc : (ordCompl[2] n).primeFactors.card ≤ r) (p : ℕ) :
    n.factorization p ≤ max 1 (gapExponent 1 r + r) := by
  by_cases hp : p = 2
  · subst p
    exact le_max_of_le_right (two_exponent_le_squarefree_odd_part hk hn hs hc)
  · exact le_max_of_le_left (exponent_le_one_off_two hn.1.ne' hs hp)

/-- This restricted family is finite even when the multiplier varies. -/
theorem finite_squarefree_odd_part (r : ℕ) :
    {n : ℕ | (∃ k ≥ 3, Nat.IsPerfectFor n 1 k) ∧ Squarefree (ordCompl[2] n) ∧
      (ordCompl[2] n).primeFactors.card ≤ r}.Finite := by
  refine (finite_of_repeated_prime_powers_bounded (2 ^ (gapExponent 1 r + r))).subset ?_
  rintro n ⟨⟨k, hk, hn⟩, hs, hc⟩
  have he : σ 1 n = k * n := by simpa using hn.2
  refine ⟨hn.1, he ▸ dvd_mul_left n k, ?_⟩
  intro p _ hrep
  by_cases hp : p = 2
  · subst p
    exact Nat.pow_le_pow_right (by decide) (two_exponent_le_squarefree_odd_part hk hn hs hc)
  · exact False.elim ((not_lt_of_ge (exponent_le_one_off_two hn.1.ne' hs hp)) hrep)

end OMA.GuyH2
