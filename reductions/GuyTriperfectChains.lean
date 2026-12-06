import GuyTriperfect

/-!
# Successor chains at prime Mersenne indices

The ratio `2 ^ dedekindHeight n / n` can only increase on passing from a
divisor of `p + 1` to the odd prime `p`. At an odd index the two
complementary divisors of a Mersenne number have the same nonzero residue
modulo three. When that residue is two, each side contains a prime whose
successor contributes a factor of three.
-/

namespace OMA.GuyH2

/-- Travel from a divisor of an odd prime's successor to that prime, any
number of times. The initial divisor can be composite. -/
def PrimeSuccChain : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun d p : ℕ => p.Prime ∧ Odd p ∧ d ∣ p + 1)

private lemma height_ratio_of_dvd {b x u v : ℕ} (hx : x ≠ 0) (hd : b ∣ x)
    (hb : u * b ≤ v * 2 ^ dedekindHeight b) : u * x ≤ v * 2 ^ dedekindHeight x := by
  obtain ⟨c, rfl⟩ := hd
  rw [dedekindHeight_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx), pow_add]
  simpa only [← Nat.mul_assoc] using Nat.mul_le_mul hb (le_two_pow_dedekindHeight c)

/-- Every rational lower bound on the height ratio propagates up the chain. -/
theorem height_ratio_of_prime_succ_chain {b q u v : ℕ} (hc : PrimeSuccChain b q)
    (hb : u * b ≤ v * 2 ^ dedekindHeight b) : u * q ≤ v * 2 ^ dedekindHeight q := by
  induction hc with
  | refl => exact hb
  | tail _ he ih =>
    obtain ⟨hp, ho, hd⟩ := he
    rw [dedekindHeight_odd_prime hp ho]
    exact (Nat.mul_le_mul_left u (Nat.le_succ _)).trans
      (height_ratio_of_dvd (Nat.succ_ne_zero _) hd ih)

private lemma mersenne_mod_three {t : ℕ} (ht : Odd t) : mersenne t % 3 = 1 := by
  obtain ⟨k, rfl⟩ := ht
  have hpow : (2 : ZMod 3) ^ (2 * k + 1) = 2 := by
    rw [pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
  have hz : (mersenne (2 * k + 1) : ZMod 3) + 1 = 2 ^ (2 * k + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ZMod 3) (succ_mersenne (2 * k + 1))
  rw [hpow] at hz
  have hcast : (mersenne (2 * k + 1) : ZMod 3) = (1 : ℕ) := by linear_combination hz
  exact (ZMod.natCast_eq_natCast_iff' _ 1 3).mp hcast

private lemma prime_two_mod_three_dvd {n : ℕ} (hn : n % 3 = 2) :
    ∃ p, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, c, he⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p % 3 = 2
    · exact ⟨p, hp, h, c, he⟩
    have hm := hn
    rw [he, Nat.mul_mod] at hm
    have hc : c % 3 = 2 := by
      have hpmod := Nat.mod_lt p (by decide : 0 < 3)
      interval_cases z : p % 3 <;> simp_all
    have hlt : c < n := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < c by omega)
    obtain ⟨r, hr, hr₃, hd⟩ := ih c hlt hc
    exact ⟨r, hr, hr₃, hd.trans (he ▸ dvd_mul_left c p)⟩

private lemma height_of_two_mod_three {n : ℕ} (ho : Odd n) (hn : n % 3 = 2) :
    4 * (n + 1) ≤ 3 * 2 ^ dedekindHeight n := by
  obtain ⟨p, hp, hp₃, c, he⟩ := prime_two_mod_three_dvd hn
  have hpo := ho.of_dvd_nat (show p ∣ n from ⟨c, he⟩)
  have hc : 0 < c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have h₃ := height_ratio_of_dvd (x := p + 1) (u := 4) (v := 3) (by omega)
    (show 3 ∣ p + 1 by omega) (show 4 * 3 ≤ 3 * 2 ^ dedekindHeight 3 by decide +kernel)
  rw [← dedekindHeight_odd_prime hp hpo] at h₃
  have hmul := Nat.mul_le_mul h₃ (le_two_pow_dedekindHeight c)
  rw [he, dedekindHeight_mul hp.ne_zero hc.ne', pow_add]
  calc
    4 * (p * c + 1) ≤ 4 * (p + 1) * c := by nlinarith
    _ ≤ _ := by simpa only [Nat.mul_assoc] using hmul

/-- At an odd passing index, a divisor congruent to two modulo three has
height ratio strictly below three halves. Its cofactor supplies the factor
four thirds which improves the general bound of two. -/
theorem triperfect_mersenne_divisor_height_mod_three {a m d : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) (ht : Odd (a + 1))
    (hd : d ∣ mersenne (a + 1)) (hd₃ : d % 3 = 2) :
    2 * 2 ^ dedekindHeight d < 3 * d := by
  obtain ⟨c, he⟩ := hd
  have hm := mersenne_mod_three ht
  rw [he, Nat.mul_mod, hd₃] at hm
  have hc₃ : c % 3 = 2 := by
    have hcmod := Nat.mod_lt c (by decide : 0 < 3)
    interval_cases z : c % 3 <;> simp_all
  have hco := (mersenne_odd.mpr (Nat.succ_ne_zero a)).of_dvd_nat (he ▸ dvd_mul_left c d)
  have hc := height_of_two_mod_three hco hc₃
  have hh := mersenne_height_of_squarefree_odd_part (by decide) ho hs hn
  rw [show dedekindHeight 3 = 2 by decide +kernel] at hh
  have hpow : 2 ^ dedekindHeight d * 2 ^ dedekindHeight c = 2 * (d * c + 1) := by
    rw [← pow_add, ← dedekindHeight_mul (by omega : d ≠ 0) (by omega : c ≠ 0),
      ← he, hh, succ_mersenne, pow_succ, Nat.mul_comm]
  by_contra! h
  have hmul := Nat.mul_le_mul h hc
  have hle : 12 * (d * (c + 1)) ≤ 6 * (2 ^ dedekindHeight d * 2 ^ dedekindHeight c) := by
    nlinarith only [hmul]
  rw [hpow] at hle
  nlinarith [show 1 < d by omega]

private lemma order_dvd_iff_dvd_mersenne (q t : ℕ) :
    orderOf (2 : ZMod q) ∣ t ↔ q ∣ mersenne t := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff]
  have h : (mersenne t : ZMod q) + 1 = 2 ^ t := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ZMod q) (succ_mersenne t)
  rw [← h]
  simp

/-- The roots at prime index `t` have order `t`. For odd `t` each root is
one modulo `2 * t`. -/
theorem order_of_prime_index_mersenne_factor {t q : ℕ} (ht : t.Prime) (hq : q.Prime)
    (hd : q ∣ mersenne t) :
    orderOf (2 : ZMod q) = t ∧ (Odd t → 2 * t ∣ q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact t.Prime := ⟨ht⟩
  have ho := (mersenne_odd.mpr ht.ne_zero).of_dvd_nat hd
  have hq₂ : q ≠ 2 := by obtain ⟨k, hk⟩ := ho; omega
  have hz : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hord := orderOf_eq_prime (orderOf_dvd_iff_pow_eq_one.mp
    ((order_dvd_iff_dvd_mersenne q t).mpr hd)) (show (2 : ZMod q) ≠ 1 by
      intro h
      exact one_ne_zero (by linear_combination h : (1 : ZMod q) = 0))
  refine ⟨hord, fun hodd => ?_⟩
  have hd₁ := ZMod.orderOf_dvd_card_sub_one hz
  rw [hord] at hd₁
  exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd (by obtain ⟨u, hu⟩ := ho; omega) hd₁

/-- A chain reaching `q` excludes every multiple of the order of two modulo
`q` if its bottom divisor reaches height ratio two. Three halves suffices
when the order is odd and `q` is two modulo three. -/
theorem triperfect_excludes_chain_order {a m b q : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) (hq : q.Prime) (hc : PrimeSuccChain b q)
    (hbad : 2 * b ≤ 2 ^ dedekindHeight b ∨
      (Odd (orderOf (2 : ZMod q)) ∧ q % 3 = 2 ∧ 3 * b ≤ 2 * 2 ^ dedekindHeight b)) :
    ¬ orderOf (2 : ZMod q) ∣ a + 1 := by
  intro hd
  have hqm := (order_dvd_iff_dvd_mersenne q _).mp hd
  rcases hbad with h | ⟨hodd, hq₃, h⟩
  · have hlt : q < mersenne (a + 1) := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hqm) ?_
      rintro he
      exact (triperfect_exponent_shape ho hs hn).2.1 (he ▸ hq)
    have hlow := height_ratio_of_prime_succ_chain (v := 1) hc (by simpa using h)
    have hupp := (triperfect_mersenne_divisor_height ho hs hn hqm hlt).2
    omega
  · let s := orderOf (2 : ZMod q)
    have hqs : q ∣ mersenne s := (order_dvd_iff_dvd_mersenne q s).mp (dvd_refl _)
    have hs₁ : 1 < s := by
      have hpos : 0 < s := hodd.pos
      by_contra! hh
      have he : s = 1 := by omega
      rw [he, show mersenne 1 = 1 by decide] at hqs
      exact hq.not_dvd_one hqs
    have hcomp : ¬ (mersenne s).Prime := by
      intro hm
      have he := (Nat.prime_dvd_prime_iff_eq hq hm).mp hqs
      rw [he, mersenne_mod_three hodd] at hq₃
      contradiction
    have he := triperfect_index_eq_of_not_mersenne_prime ho hs hn hs₁ hd hcomp
    have hupp := triperfect_mersenne_divisor_height_mod_three ho hs hn (he ▸ hodd) hqm hq₃
    exact (Nat.not_le_of_gt hupp) (height_ratio_of_prime_succ_chain hc h)

private lemma safe_prime_factor {s : ℕ} (hq : (2 * s + 1).Prime) (hm : s % 4 = 3) :
    2 * s + 1 ∣ mersenne s := by
  let q := 2 * s + 1
  have : Fact q.Prime := ⟨hq⟩
  have hq₂ : 2 < q := by dsimp [q]; omega
  have hz : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq₂) hd
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq₂.ne').mpr
    (Or.inr (by dsimp [q]; omega))
  have hx₀ : x ≠ 0 := by intro he; rw [he, zero_mul] at hx; exact hz hx
  have hpow := ZMod.pow_card_sub_one_eq_one hx₀
  rw [show q - 1 = 2 * s by simp [q], pow_mul, pow_two, ← hx] at hpow
  exact (order_dvd_iff_dvd_mersenne q s).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow)

/-- If `2s+1` is prime and `s` is 11 modulo 12, a divisor of `s+1` with
height ratio at least three halves rules out every multiple of `s`. -/
theorem triperfect_excludes_safe_prime_factor {a m b s : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) (hq : (2 * s + 1).Prime) (hm : s % 12 = 11)
    (hd : b ∣ s + 1) (hb : 3 * b ≤ 2 * 2 ^ dedekindHeight b) : ¬ s ∣ a + 1 := by
  let q := 2 * s + 1
  have hroot := safe_prime_factor hq (by omega)
  have hord := (order_dvd_iff_dvd_mersenne q s).mpr hroot
  have hodd : Odd s := ⟨s / 2, by omega⟩
  have hchain : PrimeSuccChain b q := Relation.ReflTransGen.single
    ⟨hq, ⟨s, rfl⟩, hd.trans (show s + 1 ∣ q + 1 from ⟨2, by dsimp [q]; omega⟩)⟩
  have hex := triperfect_excludes_chain_order ho hs hn hq hchain
    (Or.inr ⟨hodd.of_dvd_nat hord, by omega, hb⟩)
  exact fun h => hex (hord.trans h)

/-- The seed `21 = 3 * 7` has height five. Every multiple of an index
`s ≡ 83 (mod 84)` with `2s+1` prime is excluded. -/
theorem triperfect_excludes_83_mod_84 {a m s : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) (hm : s % 84 = 83)
    (hq : (2 * s + 1).Prime) : ¬ s ∣ a + 1 :=
  triperfect_excludes_safe_prime_factor ho hs hn hq (by omega)
    (show 21 ∣ s + 1 by omega) (by decide +kernel)

/-- Dirichlet's theorem supplies excluded indices beyond every bound with
*all* their prime factors beyond that bound. The indices produced here
have the form `(q-1)/2` for a prime `q`. -/
theorem exists_excluded_index_with_large_prime_factors (B : ℕ) :
    ∃ s > B, s % 84 = 83 ∧ (2 * s + 1).Prime ∧
      (∀ p, p.Prime → p ∣ s → B < p) ∧
      ∀ a m, Odd m → Squarefree m → Nat.IsPerfectFor (2 ^ a * m) 1 3 → ¬ s ∣ a + 1 := by
  let K := 168 * B.factorial
  have hK : 1 ≤ K := Nat.mul_pos (by decide : 0 < 168) (Nat.factorial_pos _)
  have hcop : (K - 1).Coprime K := (Nat.coprime_self_sub_left hK).mpr (Nat.coprime_one_left _)
  obtain ⟨q, hlarge, hq, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * B + 3)
    (Nat.ne_of_gt hK) hcop
  have hd : K ∣ q + 1 := Nat.modEq_zero_iff_dvd.mp <| calc
    q + 1 ≡ (K - 1) + 1 [MOD K] := hmod.add_right 1
    _ ≡ 0 [MOD K] := by rw [Nat.sub_add_cancel hK]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  obtain ⟨c, hc⟩ := hd
  obtain ⟨s, he⟩ := hq.odd_of_ne_two (by omega)
  have hmult : s + 1 = 84 * B.factorial * c := by
    change q + 1 = 168 * B.factorial * c at hc
    nlinarith only [hc, he]
  have h₈₄ : 84 ∣ s + 1 := ⟨B.factorial * c, by rw [hmult, Nat.mul_assoc]⟩
  have hres : s % 84 = 83 := by omega
  have hprime : (2 * s + 1).Prime := he ▸ hq
  refine ⟨s, by omega, hres, hprime, ?_, fun _ _ ho hs hn =>
    triperfect_excludes_83_mod_84 ho hs hn hres hprime⟩
  intro p hp hps
  by_contra! hsmall
  have hfac := Nat.dvd_factorial hp.pos hsmall
  have hnext : p ∣ s + 1 := hmult ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hfac 84) c
  exact hp.not_dvd_one ((Nat.dvd_add_right hps).mp hnext)

/-- The excluded orders themselves can have arbitrarily large least prime
factor. Every multiple of each such order is excluded. -/
theorem exists_excluded_order_with_large_prime_factors (B : ℕ) :
    ∃ q d : ℕ, q.Prime ∧ q % 168 = 167 ∧ d = orderOf (2 : ZMod q) ∧ Odd d ∧ B < d ∧
      (∀ p, p.Prime → p ∣ d → B < p) ∧
      ∀ a m, Odd m → Squarefree m → Nat.IsPerfectFor (2 ^ a * m) 1 3 → ¬ d ∣ a + 1 := by
  obtain ⟨s, _, hm, hq, hlarge, _⟩ := exists_excluded_index_with_large_prime_factors B
  let q := 2 * s + 1
  let d := orderOf (2 : ZMod q)
  have hd : d ∣ s := (order_dvd_iff_dvd_mersenne q s).mpr (safe_prime_factor hq (by omega))
  have ho : Odd d := (show Odd s from ⟨s / 2, by omega⟩).of_dvd_nat hd
  have hd₁ : d ≠ 1 := by
    intro he
    have hdiv : d ∣ 1 := by rw [he]
    exact hq.not_dvd_one ((order_dvd_iff_dvd_mersenne q 1).mp hdiv)
  have hpr (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) := hlarge p hp (hpd.trans hd)
  have hmin := Nat.minFac_dvd d
  have hB := (hpr _ (Nat.minFac_prime hd₁) hmin).trans_le (Nat.le_of_dvd ho.pos hmin)
  have hc : PrimeSuccChain 21 q :=
    Relation.ReflTransGen.single ⟨hq, ⟨s, rfl⟩, by dsimp [q]; omega⟩
  refine ⟨q, d, hq, by dsimp [q]; omega, rfl, ho, hB, hpr, fun _ _ hodd hs hn => ?_⟩
  exact triperfect_excludes_chain_order hodd hs hn hq hc
    (Or.inr ⟨ho, by omega, by decide +kernel⟩)

/-- A two-step chain excludes the prime index 1129 and all its multiples.
The root has order 1129, and `15 ∣ 29+1`, `29 ∣ 33871+1`. -/
theorem triperfect_excludes_1129 {a m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) : ¬ 1129 ∣ a + 1 := by
  have hq : Nat.Prime 33871 := by norm_num1
  have hpow : (2 : ZMod 33871) ^ 1129 = 1 := by reduce_mod_char
  have hd := (order_dvd_iff_dvd_mersenne 33871 1129).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow)
  have ht := (order_of_prime_index_mersenne_factor (by norm_num1 : Nat.Prime 1129) hq hd).1
  have h₁ : PrimeSuccChain 15 29 := Relation.ReflTransGen.single ⟨by decide, by decide, by decide⟩
  have hc : PrimeSuccChain 15 33871 := h₁.tail ⟨hq, by decide, by decide⟩
  simpa only [ht] using triperfect_excludes_chain_order ho hs hn hq hc (Or.inl (by decide +kernel))

/-- The factor at this prime index has height 24. Its height ratio is
between three halves and two, so the sharper bound applies. -/
theorem triperfect_excludes_prime_5332991 : Nat.Prime 5332991 ∧ dedekindHeight 10665983 = 24 ∧
    ∀ a m, Odd m → Squarefree m → Nat.IsPerfectFor (2 ^ a * m) 1 3 → ¬ 5332991 ∣ a + 1 := by
  have hq : Nat.Prime 10665983 := by norm_num1
  refine ⟨by norm_num1, ?_, fun _ _ ho hs hn => triperfect_excludes_83_mod_84 ho hs hn
    (by decide) hq⟩
  rw [dedekindHeight_odd_prime hq (by decide), show 10665983 + 1 = 16384 * 651 by decide,
    dedekindHeight_mul (by decide : 16384 ≠ 0) (by decide : 651 ≠ 0)]
  decide +kernel

end OMA.GuyH2
