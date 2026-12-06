import GuyTriperfectIndexGcd

/-!
# The residual factor at a semiprime Mersenne index

For `t = p*q` with both proper-index Mersenne numbers prime, remove each of
these primes once to form the residual factor. When the index is coprime to
its Mersenne number, the residual primes have order exactly `t`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OMA.GuyH2

/-- The product of the distinct proper-index Mersenne primes at a semiprime index. -/
def semiprimeMersenneBase (p q : ℕ) : ℕ :=
  if p = q then mersenne p else mersenne p * mersenne q

/-- The quotient after removing each proper-index Mersenne prime once. -/
def semiprimeMersenneResidual (p q : ℕ) : ℕ :=
  mersenne (p * q) / semiprimeMersenneBase p q

private lemma base_parts_dvd (p q : ℕ) :
    mersenne p ∣ semiprimeMersenneBase p q ∧ mersenne q ∣ semiprimeMersenneBase p q := by
  by_cases h : p = q
  · subst q
    simp [semiprimeMersenneBase]
  · simp [semiprimeMersenneBase, h]

private lemma coprime_mersenne_primes {p q : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) (hne : p ≠ q) : (mersenne p).Coprime (mersenne q) :=
  (Nat.coprime_primes hp hq).mpr (strictMono_mersenne.injective.ne hne)

/-- At a square index the single proper-index prime divides the full Mersenne number.
At a product of distinct exponents both proper-index primes divide it together. -/
theorem semiprime_mersenne_base_dvd {p q : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) : semiprimeMersenneBase p q ∣ mersenne (p * q) := by
  have hpd := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q)
  have hqd := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p)
  unfold semiprimeMersenneBase
  split
  · exact hpd
  next h => exact (coprime_mersenne_primes hp hq h).mul_dvd_of_dvd_of_dvd hpd hqd

private lemma base_mul_residual {p q : ℕ} (hp : (mersenne p).Prime) (hq : (mersenne q).Prime) :
    semiprimeMersenneBase p q * semiprimeMersenneResidual p q = mersenne (p * q) :=
  Nat.mul_div_cancel' (semiprime_mersenne_base_dvd hp hq)

private lemma order_dvd_mersenne (r d : ℕ) :
    orderOf (2 : ZMod r) ∣ d ↔ r ∣ mersenne d := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, mersenne,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

/-- Modulo `M_p`, the geometric cofactor of `M_p` has residue `q`. -/
private lemma coprime_residual_part {p q B C : ℕ} (hp : (mersenne p).Prime) (hq : q.Prime)
    (hne : q ≠ mersenne p) (hd : mersenne p ∣ B) (hBC : B * C = mersenne (p * q)) :
    (mersenne p).Coprime C := by
  let S := ∑ i ∈ range q, ((2 : ℕ) ^ p) ^ i
  have hgeom : mersenne (p * q) = mersenne p * S := by
    rw [mersenne, pow_mul, ← geom_sum_mul_of_one_le Nat.one_le_two_pow]
    exact mul_comm _ _
  have hdS : C ∣ S := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by
    rw [← hgeom, ← hBC]
    exact mul_dvd_mul_right hd C)
  apply Nat.Coprime.of_dvd_right hdS
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((order_dvd_mersenne (mersenne p) p).mpr dvd_rfl)
  have hz := (ZMod.natCast_eq_zero_iff S (mersenne p)).mpr h
  have hqz : (q : ZMod (mersenne p)) = 0 := by simpa [S, hpow] using hz
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((ZMod.natCast_eq_zero_iff q (mersenne p)).mp hqz)).symm

/-- Coprimality of the index ensures that each proper-index Mersenne prime
occurs exactly once, even when the exponent is a prime square. -/
theorem semiprime_mersenne_base_coprime_residual {p q : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) (hc : (p * q).Coprime (mersenne (p * q))) :
    (semiprimeMersenneBase p q).Coprime (semiprimeMersenneResidual p q) := by
  obtain ⟨hpq, hqp⟩ := (coprime_semiprime_index_iff hp hq).mp hc
  obtain ⟨hpd, hqd⟩ := base_parts_dvd p q
  have hBC := base_mul_residual hp hq
  have hpc := coprime_residual_part hp hq.of_mersenne hqp hpd hBC
  have hqc := coprime_residual_part hq hp.of_mersenne hpq hqd (by rwa [mul_comm q p])
  unfold semiprimeMersenneBase
  split
  · exact hpc
  · exact Nat.coprime_mul_iff_left.mpr ⟨hpc, hqc⟩

private lemma prime_dvd_base_iff {p q r : ℕ} (hr : r.Prime) :
    r ∣ semiprimeMersenneBase p q ↔ r ∣ mersenne p ∨ r ∣ mersenne q := by
  by_cases h : p = q
  · subst q
    simp [semiprimeMersenneBase]
  · simp [semiprimeMersenneBase, h, hr.dvd_mul]

private lemma order_eq_of_primitive {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : r ∣ mersenne (p * q)) (hnp : ¬ r ∣ mersenne p) (hnq : ¬ r ∣ mersenne q) :
    orderOf (2 : ZMod r) = p * q := by
  obtain ⟨u, v, hu, hv, he⟩ := exists_dvd_and_dvd_of_dvd_mul ((order_dvd_mersenne r _).mpr hd)
  have hu' : u = p := ((Nat.dvd_prime hp).mp hu).resolve_left (fun h => hnq
    ((order_dvd_mersenne r q).mp (by simpa only [he, h, one_mul] using hv)))
  have hv' : v = q := ((Nat.dvd_prime hq).mp hv).resolve_left (fun h => hnp
    ((order_dvd_mersenne r p).mp (by simpa only [he, h, mul_one] using hu)))
  simpa only [hu', hv'] using he

/-- Membership in the residual factor can be tested by multiplicative order
without factoring the Mersenne number. Both directions include square indices. -/
theorem prime_dvd_semiprime_residual_iff_order {p q r : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) (hc : (p * q).Coprime (mersenne (p * q))) (hr : r.Prime) :
    r ∣ semiprimeMersenneResidual p q ↔ orderOf (2 : ZMod r) = p * q := by
  have hBC := base_mul_residual hp hq
  have hcop := semiprime_mersenne_base_coprime_residual hp hq hc
  constructor
  · intro hd
    have hnB : ¬ r ∣ semiprimeMersenneBase p q := by
      intro h
      exact hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hd)
    obtain ⟨hnp, hnq⟩ := not_or.mp (fun h => hnB ((prime_dvd_base_iff hr).mpr h))
    apply order_eq_of_primitive hp.of_mersenne hq.of_mersenne _ hnp hnq
    rw [← hBC]
    exact dvd_mul_of_dvd_right hd _
  · intro he
    have hd := (order_dvd_mersenne r (p * q)).mp (dvd_of_eq he)
    rw [← hBC] at hd
    apply (hr.dvd_mul.mp hd).resolve_left
    intro h
    rcases (prime_dvd_base_iff hr).mp h with h | h
    · have hsmall := (order_dvd_mersenne r p).mpr h
      rw [he] at hsmall
      exact (Nat.not_dvd_of_pos_of_lt hp.of_mersenne.pos
        (by simpa using Nat.mul_lt_mul_of_pos_left hq.of_mersenne.one_lt hp.of_mersenne.pos)) hsmall
    · have hsmall := (order_dvd_mersenne r q).mpr h
      rw [he, mul_comm p q] at hsmall
      exact (Nat.not_dvd_of_pos_of_lt hq.of_mersenne.pos
        (by simpa using Nat.mul_lt_mul_of_pos_left hp.of_mersenne.one_lt hq.of_mersenne.pos)) hsmall

/-- Complete multiplicativity follows by permuting the lists of prime factors. -/
private lemma tree_mul_of_factors {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    oddPrimeTreeProduct (x * y) = oddPrimeTreeProduct x * oddPrimeTreeProduct y := by
  change ((x * y).primeFactorsList.map _).prod =
    (x.primeFactorsList.map _).prod * (y.primeFactorsList.map _).prod
  rw [← List.prod_append, ← List.map_append]
  exact ((Nat.perm_primeFactorsList_mul hx hy).map _).prod_eq

/-- Applying the public height and tree identities to Euclid's even perfect
number gives both evaluations at a Mersenne prime. -/
private lemma height_tree_mersenne_prime {p : ℕ} (hp : (mersenne p).Prime) :
    dedekindHeight (mersenne p) = p ∧ oddPrimeTreeProduct (mersenne p) = mersenne p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.of_mersenne.ne_zero
  have ho := mersenne_odd.mpr (Nat.succ_ne_zero k)
  have h₂ : σ 1 (2 ^ k) = mersenne (k + 1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2)]
    simp [mersenne]
  have hperf : Nat.IsPerfectFor (2 ^ k * mersenne (k + 1)) 1 2 := by
    refine ⟨Nat.mul_pos (by positivity) hp.pos, ?_⟩
    change σ 1 (2 ^ k * mersenne (k + 1)) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime (ho.coprime_two_left.pow_left k), h₂,
      show σ 1 (mersenne (k + 1)) = mersenne (k + 1) + 1 by simp [sigma_one_apply, hp],
      succ_mersenne, pow_succ]
    ring
  simpa only [show dedekindHeight 2 = 1 by decide +kernel,
    show oddPrimeTreeProduct 2 = 1 by decide +kernel, one_mul] using
    (squarefree_odd_part_iff_height_and_tree (by decide) ho hp.prime.squarefree).mp hperf

private lemma base_height_tree {p q : ℕ} (hp : (mersenne p).Prime) (hq : (mersenne q).Prime) :
    dedekindHeight (semiprimeMersenneBase p q) = (if p = q then p else p + q) ∧
    oddPrimeTreeProduct (semiprimeMersenneBase p q) = semiprimeMersenneBase p q ∧
    Squarefree (semiprimeMersenneBase p q) := by
  obtain ⟨hpD, hpT⟩ := height_tree_mersenne_prime hp
  by_cases h : p = q
  · simp only [semiprimeMersenneBase, if_pos h]
    exact ⟨hpD, hpT, hp.prime.squarefree⟩
  · obtain ⟨hqD, hqT⟩ := height_tree_mersenne_prime hq
    simp only [semiprimeMersenneBase, if_neg h, dedekindHeight_mul hp.ne_zero hq.ne_zero,
      tree_mul_of_factors hp.ne_zero hq.ne_zero, hpD, hqD, hpT, hqT, true_and]
    exact Nat.squarefree_mul_iff.mpr
      ⟨coprime_mersenne_primes hp hq h, hp.prime.squarefree, hq.prime.squarefree⟩

/-- The height required of the residual factor by the triperfect equation. -/
def semiprimeResidualHeight (p q : ℕ) : ℕ :=
  if p = q then p ^ 2 - p + 1 else (p - 1) * (q - 1)

private lemma base_add_residual_height {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (if p = q then p else p + q) + semiprimeResidualHeight p q = p * q + 1 := by
  by_cases h : p = q
  · subst q
    have := Nat.le_mul_of_pos_right p hp.pos
    simp [semiprimeResidualHeight, pow_two]
    omega
  · simp only [semiprimeResidualHeight, if_neg h]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

/-- Cancel the common factor of three and the base before dividing the tree product. -/
private lemma cancel_three_base (B X : ℕ) :
    let g := Nat.gcd 3 B
    let s := 3 / g
    (3 ∣ B * X ↔ s ∣ X) ∧ (s ∣ X → (B * X) / 3 = (B / g) * (X / s)) := by
  let g := Nat.gcd 3 B
  let s := 3 / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B (by decide)
  have h₃ : g * s = 3 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 3 B)
  have hB : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right 3 B)
  have hc : s.Coprime (B / g) := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · calc
      3 ∣ B * X ↔ g * s ∣ g * ((B / g) * X) := by rw [← mul_assoc, h₃, hB]
      _ ↔ s ∣ X := (Nat.mul_dvd_mul_iff_left hg).trans hc.dvd_mul_left
  · intro hd
    have hX : s * (X / s) = X := Nat.mul_div_cancel' hd
    apply Nat.div_eq_of_eq_mul_right (by decide : 0 < 3)
    calc
      B * X = (g * (B / g)) * (s * (X / s)) := by rw [hB, hX]
      _ = (g * s) * ((B / g) * (X / s)) := by ac_rfl
      _ = _ := by rw [h₃]

private lemma split_height_tree {p q : ℕ} (hp : (mersenne p).Prime) (hq : (mersenne q).Prime) :
    let B := semiprimeMersenneBase p q
    let C := semiprimeMersenneResidual p q
    (dedekindHeight (mersenne (p * q)) = p * q - 1 + 2 ↔
      dedekindHeight C = semiprimeResidualHeight p q) ∧
    oddPrimeTreeProduct (mersenne (p * q)) = B * oddPrimeTreeProduct C ∧ Squarefree B := by
  have hBC := base_mul_residual hp hq
  have hpos := Nat.mul_pos hp.of_mersenne.pos hq.of_mersenne.pos
  have hne := (mersenne_pos.mpr hpos).ne'
  rw [← hBC] at hne
  obtain ⟨hBH, hBT, hsf⟩ := base_height_tree hp hq
  have hB := left_ne_zero_of_mul hne
  have hC := right_ne_zero_of_mul hne
  dsimp only
  rw [← hBC, dedekindHeight_mul hB hC, hBH, tree_mul_of_factors hB hC, hBT]
  refine ⟨?_, rfl, hsf⟩
  have := base_add_residual_height hp.of_mersenne hq.of_mersenne
  omega

/-- The exact residual test uses only the factor left after stripping the
proper-index Mersenne primes. Its equivalence also holds at noncoprime indices. -/
theorem exists_triperfect_semiprime_iff {p q : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) :
    (∃ m, Odd m ∧ Squarefree m ∧ Nat.IsPerfectFor (2 ^ (p * q - 1) * m) 1 3) ↔
      let B := semiprimeMersenneBase p q
      let C := semiprimeMersenneResidual p q
      let g := Nat.gcd 3 B
      let s := 3 / g
      dedekindHeight C = semiprimeResidualHeight p q ∧ s ∣ oddPrimeTreeProduct C ∧
        Squarefree (oddPrimeTreeProduct C / s) ∧ (B / g).Coprime (oddPrimeTreeProduct C / s) := by
  let B := semiprimeMersenneBase p q
  let X := oddPrimeTreeProduct (semiprimeMersenneResidual p q)
  let g := Nat.gcd 3 B
  have ht : p * q - 1 + 1 = p * q := Nat.sub_add_cancel (Nat.mul_pos hp.of_mersenne.pos hq.of_mersenne.pos)
  obtain ⟨hD, hT, hB⟩ := split_height_tree hp hq
  have hfg : Squarefree (B / g) := hB.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 3 B))
  obtain ⟨hd, hdiv⟩ := cancel_three_base B X
  dsimp only
  rw [exists_triperfect_squarefree_odd_part_iff, ht, hD, hT]
  change (_ ∧ 3 ∣ B * X ∧ Squarefree (B * X / 3)) ↔ _
  rw [hd]
  refine and_congr_right fun _ => and_congr_right fun hs => ?_
  rw [hdiv hs, Nat.squarefree_mul_iff]
  tauto

/-- The residual test gives the actual odd part of each passing semiprime index. -/
theorem triperfect_semiprime_odd_part {p q m : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ (p * q - 1) * m) 1 3) :
    let B := semiprimeMersenneBase p q
    let C := semiprimeMersenneResidual p q
    let g := Nat.gcd 3 B
    m = (B / g) * (oddPrimeTreeProduct C / (3 / g)) := by
  have ht : p * q - 1 + 1 = p * q := Nat.sub_add_cancel (Nat.mul_pos hp.of_mersenne.pos hq.of_mersenne.pos)
  have he := tree_product_of_squarefree_odd_part (by decide) ho hs hn
  rw [ht, (split_height_tree hp hq).2.1, show oddPrimeTreeProduct 3 = 3 by decide +kernel] at he
  have hd := (exists_triperfect_semiprime_iff hp hq).mp ⟨m, ho, hs, hn⟩
  have hdiv := (cancel_three_base _ _).2 hd.2.1
  rwa [he, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hdiv

private lemma coprime_three_mul_two_pow {b : ℕ} (a : ℕ) (hb : b.Prime) (h₃ : 3 < b) :
    b.Coprime (3 * 2 ^ a) :=
  (hb.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h₃)).mul_right
    ((hb.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
      (by omega))).pow_right a)

/-- Two distinct prime divisors of a passing Mersenne number cannot be joined
by a successor chain with lower endpoint greater than three. The lower prime
would divide both the Mersenne factor and a successor in the divisor-sum product. -/
theorem triperfect_excludes_mersenne_root_chain {a m b r : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) (hb : b.Prime) (h₃ : 3 < b)
    (hbM : b ∣ mersenne (a + 1)) (hc : PrimeSuccChain b r) (hne : b ≠ r) :
    ¬ r ∣ mersenne (a + 1) := by
  let P := ∏ v ∈ m.primeFactors, (v + 1)
  have he : mersenne (a + 1) * P = (3 * 2 ^ a) * m := by
    simpa only [P, mul_assoc] using squarefree_odd_part_product ho hs hn
  have in_m {u : ℕ} (hu : u.Prime) (hu₃ : 3 < u) (hd : u ∣ mersenne (a + 1) * P) : u ∣ m :=
    (coprime_three_mul_two_pow a hu hu₃).dvd_of_dvd_mul_left (he ▸ hd)
  have in_P {u v : ℕ} (hv : v.Prime) (hvm : v ∣ m) (huv : u ∣ v + 1) : u ∣ P :=
    huv.trans (Finset.dvd_prod_of_mem (fun v : ℕ => v + 1) (Nat.mem_primeFactors.mpr ⟨hv, hvm, hs.ne_zero⟩))
  have hbP : ¬ b ∣ P := by
    intro hd
    have hsq := Nat.mul_dvd_mul hbM hd
    rw [he] at hsq
    have hcop := coprime_three_mul_two_pow a hb h₃
    exact Nat.squarefree_iff_prime_squarefree.mp hs b hb ((hcop.mul_left hcop).dvd_of_dvd_mul_left hsq)
  have trace : r.Prime ∧ 5 ≤ r ∧ (r ∣ m → b = r) := by
    clear hne
    induction hc with
    | refl =>
      obtain ⟨k, hk⟩ := hb.odd_of_ne_two (by omega)
      exact ⟨hb, by omega, fun _ => rfl⟩
    | tail _ step ih =>
      obtain ⟨hv, hov, huv⟩ := step
      obtain ⟨hu, hu₅, ih⟩ := ih
      have hle := Nat.le_of_dvd (Nat.succ_pos _) huv
      obtain ⟨k, hk⟩ := hov
      refine ⟨hv, by omega, fun hvm => ?_⟩
      have hd := in_P hv hvm huv
      have heqb := ih (in_m hu (by omega) (dvd_mul_of_dvd_right hd _))
      exact False.elim (hbP (heqb ▸ hd))
  intro hrM
  exact hne (trace.2.2 (in_m trace.1 (by have := trace.2.1; omega) (dvd_mul_of_dvd_left hrM _)))

/-- A collision certificate at index `d` rules out every multiple of `d`. -/
private lemma collision_excludes_multiples {b r d : ℕ} (hb : b.Prime) (h₃ : 3 < b)
    (hbM : b ∣ mersenne d) (hrM : r ∣ mersenne d) (hchain : PrimeSuccChain b r) (hne : b ≠ r)
    {a m : ℕ} (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) :
    ¬ d ∣ a + 1 := by
  intro hd
  have hM := Nat.pow_sub_one_dvd_pow_sub_one 2 hd
  exact triperfect_excludes_mersenne_root_chain ho hs hn hb h₃ (hbM.trans hM) hchain hne (hrM.trans hM)

/-- A proper-index prime above three already uses its one copy in the odd part.
A chain from that prime to a residual root excludes every multiple of the index. -/
theorem semiprime_successor_collision {p q b r a m : ℕ} (hp : (mersenne p).Prime)
    (hq : (mersenne q).Prime) (hc : (p * q).Coprime (mersenne (p * q)))
    (hb : b.Prime) (h₃ : 3 < b) (hbB : b ∣ semiprimeMersenneBase p q)
    (hrC : r ∣ semiprimeMersenneResidual p q) (hchain : PrimeSuccChain b r)
    (ho : Odd m) (hs : Squarefree m) (hn : Nat.IsPerfectFor (2 ^ a * m) 1 3) :
    ¬ p * q ∣ a + 1 := by
  have hrM : r ∣ mersenne (p * q) := by
    rw [← base_mul_residual hp hq]
    exact dvd_mul_of_dvd_right hrC _
  apply collision_excludes_multiples hb h₃ (hbB.trans (semiprime_mersenne_base_dvd hp hq))
    hrM hchain _ ho hs hn
  rintro rfl
  have hcop := semiprime_mersenne_base_coprime_residual hp hq hc
  exact hb.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hbB hrC)

/-- At index 51, the root 103 has ratio `128/103` and its successor tree
contains seven through 13. The full Mersenne number has height 54. -/
theorem semiprime_collision_51 :
    orderOf (2 : ZMod 103) = 51 ∧ dedekindHeight 103 = 7 ∧ dedekindHeight (mersenne 51) = 54 ∧
      PrimeSuccChain 7 103 ∧
      ∀ a m, Odd m → Squarefree m → Nat.IsPerfectFor (2 ^ a * m) 1 3 → ¬ 51 ∣ a + 1 := by
  have hc : PrimeSuccChain 7 13 := Relation.ReflTransGen.single ⟨by decide, by decide, by decide⟩
  have hchain : PrimeSuccChain 7 103 := hc.tail ⟨by decide, by decide, by decide⟩
  have hrM : 103 ∣ mersenne (3 * 17) := by decide +kernel
  refine ⟨order_eq_of_primitive (by decide : Nat.Prime 3) (by decide : Nat.Prime 17) hrM
    (by decide) (by decide), by decide +kernel, ?_, hchain, fun _ _ ho hs hn => ?_⟩
  · rw [show mersenne 51 = (7 * 103) * ((2143 * 11119) * mersenne 17) by decide +kernel,
      dedekindHeight_mul (by decide : 7 * 103 ≠ 0) (by decide : (2143 * 11119) * mersenne 17 ≠ 0),
      dedekindHeight_mul (by decide : 2143 * 11119 ≠ 0) (by decide : mersenne 17 ≠ 0),
      dedekindHeight_mul (by decide : 2143 ≠ 0) (by decide : 11119 ≠ 0),
      (height_tree_mersenne_prime (lucas_lehmer_sufficiency 17 (by decide) (by norm_num))).1]
    decide +kernel
  · exact collision_excludes_multiples (by decide : Nat.Prime 7) (by decide)
      (by decide : 7 ∣ mersenne 51) hrM hchain (by decide) ho hs hn

/-- At `3 * 607` the primitive root 375127 and the root 7 share a copy of
seven through 13. Its height 20 also gives a root ratio exceeding two. -/
theorem semiprime_collision_1821 :
    (mersenne 3).Prime ∧ (mersenne 607).Prime ∧ (3 * 607).Coprime (mersenne (3 * 607)) ∧
      Nat.Prime 375127 ∧ 375127 ∣ semiprimeMersenneResidual 3 607 ∧
      orderOf (2 : ZMod 375127) = 1821 ∧ dedekindHeight 375127 = 20 ∧ PrimeSuccChain 7 375127 ∧
      ∀ a m, Odd m → Squarefree m → Nat.IsPerfectFor (2 ^ a * m) 1 3 → ¬ 1821 ∣ a + 1 := by
  have hp : (mersenne 3).Prime := by decide
  have hq : (mersenne 607).Prime := lucas_lehmer_sufficiency _ (by decide) (by norm_num)
  have hcop := (coprime_semiprime_index_iff hp hq).mpr ⟨by decide +kernel, by decide⟩
  have hr : Nat.Prime 375127 := by norm_num1
  have hd : 375127 ∣ semiprimeMersenneResidual 3 607 := by decide +kernel
  have hord := (prime_dvd_semiprime_residual_iff_order hp hq hcop hr).mp hd
  have hc : PrimeSuccChain 7 13 := Relation.ReflTransGen.single ⟨by decide, by decide, by decide⟩
  have hchain : PrimeSuccChain 7 375127 := hc.tail ⟨hr, by decide, by decide⟩
  refine ⟨hp, hq, hcop, hr, hd, hord, ?_, hchain, fun _ _ ho hs hn => ?_⟩
  · rw [dedekindHeight_odd_prime hr (by decide), show 375127 + 1 = 8 * (13 * 3607) by decide,
      dedekindHeight_mul (by decide : 8 ≠ 0) (by decide : 13 * 3607 ≠ 0),
      dedekindHeight_mul (by decide : 13 ≠ 0) (by decide : 3607 ≠ 0)]
    decide +kernel
  · exact collision_excludes_multiples (by decide : Nat.Prime 7) (by decide) (by decide +kernel : 7 ∣ mersenne 1821)
      ((order_dvd_mersenne _ _).mp (dvd_of_eq hord)) hchain (by decide) ho hs hn

end OMA.GuyH2
