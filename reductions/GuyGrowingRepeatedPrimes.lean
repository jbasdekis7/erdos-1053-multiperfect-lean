import GuyRepeatedPrimeMultiplier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdős 1053 with a growing product over repeated odd primes

Write `L = log (log n)` and let `W` be the product of `p / (p - 1)` over the
distinct odd primes whose squares divide `n`. The bound on the multiplier from
`GuyRepeatedPrimeMultiplier` gives `k / L ≤ 4 c² (log L)² L^(8c - 1)` whenever
`L > 0` and `W ≤ c log L`. For fixed `0 < c < 1/8` the right side tends to zero.

If there are `r` such primes, then `W² ≤ 2r + 1`. This also gives the little-o
relation on the family with `r ≤ (log L)² / 1024`.
-/

open ArithmeticFunction Filter Finset
open Real (log)
open scoped ArithmeticFunction.sigma Topology

namespace OMA.GuyH2

local notation "loglog" => (fun n : ℕ => log (log (n : ℝ)))

/-- The multiplier estimate for any positive scale `L`, in particular `L = log (log n)`. -/
theorem multiplier_ratio_le_of_repeated_odd_prime_product_le_log {n k : ℕ} {c L : ℝ}
    (hn : Nat.IsPerfectFor n 1 k) (hL : 0 < L) (hW : repeatedOddPrimeProduct n ≤ c * log L) :
    (k : ℝ) / L ≤ 4 * c ^ 2 * (log L) ^ 2 * L ^ (8 * c - 1) := by
  calc
    (k : ℝ) / L ≤ (2 * (c * log L) * Real.exp (4 * (c * log L))) ^ 2 / L :=
      div_le_div_of_nonneg_right (multiplier_le_of_repeated_odd_prime_product_le hn hW) hL.le
    _ = _ := by
      rw [Real.rpow_sub hL, Real.rpow_one, Real.rpow_def_of_pos hL,
        show log L * (8 * c) = 4 * (c * log L) + 4 * (c * log L) by ring, Real.exp_add]
      ring

private lemma tendsto_multiplier_majorant {c : ℝ} (hc : c < 1 / 8) :
    Tendsto (fun L : ℝ => 4 * c ^ 2 * (log L) ^ 2 * L ^ (8 * c - 1)) atTop (𝓝 0) := by
  have hquot : Tendsto (fun L : ℝ => (log L) ^ 2 / L ^ (1 - 8 * c)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1 - 8 * c by linarith)).tendsto_div_nhds_zero
  have h := hquot.const_mul (4 * c ^ 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [show 8 * c - 1 = -(1 - 8 * c) by ring, Real.rpow_neg hL]
  ring

private lemma tendsto_loglog_nat : Tendsto loglog atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- A multiplier at least `ε log log n` eventually forces `W > c log log log n`
for every fixed `ε > 0` and `0 < c < 1/8`. The cutoff is uniform in `k`. -/
theorem eventually_repeated_odd_prime_product_gt_of_large_multiplier {ε c : ℝ}
    (hε : 0 < ε) (hc : c ∈ Set.Ioo 0 (1 / 8)) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Nat.IsPerfectFor n 1 k → ε * loglog n ≤ (k : ℝ) →
      c * log (loglog n) < repeatedOddPrimeProduct n := by
  have hsmall := ((tendsto_multiplier_majorant hc.2).comp tendsto_loglog_nat).eventually_lt_const hε
  filter_upwards [tendsto_loglog_nat.eventually_gt_atTop 0, hsmall] with n hL hbound k hn hk
  by_contra! hW
  exact (not_lt_of_ge hk) ((div_lt_iff₀ hL).mp
    ((multiplier_ratio_le_of_repeated_odd_prime_product_le_log hn hL hW).trans_lt hbound))

private lemma littleO_of_eventually_multiplier_lt {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Nat.IsPerfectFor n 1 k → P n →
      (k : ℝ) < ε * loglog n) :
    (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓
      𝓟 {n : ℕ | (∃ k, Nat.IsPerfectFor n 1 k) ∧ P n}] loglog := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  rw [eventually_inf_principal]
  filter_upwards [h ε hε] with n hlt hmem
  obtain ⟨⟨k, hk⟩, hP⟩ := hmem
  have he : σ 1 n = k * n := by simpa using hk.2
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hk.1.ne'
  rw [he, Nat.cast_mul, mul_div_cancel_right₀ _ hn, Real.norm_of_nonneg (Nat.cast_nonneg k),
    Real.norm_eq_abs]
  exact (hlt k hk hP).le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le)

/-- The Erdős 1053 little-o relation on multiperfect numbers with `W ≤ c log log log n`. -/
theorem erdos_1053_growing_repeated_odd_prime_product {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 8)) :
    (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓
      𝓟 {n : ℕ | (∃ k, Nat.IsPerfectFor n 1 k) ∧ repeatedOddPrimeProduct n ≤ c * log (loglog n)}]
      loglog := by
  apply littleO_of_eventually_multiplier_lt
  intro ε hε
  filter_upwards [eventually_repeated_odd_prime_product_gt_of_large_multiplier hε hc] with n h k hk hW
  exact lt_of_not_ge fun hlarge => (hW.not_gt (h k hk hlarge))

-- The smaller odd integers at least three inject into the slots 3, 5, ..., a - 2.
private lemma card_bound_below_odd {s : Finset ℕ} {a : ℕ} (ha₃ : 3 ≤ a) (ha : Odd a)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ Odd p ∧ p < a) : 2 * s.card + 3 ≤ a := by
  have hcard : s.card ≤ (range ((a - 3) / 2)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p - 3) / 2)
    · intro p hp
      obtain ⟨hp₃, ⟨j, hj⟩, hpa⟩ := hs p hp
      obtain ⟨i, hi⟩ := ha
      apply mem_range.mpr
      change (p - 3) / 2 < (a - 3) / 2
      omega
    · intro p hp q hq heq
      obtain ⟨hp₃, ⟨i, hi⟩, _⟩ := hs p hp
      obtain ⟨hq₃, ⟨j, hj⟩, _⟩ := hs q hq
      change (p - 3) / 2 = (q - 3) / 2 at heq
      omega
  rw [card_range] at hcard
  omega

private lemma odd_product_sq_le_card {s : Finset ℕ} (hs : ∀ p ∈ s, 3 ≤ p ∧ Odd p) :
    (∏ p ∈ s, (p : ℝ) / (p - 1)) ^ 2 ≤ 2 * (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hsub (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hp := hs p (mem_insert_self ..)
    have hbound : 2 * (s.card : ℝ) + 3 ≤ p := by
      exact_mod_cast card_bound_below_odd hp.1 hp.2 fun q hq =>
        ⟨(hsub q hq).1, (hsub q hq).2, hmax q hq⟩
    have hnot : p ∉ s := fun hp' => (hmax p hp').false
    rw [prod_insert hnot, mul_pow, card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((p : ℝ) / (p - 1)) ^ 2 * (2 * (s.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (ih hsub) (sq_nonneg _)
      _ ≤ _ := by
        have hp₃ : (3 : ℝ) ≤ p := by exact_mod_cast hp.1
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by linarith))]
        -- After clearing the denominator, the difference is 2p(p - 2r - 3) + 2r + 3.
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr hbound)]

/-- With `r` distinct repeated odd primes, their Euler product satisfies `W² ≤ 2r + 1`. -/
theorem repeatedOddPrimeProduct_sq_le_two_mul_card_add_one (n : ℕ) :
    repeatedOddPrimeProduct n ^ 2 ≤ 2 * ((repeatedOddPrimes n).card : ℝ) + 1 := by
  apply odd_product_sq_le_card
  intro p hp
  obtain ⟨hm, ho, _⟩ := mem_filter.mp hp
  have hp₂ := (Nat.prime_of_mem_primeFactors hm).two_le
  refine ⟨?_, ho⟩
  obtain ⟨j, hj⟩ := ho
  omega

/-- A multiplier at least `ε log log n` eventually requires more than
`((c log log log n)² - 1) / 2` distinct repeated odd primes. -/
theorem eventually_repeated_odd_prime_count_gt_of_large_multiplier {ε c : ℝ}
    (hε : 0 < ε) (hc : c ∈ Set.Ioo 0 (1 / 8)) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Nat.IsPerfectFor n 1 k → ε * loglog n ≤ (k : ℝ) →
      ((c * log (loglog n)) ^ 2 - 1) / 2 < ((repeatedOddPrimes n).card : ℝ) := by
  filter_upwards [eventually_repeated_odd_prime_product_gt_of_large_multiplier hε hc,
    (Real.tendsto_log_atTop.comp tendsto_loglog_nat).eventually_ge_atTop 0] with n hw hlog k hn hk
  have hpos : 0 ≤ c * log (loglog n) := mul_nonneg hc.1.le hlog
  have hlt := hw k hn hk
  have hs := (sq_lt_sq₀ hpos (hpos.trans hlt.le)).2 hlt
  linarith [repeatedOddPrimeProduct_sq_le_two_mul_card_add_one n]

/-- The Erdős 1053 little-o relation when the count of distinct repeated odd primes
is at most `(log log log n)² / 1024`. -/
theorem erdos_1053_growing_repeated_odd_prime_count :
    (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓
      𝓟 {n : ℕ | (∃ k, Nat.IsPerfectFor n 1 k) ∧
        ((repeatedOddPrimes n).card : ℝ) ≤ (log (loglog n)) ^ 2 / 1024}] loglog := by
  apply littleO_of_eventually_multiplier_lt
  intro ε hε
  have hc : (1 / 16 : ℝ) ∈ Set.Ioo 0 (1 / 8) := by constructor <;> norm_num
  -- For T = log log log n ≥ 32, the obstruction r > T²/512 - 1/2 excludes r ≤ T²/1024.
  filter_upwards [eventually_repeated_odd_prime_count_gt_of_large_multiplier hε hc,
    (Real.tendsto_log_atTop.comp tendsto_loglog_nat).eventually_ge_atTop 32] with n h hlog k hn hcount
  apply lt_of_not_ge
  intro hlarge
  have hlower := h k hn hlarge
  have ht : (32 : ℝ) ≤ log (loglog n) := hlog
  nlinarith [sq_nonneg (log (loglog n) - 32)]

end OMA.GuyH2
