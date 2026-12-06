import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1
import GuyH2

/-! Compare the local odd-ratio theorem with the merged Guy reduction's third hypothesis. -/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The exact bounded-prime-count leaf from the published Guy R1 reduction. -/
theorem Archive.guy_r1_h1_r1_h3 : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1.H3 := by
  intro b d r hd
  have hd₀ : d ≠ 0 := by rintro rfl; simp at hd
  by_cases hb : b = 0
  · subst b
    refine (Set.finite_empty (α := ℕ)).subset ?_
    rintro m ⟨hm, he, _⟩
    have hm₀ : m ≠ 0 := by rintro rfl; simp at hm
    have hpos := Nat.mul_pos (Nat.pos_of_ne_zero hd₀) (sigma_pos 1 m hm₀)
    rw [Nat.zero_mul] at he
    exact (hpos.ne' he).elim
  · apply (OMA.GuyH2.finite_odd_of_bounded_prime_count b d r
        (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hd₀)).subset
    exact fun _ ⟨hm, he, hc⟩ => ⟨hm, hc, he⟩

#print axioms Archive.guy_r1_h1_r1_h3
