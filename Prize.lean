module

import all Solution
public import Solution

public section

open Filter Finset Support339
open scoped Classical
namespace Hong339

lemma finite_zero (A : Set ℕ) (h : A.Finite) (r : ℕ) :
    limsup (freq (ordinary A r)) atTop = 0 := by
  obtain ⟨m, hm⟩ := h.bddAbove
  have bound (N : ℕ) : #(ordinary A r N) ≤ r*m+1 := by
    calc
      _ ≤ #(range (r*m+1)) := by
        apply card_le_card
        intro n hn
        obtain ⟨s, hs, hc, he⟩ := (mem_filter.mp hn).2
        have e := Multiset.sum_le_card_nsmul s m (fun x hx => hm (hs x hx))
        rw [smul_eq_mul, hc, he] at e
        exact mem_range.mpr (by omega)
      _ = _ := card_range _
  have t : Tendsto (freq (ordinary A r)) atTop (nhds 0) := by
    refine squeeze_zero (fun N => by unfold freq; positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat ((r*m+1 : ℕ) : ℝ))
    intro N
    exact div_le_div_of_nonneg_right (by exact_mod_cast bound N) (by positivity)
  exact t.limsup_eq

/-- Both Erdős–Graham questions, with exactly r summands in each sumset. -/
theorem erdos_339 (A : Set ℕ) (r : ℕ) :
    (basis A r → 0 < density A r) ∧
    (0 < limsup (freq (ordinary A r)) atTop →
     0 < limsup (freq (distinct A r)) atTop) := by
  constructor
  · intro h
    exact lt_of_lt_of_le (by positivity) (factorial_basis h)
  · intro hp
    have hi : A.Infinite := by
      intro hf
      rw [finite_zero A hf r] at hp
      exact (lt_irrefl _) hp
    exact pos_of_mul_pos_right (hp.trans_le (theorem_one A hi r).2.2) (by positivity)

end Hong339

#check Hong339.erdos_339
#print axioms Hong339.erdos_339
