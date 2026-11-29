import AngularRank.MainDefs
import AngularRank.RationalSlopes
import AngularRank.Reduction

/-!
# Theorem 1.1 for point sets with rational coordinates

Remark 4.4 of the paper: for point sets in `ℚ²` the proof of Theorem 1.1 uses
only the finite places. The statement below depends on the Szemerédi–Trotter
theorem and on Freiman's lemma, and on nothing else.
-/

namespace AngularRank

noncomputable section

/-- **Theorem 1.1 for rational points.** Assume the Szemerédi–Trotter theorem
and Freiman's lemma. There is `c > 0` such that every finite set `P` of at
least two points of the plane with rational coordinates has at least
`c |P|^{3/4}` dot products. -/
theorem distinct_dot_products_rational {C : ℝ}
    (hST : SzemerediTrotter C) (hFreiman : FreimanLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
      (∀ p ∈ P, ∃ a b : ℚ, p = ((a : ℝ), (b : ℝ))) →
      c * (P.card : ℝ) ^ (3 / 4 : ℝ) ≤ ((dotSet P).card : ℝ) := by
  let S (p : ℝ × ℝ) := ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (b : ℝ) * p.1 = (a : ℝ) * p.2
  have scale (p : ℝ × ℝ) (t : ℝ) (_ : 0 < t) : S p → S (t • p) := by
    rintro ⟨a, b, hn, he⟩
    refine ⟨a, b, hn, ?_⟩
    change (b : ℝ) * (t * p.1) = (a : ℝ) * (t * p.2)
    linear_combination t * he
  obtain ⟨c, hc, bound⟩ := distinct_dot_products_of_rank_bound (K := 420) hST hFreiman S scale
    (fun _ x y hn hband hs => angular_rank_rational_slope hn x y hband hs)
  refine ⟨c, hc, fun P hP hrat => bound P hP ?_⟩
  intro p hp hn
  obtain ⟨x, y, rfl⟩ := hrat p hp
  refine ⟨x.num * (y.den : ℤ), y.num * (x.den : ℤ), ?_, ?_⟩
  · have den (q : ℚ) : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    by_contra! hz
    have hx := (mul_eq_zero.mp hz.1).resolve_right (den y)
    have hy := (mul_eq_zero.mp hz.2).resolve_right (den x)
    apply hn
    exact Prod.ext (by simp [Rat.cast_def, hx]) (by simp [Rat.cast_def, hy])
  · have num (q : ℚ) : (q.num : ℝ) = (q : ℝ) * q.den := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
    change ((y.num * (x.den : ℤ) : ℤ) : ℝ) * x = ((x.num * (y.den : ℤ) : ℤ) : ℝ) * y
    push_cast
    rw [num x, num y]
    ring

end

end AngularRank
