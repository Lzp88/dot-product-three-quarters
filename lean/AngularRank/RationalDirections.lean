import AngularRank.IntegerDefs
import AngularRank.RationalRayHeights

/-!
# Point sets on rays of rational slope

Theorem 1.3 of the paper (Section 8): the radii on the rays may be arbitrary,
only the directions have to be directions of integer vectors of bounded size.
The proof counts the cosets of Lemma 2.3 once for all prefixes of the rays,
ordered by occupancy (Lemma 8.2).
-/

namespace AngularRank

noncomputable section

/-- **Theorem 1.3 (rational directions).** Assume Freiman's lemma. There is
`c > 0` such that every finite set `P` of at least two points of the plane,
each of which is a nonnegative real multiple of an integer vector whose
coordinates are at most `B` in absolute value, has at least
`c |P| / log (2B)` dot products. -/
theorem distinct_dot_products_rational_directions (hFreiman : FreimanLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℝ × ℝ)) (B : ℝ), 2 ≤ P.card → 1 ≤ B →
      (∀ p ∈ P, ∃ (a b : ℤ) (s : ℝ), 0 ≤ s ∧ p = (s * (a : ℝ), s * (b : ℝ)) ∧
        |(a : ℝ)| ≤ B ∧ |(b : ℝ)| ≤ B) →
      c * (P.card : ℝ) ≤ ((dotSet P).card : ℝ) * Real.log (2 * B) := by
  let g := Real.log 3 / 2
  have hg : 0 < g := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨g / 480, by positivity, ?_⟩
  intro P B hP hB hint
  obtain ⟨Q, _, hQP, hz, hne, hsize, harc⟩ := Reduction.exists_sector P hP
  obtain ⟨d, hd, ⟨R⟩⟩ := Reduction.exists_rays hne hz harc
  have sec := Reduction.rational_direction_sector hFreiman hd R hB (fun p hp => hint p (hQP hp))
  change g * Q.card ≤ _ at sec
  have hcard : (P.card : ℝ) ≤ 24 * Q.card := by exact_mod_cast hsize
  have ht : ((dotSet Q).card : ℝ) ≤ (dotSet P).card := by
    exact_mod_cast Finset.card_le_card (Reduction.dotSet_mono hQP)
  have hlog : 0 ≤ Real.log (2*B) := Real.log_nonneg (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hcard hg.le, sec, mul_le_mul_of_nonneg_right ht hlog]

/-- **Theorem 1.3 for integer points.** Assume Freiman's lemma. There is
`c > 0` such that every finite set `P` of at least two points of `ℤ²` whose
coordinates are at most `X` in absolute value has at least
`c |P| / log (2X)` dot products. -/
theorem distinct_dot_products_integer_log (hFreiman : FreimanLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℝ × ℝ)) (X : ℝ), 2 ≤ P.card → 1 ≤ X →
      (∀ p ∈ P, ∃ a b : ℤ, p = ((a : ℝ), (b : ℝ)) ∧ |(a : ℝ)| ≤ X ∧ |(b : ℝ)| ≤ X) →
      c * (P.card : ℝ) ≤ ((dotSet P).card : ℝ) * Real.log (2 * X) := by
  obtain ⟨c, hc, bound⟩ := distinct_dot_products_rational_directions hFreiman
  refine ⟨c, hc, fun P X hP hX hint => bound P X hP hX ?_⟩
  intro p hp
  obtain ⟨a,b,he,ha,hb⟩ := hint p hp
  exact ⟨a,b,1,zero_le_one,by simpa using he,ha,hb⟩

end

end AngularRank
