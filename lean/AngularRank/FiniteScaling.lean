import AngularRank.Basic

/-! # Scaling the zero-defect certificate of Theorem 4.1 by the logarithmic prime norm -/

namespace AngularRank

noncomputable section
variable {n : ℕ}

/-- The conditional quadratic test scales linearly under the prime norm normalization. -/
theorem quad_scale (r : ℝ) (A : Mat n) (u : Fin n → ℝ) :
    quad (r • A) u = r * quad A u := by
  simp only [quad_eq_sum,Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Scaling by the prime weight scales each matching weight and its maximum. -/
theorem matchingMax_scale (r : ℝ) (hr : 0 ≤ r) (f : Fin n → Fin n → ℝ) :
    matchingMax (fun i j => r * f i j) = r * matchingMax f := by
  obtain ⟨A,ha,h⟩ := matchingMax_attained f
  obtain ⟨B,hb,h'⟩ := matchingMax_attained (fun i j => r * f i j)
  apply le_antisymm
  · rw [h', ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (matchingSum_le_matchingMax f hb) hr
  · rw [h, Finset.mul_sum]
    exact matchingSum_le_matchingMax (fun i j => r * f i j) ha

/-- Scaling by the positive prime weight scales the supremum of the quadratic tests. -/
theorem zValue_scale (r : ℝ) (hr : 0 < r) (A : Mat n) :
    zValue (r • A) = r * zValue A := by
  apply le_antisymm
  · apply zValue_le
    intro u hz hu
    rw [quad_scale, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_quad_le_zValue A hz hu) hr.le
  · rw [mul_comm r]
    apply (le_div_iff₀ hr).mp
    apply zValue_le
    intro u hz hu
    apply (le_div_iff₀ hr).mpr
    simpa [quad_scale,mul_comm] using neg_quad_le_zValue (r • A) hz hu

/-- Multiplying both matrices by the logarithmic prime norm preserves all
four clauses with zero defect and the same three constants. -/
theorem Certificate.scale_zero {W Q : Mat n} {θ a b r : ℝ} (h : Certificate W Q 0 θ a b)
    (hr : 0 < r) : Certificate (r • W) (r • Q) 0 θ a b := by
  have tot (A : Mat n) : total (r • A) = r*total A := by
    rw [total_eq_quad_one,quad_scale,total_eq_quad_one]
  have hab i j : |(r • W) i j| = r*|W i j| := by simp [abs_mul,abs_of_pos hr]
  have hneg i j : max (-((r • W) i j)) 0 = r * max (-(W i j)) 0 := by
    simp [mul_max_of_nonneg _ _ hr.le]
  refine ⟨h.psd.smul hr.le, le_rfl, ?_, ?_, ?_⟩
  · intro u hu
    rw [quad_scale,quad_scale]
    linarith only [mul_nonneg hr.le (h.conditional_pos u hu)]
  · simp only [Matrix.trace_smul,smul_eq_mul,hab,matchingMax_scale _ hr.le,tot,mul_zero,add_zero]
    have ht := h.trace_le
    simp only [mul_zero,add_zero] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hr.le]
  · simp only [hneg,matchingMax_scale _ hr.le,tot,zValue_scale r hr,mul_zero,add_zero]
    have ht := h.joint_le
    simp only [mul_zero,add_zero] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hr.le]

end
end AngularRank
