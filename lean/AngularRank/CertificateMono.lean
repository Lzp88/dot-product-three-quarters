import AngularRank.Basic

/-! # Enlarging the two constants of a local certificate in Section 4.3 -/

namespace AngularRank

/-- Enlarge the local constants to the common maxima in the first paragraph of Section 4.3. -/
theorem Certificate.mono {n : ℕ} {W Q : Mat n} {δ θ C₁ C₂ C₁' C₂' : ℝ}
    (h : Certificate W Q δ θ C₁ C₂) (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') :
    Certificate W Q δ θ C₁' C₂' where
  psd := h.psd
  defect_nonneg := h.defect_nonneg
  conditional_pos := h.conditional_pos
  trace_le := h.trace_le.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ (matchingMax_nonneg (fun i j => |W i j|))))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n))
      h.defect_nonneg))
  joint_le := h.joint_le.trans (mul_le_mul_of_nonneg_right h₂
    (add_nonneg (total_nonneg h.psd) (zValue_nonneg W)))

end AngularRank
