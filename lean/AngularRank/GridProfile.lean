import AngularRank.GridShift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The angular average in Section 6.1 -/

namespace AngularRank.Grid

open Real MeasureTheory Set
noncomputable section

/-- One coordinate factor of the angular integrand in Section 6.1. -/
def tent (t : ℝ) : ℝ := max (1 - |t|) 0

/-- Section 6.1, the product of the two conditional coincidence probabilities. -/
def directionHit (v θ : ℝ) : ℝ := tent (v * cos θ) * tent (v * sin θ)

/-- The rotation average `F` of Section 6.1. -/
def F (v : ℝ) : ℝ := (∫ θ in (0 : ℝ)..2 * π, directionHit v θ) / (2 * π)

/-- Section 6.1, common membership in a square before averaging over the rotation. -/
theorem uniform_sameSquare {s : ℝ} (hs : 0 < s) (x y : ℝ × ℝ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      if (cell s u x.1, cell s v x.2) = (cell s u y.1, cell s v y.2)
      then (1 : ℝ) else 0) = tent ((x.1 - y.1) / s) * tent ((x.2 - y.2) / s) := by
  have aux (u v : ℝ) :
      (if (cell s u x.1, cell s v x.2) = (cell s u y.1, cell s v y.2) then (1 : ℝ) else 0) =
        (if cell s u x.1 = cell s u y.1 then 1 else 0) *
        (if cell s v x.2 = cell s v y.2 then 1 else 0) := by
    by_cases h : cell s u x.1 = cell s u y.1 <;> simp [Prod.ext_iff, h]
  simp_rw [aux, intervalIntegral.integral_const_mul, uniform_sameCell hs,
    intervalIntegral.integral_mul_const, uniform_sameCell hs]
  simp [tent, abs_div, abs_of_pos hs]

/-- Section 6.1, joint continuity of the angular integrand defining `F`. -/
private theorem continuous_directionHit : Continuous (Function.uncurry directionHit) := by
  unfold directionHit tent Function.uncurry
  fun_prop

/-- Continuity of the angular average in the grid representation of Lemma 6.1. -/
theorem continuous_F : Continuous F := by
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    continuous_directionHit continuous_const).div_const _

/-- Section 6.1, bounds for each one-coordinate coincidence probability. -/
private theorem tent_mem (t : ℝ) : 0 ≤ tent t ∧ tent t ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [abs_nonneg t]) zero_le_one⟩

/-- Section 6.1, bounds for the square coincidence probability at fixed orientation. -/
private theorem directionHit_mem (v θ : ℝ) : 0 ≤ directionHit v θ ∧ directionHit v θ ≤ 1 :=
  ⟨mul_nonneg (tent_mem _).1 (tent_mem _).1,
    mul_le_one₀ (tent_mem _).2 (tent_mem _).1 (tent_mem _).2⟩

/-- Section 6.1, continuity in the angle of the integrand defining `F`. -/
private theorem directionHit_cont (v : ℝ) : Continuous (directionHit v) :=
  continuous_directionHit.comp (continuous_const.prodMk continuous_id)

/-- Section 6.1, the angular average is a probability. -/
theorem F_mem (v : ℝ) : 0 ≤ F v ∧ F v ≤ 1 := by
  have hp : 0 < 2 * π := by positivity
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg hp.le fun θ _ => (directionHit_mem v θ).1) hp.le
  · apply (div_le_iff₀ hp).mpr
    have h := intervalIntegral.integral_mono_on (μ := volume) hp.le ((directionHit_cont v).intervalIntegrable ..)
      (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun θ _ => (directionHit_mem v θ).2)
    simpa using h

/-- Section 6.1, squares of unit side cannot contain points at distance at least `√2`. -/
theorem F_eq_zero {v : ℝ} (hv : √2 ≤ v) : F v = 0 := by
  have h (θ : ℝ) : directionHit v θ = 0 := by
    have ht (x : ℝ) (hx : 1 ≤ |x|) : tent x = 0 := max_eq_right (by linarith)
    by_cases hc : 1 ≤ |v * cos θ|
    · simp [directionHit, ht _ hc]
    · have hs : 1 ≤ |v * sin θ| := by
        by_contra! hh
        have h1 := sq_lt_sq' (by linarith [abs_lt.mp (lt_of_not_ge hc)] : -1 < v * cos θ)
          (abs_lt.mp (lt_of_not_ge hc)).2
        have h2 := sq_lt_sq' (abs_lt.mp hh).1 (abs_lt.mp hh).2
        have hv2 : 2 ≤ v ^ 2 :=
          calc
            2 = (√2 : ℝ) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
            _ ≤ v ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv _
        nlinarith [congrArg (fun t : ℝ => v ^ 2 * t) (Real.sin_sq_add_cos_sq θ)]
      simp [directionHit, ht _ hs]
  simp [F, h]

/-- Display `F-lower` of Section 6.1, controlling the tail of the scale integral. -/
theorem F_lower {v : ℝ} (hv : 0 ≤ v) : 1 - 2 * v ≤ F v := by
  have hp : 0 < 2 * π := by positivity
  have h (θ : ℝ) : 1 - 2 * v ≤ directionHit v θ := by
    have ht (x : ℝ) (hx : |x| ≤ 1) : 1 - v ≤ tent (v * x) := by
      refine le_trans ?_ (le_max_left _ _)
      rw [abs_mul, abs_of_nonneg hv]
      linarith [mul_le_mul_of_nonneg_left hx hv]
    have hc := ht _ (abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
    have hs := ht _ (abs_le.mpr ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩)
    unfold directionHit
    nlinarith [mul_nonneg (sub_nonneg.mpr (tent_mem (v * cos θ)).2)
      (sub_nonneg.mpr (tent_mem (v * sin θ)).2)]
  apply (le_div_iff₀ hp).mpr
  have H := intervalIntegral.integral_mono_on (μ := volume) hp.le (f := fun _ => 1 - 2 * v)
    intervalIntegrable_const ((directionHit_cont v).intervalIntegrable ..) (fun θ _ => h θ)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
  rwa [mul_comm]

end
end AngularRank.Grid
