import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith

/-! # Half-open cells and uniform shifts in Section 6.1 -/

namespace AngularRank.Grid

open MeasureTheory Set
noncomputable section

/-- Section 6.1, one coordinate of the cell label for a normalized offset `u = o/s`. -/
def cell (s u x : ℝ) : ℤ := ⌊x / s - u⌋

private def hit (d t : ℝ) : ℝ := if ⌊-t⌋ = ⌊d - t⌋ then 1 else 0

/-- Section 6.1, translating a normalized offset by one preserves cell coincidence. -/
private theorem hit_periodic (d : ℝ) : Function.Periodic (hit d) 1 := by
  intro t
  simp only [hit, show -(t + 1) = -t - 1 by ring,
    show d - (t + 1) = d - t - 1 by ring, Int.floor_sub_one, sub_left_inj]

/-- Section 6.1, the favorable offsets for an ordered pair fill an interval of length `(1-d)₊`. -/
private theorem hit_integral {d : ℝ} (hd : 0 ≤ d) :
    (∫ t in (0 : ℝ)..1, hit d t) = max (1 - d) 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hEq : EqOn (hit d) ((Ioc d 1).indicator (fun _ => (1 : ℝ))) (Ioc 0 1) := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hf : ⌊-t⌋ = -1 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
    have hiff : (-1 : ℤ) = ⌊d - t⌋ ↔ d < t := by
      rw [eq_comm, Int.floor_eq_iff]
      push_cast
      constructor
      · intro h
        linarith [h.2]
      · intro h
        constructor <;> linarith
    simp [hit, hf, hiff, indicator, ht1]
  rw [setIntegral_congr_fun measurableSet_Ioc hEq, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, max_eq_left hd, min_self,
    setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_one]

/-- Section 6.1, the one-coordinate offset average for points ordered from left to right. -/
private theorem uniform_sameCell_of_le {s x y : ℝ} (hs : 0 < s) (hxy : x ≤ y) :
    (∫ u in (0 : ℝ)..1, if cell s u x = cell s u y then (1 : ℝ) else 0) =
      max (1 - |x - y| / s) 0 := by
  let d := (y - x) / s
  have h : (fun u => if cell s u x = cell s u y then (1 : ℝ) else 0) =
      fun u => hit d (u - x / s) := by
    funext u
    simp only [cell, hit, neg_sub, d, sub_div]
    ring_nf
  rw [h, intervalIntegral.integral_comp_sub_right]
  have hp := (hit_periodic d).intervalIntegral_add_eq (0 - x / s) 0
  rw [show 1 - x / s = (0 - x / s) + 1 by ring, hp, zero_add,
    hit_integral (div_nonneg (sub_nonneg.mpr hxy) hs.le), abs_of_nonpos (sub_nonpos.mpr hxy)]
  simp

/-- Section 6.1, the one-dimensional common-cell probability for uniform offset modulo `s`. -/
theorem uniform_sameCell {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    (∫ u in (0 : ℝ)..1, if cell s u x = cell s u y then (1 : ℝ) else 0) =
      max (1 - |x - y| / s) 0 := by
  rcases le_total x y with h | h
  · exact uniform_sameCell_of_le hs h
  · rw [abs_sub_comm x y]
    rw [← uniform_sameCell_of_le hs h]
    apply intervalIntegral.integral_congr
    intro u _
    exact if_congr eq_comm rfl rfl

end
end AngularRank.Grid
