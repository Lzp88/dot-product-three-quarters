import AngularRank.WhitneyForest

/-! # The depth formula for two points in a common Whitney cell -/

namespace AngularRank.Whitney
open Grid Real
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] {X : α → ℂ} {g : Sample} {p q : α}

/-- Display `depth` in Section 6.3. The first shared level is the least level at which
the pair has equal labels, and every level from there to the Whitney root is a node. -/
theorem depth_formula (hX : Function.Injective X) (hg : Valid g) (hpq : p ≠ q)
    (hp : X p ≠ 0) (hq : X q ≠ 0) (hr : root g (X p) = root g (X q)) :
    ∃ l : ℤ, IsLeast {k | lab g k (X p) = lab g k (X q)} l ∧
      depth X g p q = log (2 * s g (rootLevel g (X p)) / s g l) := by
  let T := (window X).filter fun k => Admissible g k (X p) ∧ lab g k (X p) = lab g k (X q)
  obtain ⟨k,ha,he⟩ := (root_eq_iff hp hq).mp hr
  have ht : T.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨in_window hX hg hpq ha he,ha,he⟩⟩
  let l := T.min' ht
  let r := rootLevel g (X p)
  have hl := (Finset.mem_filter.mp (T.min'_mem ht)).2
  have hlr : l ≤ r := (adm_iff hp).mp hl.1
  have hleast : IsLeast {k | lab g k (X p) = lab g k (X q)} l := by
    refine ⟨hl.2,?_⟩
    intro t ht'
    rcases le_total l t with h | h
    · exact h
    have ha' := (adm_iff hp).mpr (h.trans hlr)
    exact T.min'_le _ (Finset.mem_filter.mpr ⟨in_window hX hg hpq ha' ht',ha',ht'⟩)
  refine ⟨l,hleast,?_⟩
  have hT : T = Finset.Icc l r := by
    ext t
    constructor
    · intro ht'
      have hx := (Finset.mem_filter.mp ht').2
      exact Finset.mem_Icc.mpr ⟨hleast.2 hx.2,(adm_iff hp).mp hx.1⟩
    · intro ht'
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp ht'
      have ha' := (adm_iff hp).mpr h₂
      have he' := nested_cells _ _ h₁ hleast.1
      exact Finset.mem_filter.mpr ⟨in_window hX hg hpq ha' he',ha',he'⟩
  rw [depth_levels _ _ hpq, ← Finset.sum_filter]
  change w * (∑ _t ∈ T, (1:ℝ)) = _
  rw [hT,Finset.sum_const,Int.card_Icc,nsmul_eq_mul,mul_one]
  have hnat : (((r+1-l).toNat : ℕ):ℝ) = (r:ℝ)+1-l := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ r+1-l)
  rw [hnat,log_div (mul_pos (by norm_num) (side_pos _ _)).ne' (side_pos _ _).ne',
    log_mul (by norm_num) (side_pos _ _).ne', log_side,log_side]
  change w*((r:ℝ)+1-l) = w+(g.1+r*w)-(g.1+l*w)
  ring

/-- Section 6.3, the depth is zero when the two signed points have different Whitney roots. -/
theorem depth_of_separate_roots (hp : X p ≠ 0) (hq : X q ≠ 0)
    (hr : root g (X p) ≠ root g (X q)) : depth X g p q = 0 := by
  have hpq : p ≠ q := by rintro rfl; exact hr rfl
  rw [depth_levels X g hpq]
  have he (k : ℤ) : ¬(Admissible g k (X p) ∧ lab g k (X p) = lab g k (X q)) :=
    fun h => hr ((root_eq_iff hp hq).mpr ⟨k,h⟩)
  simp [he]

end
end AngularRank.Whitney
