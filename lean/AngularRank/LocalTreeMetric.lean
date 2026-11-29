import AngularRank.LocalLevels
import AngularRank.Spreading

/-! # Half the fixed-tree distance in Section 5 is a pseudometric of negative type -/

namespace AngularRank.FiniteLocal.Tower
open scoped Classical
noncomputable section
variable {n : ℕ} (T : Tower n)

private theorem fixedPart_sym (k) (i j : Fin n) :
    T.fixedPart k i j = bit (k ≤ T.d i ∧ k ≤ T.d j ∧ T.c k i = T.c k j) := by
  unfold fixedPart
  congr 1
  apply propext
  exact ⟨fun ⟨h,e⟩ => ⟨h,(T.fixed_agree (T.mem_orbit.mpr (Or.inl e))).mp h,e⟩,
    fun h => ⟨h.1,h.2.2⟩⟩

private theorem step_metric (k : ℕ) : IsPseudometricMatrix (T.step k) := by
  constructor
  · intro i j
    simp only [step,T.fixedPart_sym,bit]
    split_ifs <;> norm_num <;> grind
  · intro i j
    simp only [step,T.fixedPart_sym,bit]
    split_ifs <;> norm_num <;> grind
  · intro i
    simp only [step,fixedPart,bit]
    split_ifs <;> norm_num <;> grind
  · intro i j l
    simp only [step,T.fixedPart_sym,bit]
    by_cases hi : k ≤ T.d i <;> by_cases hj : k ≤ T.d j <;> by_cases hl : k ≤ T.d l
    all_goals
      simp [hi,hj,hl] <;> split_ifs <;> norm_num <;> grind

/-- Half the fixed-tree distance of Section 5 is a pseudometric on the indices. -/
theorem K_metric : IsPseudometricMatrix T.K where
  nonneg i j := Finset.sum_nonneg fun k _ => (T.step_metric k).nonneg i j
  symm i j := Finset.sum_congr rfl fun k _ => (T.step_metric k).symm i j
  diag i := Finset.sum_eq_zero fun k _ => (T.step_metric k).diag i
  triangle i j l := by
    unfold K
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (T.step_metric k).triangle i j l

/-- Each fixed class contributes its indicator outer product to the matrix of
common depths. Summing these Gram matrices is the edge-cut proof of Section 5. -/
private theorem fixedPart_psd (k : ℕ) : (T.fixedPart k : Mat n).PosSemidef := by
  let s := Finset.univ.image (T.c k)
  let u (a : T.P k) (i : Fin n) := bit (k ≤ T.d i ∧ T.c k i = a)
  have eq : (T.fixedPart k : Mat n) = ∑ a ∈ s, Matrix.vecMulVec (u a) (u a) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.vecMulVec_apply]
    rw [Finset.sum_eq_single_of_mem (T.c k i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    · rw [T.fixedPart_sym]
      by_cases hi : k ≤ T.d i <;> by_cases hj : k ≤ T.d j <;> by_cases e : T.c k i = T.c k j <;>
        simp [bit,u,hi,hj,e,eq_comm]
    · intro b hb h
      simp [u,bit,Ne.symm h]
  rw [eq]
  apply Matrix.posSemidef_sum
  intro a _
  simpa using Matrix.posSemidef_vecMulVec_star_self (u a)

private theorem rowcol (a : Fin n → ℝ) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j, (v i * v j) * ((a i + a j)/2)) = 0 := by
  have eq i j : (v i*v j)*((a i+a j)/2) =
      (v i*a i/2)*v j + v i*(v j*a j/2) := by ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_zero, zero_add,
    ← Finset.sum_mul, zero_mul]

/-- The fixed-tree cut computation gives a nonpositive quadratic form on zero-sum vectors. -/
theorem K_conditional {v : Fin n → ℝ} (hv : ∑ i, v i = 0) : quad T.K v ≤ 0 := by
  have h k : quad (T.step k) v ≤ 0 := by
    rw [quad_eq_sum]
    simp only [step,mul_sub,Finset.sum_sub_distrib,rowcol _ _ hv,zero_sub,neg_nonpos]
    exact quad_nonneg (T.fixedPart_psd k) v |>.trans_eq (quad_eq_sum _ _)
  have eq : quad T.K v = ∑ k ∈ T.levels, quad (T.step k) v := by
    simp only [quad_eq_sum,K,Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [eq]
  exact Finset.sum_nonpos fun k _ => h k

end
end AngularRank.FiniteLocal.Tower
