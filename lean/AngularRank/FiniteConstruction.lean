import AngularRank.LocalCertificate
import AngularRank.LocalHistory

/-! # Normalized finite-place certificates and their finite support, Theorem 4.1 -/

namespace AngularRank.FiniteLocal
open NumberField
open scoped Classical
noncomputable section
variable {L : Type*} [Field L] [NumberField L] {n : ℕ} {σ : L →+* ℝ} {x y : Fin n → L}

/-- The end of Section 5, with the positive prime norm absorbed into the matrices. -/
theorem at_place (hn : 2 ≤ n) (h : BandConfiguration σ x y) (v : FinitePlace L) :
    ∃ Q : Mat n, Certificate (finiteW x y v) Q 0 (1/2) (5/2) 6 ∧
      (∀ i j, i ≠ j → Q i j ≤ Real.log (v (cosL x y i j)) - Real.log (v (detL x y i j))) ∧
      (finiteW x y v = 0 → Q = 0) := by
  let ν := v.maximalIdeal.valuation L
  obtain ⟨π,hπ⟩ := v.maximalIdeal.valuation_exists_uniformizer L
  obtain ⟨A⟩ := exists_family ν π hπ h
  let T := A.tower h
  let r : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hr : 0 < r := Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have wij {i j} (hij : i ≠ j) : T.W i j = ord ν (cosL x y i j) := by
    rw [T.W_eq]
    linarith only [(A.arithmetic_counts h hij).1,A.depth_eq h i,A.depth_eq h j]
  have symm i j : T.W i j = T.W j i := by
    by_cases e : i = j
    · rw [e]
    rw [wij e,wij (Ne.symm e)]
    simp [cosL,mul_comm]
  have eq : finiteW x y v = r • T.W := by
    ext i j
    by_cases e : i = j
    · simp [e,finiteW,T.W_diag]
    · simp only [finiteW,if_neg e,Matrix.smul_apply,smul_eq_mul,wij e]
      exact finite_log_eq v (h.cos_ne_zero e)
  refine ⟨r • T.forest.Q, eq ▸ (T.certificate hn symm).scale_zero hr, ?_, ?_⟩
  · intro i j hij
    have hh := T.gap i j
    obtain ⟨hc,hd⟩ := A.arithmetic_counts h hij
    have bd : T.forest.Q i j ≤ (ord ν (detL x y i j) : ℝ) - ord ν (cosL x y i j) := by
      linarith only [hc,hd,hh]
    have hc' := finite_log_eq v (h.cos_ne_zero hij)
    have hd' := finite_log_eq v (h.det_ne_zero hij)
    change r * T.forest.Q i j ≤ _
    linarith only [mul_le_mul_of_nonneg_left bd hr.le,hc',hd']
  · intro hzero
    have hz : T.W = 0 := by
      ext i j
      have h' := congrFun (congrFun (eq.symm.trans hzero) i) j
      exact (mul_eq_zero.mp (show r * T.W i j = 0 from h')).resolve_left hr.ne'
    rw [T.Q_zero_of_W_zero hz,smul_zero]

/-- Outside one finite set all coordinates are integral and every off-diagonal
cosine is a unit. A zero coordinate is integral at every place. -/
theorem good_places (h : BandConfiguration σ x y) :
    ∃ S : Set (FinitePlace L), S.Finite ∧ ∀ v ∉ S,
      (∀ i, v (x i) ≤ 1 ∧ v (y i) ≤ 1) ∧ ∀ i j, i ≠ j → v (cosL x y i j) = 1 := by
  let bad (a : L) := {v : FinitePlace L | 1 < v a}
  have hb (a : L) : (bad a).Finite := by
    by_cases ha : a = 0
    · simp [ha,bad,show ¬ (1 : ℝ) < 0 by norm_num]
    · exact (FinitePlace.hasFiniteMulSupport ha).subset fun v hv => (ne_of_gt hv)
  let P := {p : Fin n × Fin n // p.1 ≠ p.2}
  let S₁ := ⋃ i, bad (x i) ∪ bad (y i)
  let S₂ := ⋃ p : P, Function.mulSupport (fun v : FinitePlace L => v (cosL x y p.1.1 p.1.2))
  refine ⟨S₁ ∪ S₂,(Set.finite_iUnion fun i => (hb (x i)).union (hb (y i))).union
    (Set.finite_iUnion fun p : P => FinitePlace.hasFiniteMulSupport (h.cos_ne_zero p.2)),?_⟩
  intro v hv
  constructor
  · intro i
    exact ⟨le_of_not_gt fun h => hv (Or.inl (Set.mem_iUnion_of_mem i (Or.inl h))),
      le_of_not_gt fun h => hv (Or.inl (Set.mem_iUnion_of_mem i (Or.inr h)))⟩
  · intro i j hij
    by_contra hh
    exact hv (Or.inr (Set.mem_iUnion_of_mem (⟨(i,j),hij⟩ : P) hh))

end
end AngularRank.FiniteLocal
