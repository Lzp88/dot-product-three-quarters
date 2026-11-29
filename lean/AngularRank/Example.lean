import AngularRank.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-!
# A two-vertex, one-place instance of Proposition 3.4

The single edge realizes both matching maxima. Its row in the place table
spans the one-place function space, whose standard basis is Auerbach.
-/

namespace AngularRank

open scoped BigOperators

noncomputable section

private def W₀ : Mat 2 := !![0, -1; -1, 0]
private def Q₀ : Mat 2 := !![1, -1; -1, 1]

/-- On two vertices a matching is empty or consists of the edge from zero to one. -/
private theorem matchingMax_two (w : Fin 2 → Fin 2 → ℝ) (hw : 0 ≤ w 0 1) :
    matchingMax w = w 0 1 := by
  have hedge : IsMatching ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by
    unfold IsMatching
    decide
  apply le_antisymm
  · obtain ⟨edges, he, hmax⟩ := matchingMax_attained w
    have hsub : edges ⊆ {(0, 1)} := by
      rintro ⟨i, j⟩ hij
      have hlt : i < j := he.1 _ hij
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 1 := Fin.ext (by omega)
      simp [hi, hj]
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · simpa [hmax] using hw
    · simp [hmax]
  · simpa using matchingSum_le_matchingMax w hedge

private theorem example_certificate : Certificate W₀ Q₀ (1 / 2) 0 1 1 := by
  have hQ (v : Fin 2 → ℝ) : quad Q₀ v = (v 0 - v 1) ^ 2 := by
    simp [quad_eq_sum, Q₀, Fin.sum_univ_two]
    ring
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Q₀, Matrix.conjTranspose_apply]
    · intro v
      rw [star_trivial]
      change 0 ≤ quad Q₀ v
      rw [hQ]
      exact sq_nonneg _
  · intro v hv
    rw [Fin.sum_univ_two] at hv
    have hv₁ : v 1 = -v 0 := by linarith
    rw [hQ, quad_eq_sum]
    simp [W₀, Fin.sum_univ_two, hv₁]
    nlinarith [sq_nonneg (v 0)]
  · rw [matchingMax_two _ (abs_nonneg _)]
    norm_num [Q₀, W₀, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · rw [matchingMax_two _ (le_max_right _ _)]
    have hz := zValue_nonneg W₀
    norm_num [W₀, Q₀, total, Fin.sum_univ_two] at *
    linarith

private theorem example_auerbach :
    HasAuerbachBasis (fun _ : Fin 1 => 1)
      (Submodule.span ℝ (Set.range (placeTable (fun _ : Fin 1 => W₀)).row)) := by
  let A := placeTable (fun _ : Fin 1 => W₀)
  have hspan : Submodule.span ℝ (Set.range A.row) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = (-x 0) • A.row (0, 1) := by
      funext l
      rw [Subsingleton.elim l 0]
      change x 0 = (-x 0) * (-1)
      ring
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 1), rfl⟩)
  change HasAuerbachBasis _ (Submodule.span ℝ (Set.range A.row))
  rw [hspan]
  unfold HasAuerbachBasis
  have hd : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 1 → ℝ)) = 1 := by simp
  rw [hd]
  refine ⟨(Pi.basisFun ℝ (Fin 1)).map Submodule.topEquiv.symm, ?_, ?_⟩
  · intro k
    rw [Subsingleton.elim k 0]
    change weightedL1 _ (Pi.basisFun ℝ (Fin 1) 0) = 1
    simp [weightedL1, Pi.basisFun_apply]
  · intro x k
    change |(Pi.basisFun ℝ (Fin 1)).repr (x : Fin 1 → ℝ) k| ≤ _
    rw [Pi.basisFun_repr, Subsingleton.elim k 0]
    simp [weightedL1]

/-- The hypotheses of `two_budgets` can be satisfied simultaneously: an
explicit instance with `n = 2` and a single place. -/
theorem two_budgets_hypotheses_satisfiable :
    ∃ (μ δ : Fin 1 → ℝ) (W Q : Fin 1 → Mat 2) (θ C₁ C₂ ρ g b : ℝ),
      (∀ l, 0 < μ l) ∧ (∀ l i j, W l i j = W l j i) ∧ (∀ l i, W l i i = 0) ∧
      (0 ≤ θ ∧ θ < 1) ∧ 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      (∀ l, Certificate (W l) (Q l) (δ l) θ C₁ C₂) ∧
      0 < g ∧ (0 ≤ b ∧ b ≤ 1) ∧
      (∀ i j, i ≠ j → weightedSum μ Q i j ≤ -g) ∧
      (∀ i j, i ≠ j →
        0 ≤ -(weightedSum μ W i j) ∧ -(weightedSum μ W i j) ≤ b * g) ∧
      1 ≤ ρ ∧ ((placeTable W).rank : ℝ) ≤ ρ ∧
      HasAuerbachBasis μ (Submodule.span ℝ (Set.range (placeTable W).row)) := by
  refine ⟨fun _ => 1, fun _ => 1 / 2, fun _ => W₀, fun _ => Q₀, 0, 1, 1, 1, 1, 1,
    fun _ => zero_lt_one, ?_, ?_, by norm_num, le_rfl, le_rfl, fun _ => example_certificate,
    zero_lt_one, by norm_num, ?_, ?_, le_rfl, ?_, example_auerbach⟩
  · intro _ i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro _ i
    fin_cases i <;> rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [weightedSum_apply, Q₀] at *
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [weightedSum_apply, W₀] at *
  · have hrank : (placeTable (fun _ : Fin 1 => W₀)).rank ≤ 1 := by
      simpa using (placeTable (fun _ : Fin 1 => W₀)).rank_le_card_width
    exact_mod_cast hrank

end

end AngularRank
