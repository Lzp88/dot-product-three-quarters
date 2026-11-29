import AngularRank.EquallySpaced.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Equally spaced directions: rank from a correlation

If `W` has operator norm at most `√B`, then
`⟨L, W⟩² ≤ rank(L) · B · ‖L‖²` for the entrywise inner product and the
Frobenius norm: project the rows of `W` to the row space of `L`.

The proof expands every row of `L` in an orthonormal basis `e_1, …, e_r` of
the row space, `r = rank L`. With `c i k = ⟨e_k, L_i⟩` and
`d i k = ⟨e_k, W_i⟩` one has `⟨L, W⟩ = ∑ i k, c i k * d i k`,
`∑ i k, c i k ^ 2 = ‖L‖²` and `∑ i, d i k ^ 2 ≤ B` for every `k`, so the
Cauchy–Schwarz inequality over the pairs `(i, k)` gives the bound.
-/

namespace AngularRank
namespace EquallySpaced

open scoped RealInnerProductSpace

/-- The Cauchy–Schwarz inequality for double sums. -/
private theorem sq_sum_sum_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ] (c d : ι → κ → ℝ) :
    (∑ i, ∑ k, c i k * d i k) ^ 2 ≤ (∑ i, ∑ k, c i k ^ 2) * ∑ i, ∑ k, d i k ^ 2 := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

set_option linter.unusedVariables false in
/-- If `∑ i, (∑ p, W i p * b p) ^ 2 ≤ B * ∑ p, b p ^ 2` for every vector `b`
(the operator norm of `W` is at most `√B`), then the square of the entrywise
inner product of `L` and `W` is at most `rank L * B` times the square of the
Frobenius norm of `L`. (The proof does not use that `B` is nonnegative.) -/
theorem sq_inner_le_rank_mul {R C : Type} [Fintype R] [Fintype C] (L W : Matrix R C ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ b : C → ℝ, ∑ i, (∑ p, W i p * b p) ^ 2 ≤ B * ∑ p, b p ^ 2) :
    (∑ i, ∑ p, L i p * W i p) ^ 2 ≤ (L.rank : ℝ) * B * ∑ i, ∑ p, L i p ^ 2 := by
  classical
  -- The row space `V` of `L`, inside the Euclidean space `ℝ^C`.
  let toE : (C → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ C := (WithLp.linearEquiv 2 ℝ (C → ℝ)).symm
  let V : Submodule ℝ (EuclideanSpace ℝ C) :=
    (Submodule.span ℝ (Set.range L.row)).map toE.toLinearMap
  have hV : Module.finrank ℝ V = L.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact LinearEquiv.finrank_map_eq toE _
  have hmem : ∀ i, toE (L.row i) ∈ V := fun i =>
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  -- An orthonormal basis of `V`, and the coordinates of the rows of `L` and `W`.
  let e := stdOrthonormalBasis ℝ V
  let x : R → V := fun i => ⟨toE (L.row i), hmem i⟩
  let c : R → Fin (Module.finrank ℝ V) → ℝ := fun i k => ⟪e k, x i⟫
  let d : R → Fin (Module.finrank ℝ V) → ℝ :=
    fun i k => ∑ p, W i p * (e k : EuclideanSpace ℝ C) p
  have hin : ∀ (u : EuclideanSpace ℝ C) (w : C → ℝ), ⟪u, toE w⟫ = ∑ p, w p * u p := by
    intro u w
    simp [PiLp.inner_apply, toE]
  -- `⟨L_i, W_i⟩ = ∑ k, c i k * d i k`, since `L_i` lies in `V`.
  have h1 : ∀ i, ∑ p, L i p * W i p = ∑ k, c i k * d i k := by
    intro i
    have h := congrArg (fun v : V => ⟪(v : EuclideanSpace ℝ C), toE (W.row i)⟫)
      (e.sum_repr' (x i))
    simp only [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_smul_left,
      conj_trivial] at h
    simp only [hin] at h
    calc ∑ p, L i p * W i p = ∑ p, W.row i p * (x i : EuclideanSpace ℝ C) p :=
          Finset.sum_congr rfl fun p _ => mul_comm _ _
      _ = ∑ k, c i k * d i k := h.symm
  -- `∑ k, c i k ^ 2 = ‖L_i‖²`.
  have h2 : ∀ i, ∑ k, c i k ^ 2 = ∑ p, L i p ^ 2 := by
    intro i
    rw [e.sum_sq_inner_right (x i), Submodule.coe_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  -- `∑ i, d i k ^ 2 ≤ B`, by the hypothesis applied to the unit vector `e k`.
  have h3 : ∀ k, ∑ i, d i k ^ 2 ≤ B := by
    intro k
    have h := hW (fun p => (e k : EuclideanSpace ℝ C) p)
    have hn : ∑ p, ((e k : EuclideanSpace ℝ C) p) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, ← Submodule.coe_norm, e.norm_eq_one]
      norm_num
    rw [hn, mul_one] at h
    exact h
  calc (∑ i, ∑ p, L i p * W i p) ^ 2 = (∑ i, ∑ k, c i k * d i k) ^ 2 := by simp only [h1]
    _ ≤ (∑ i, ∑ k, c i k ^ 2) * ∑ i, ∑ k, d i k ^ 2 := sq_sum_sum_mul_le c d
    _ = (∑ i, ∑ p, L i p ^ 2) * ∑ k, ∑ i, d i k ^ 2 := by
      simp only [h2]
      congr 1
      exact Finset.sum_comm
    _ ≤ (∑ i, ∑ p, L i p ^ 2) * ∑ _k : Fin (Module.finrank ℝ V), B := by
      gcongr with k _
      exact h3 k
    _ = (L.rank : ℝ) * B * ∑ i, ∑ p, L i p ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hV]
      ring

end EquallySpaced
end AngularRank
