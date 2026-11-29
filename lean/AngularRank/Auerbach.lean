import AngularRank.AssemblyDefs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Auerbach's lemma for weighted `ℓ¹` norms

The classical input of Lemma 3.1 of the paper: every subspace of a
finite-dimensional coordinate space with a weighted `ℓ¹` norm has a basis of
unit vectors whose coordinate functionals have norm at most one.
-/

namespace AngularRank

/-- **Auerbach's lemma** for all weighted `ℓ¹` norms on finite-dimensional
coordinate spaces. -/
theorem auerbachLemma : AuerbachLemma := by
  classical
  intro m μ hμ V
  let N (x : V) := weightedL1 μ x
  have hsmul (t : ℝ) (x : V) : N (t • x) = |t| * N x := by
    simp [N, weightedL1, Finset.mul_sum, abs_mul, mul_left_comm]
  have hterm (x : V) (l : Fin m) : μ l * |x.val l| ≤ N x :=
    Finset.single_le_sum (f := fun i => μ i * |x.val i|)
      (fun i _ => mul_nonneg (hμ i).le (abs_nonneg _)) (Finset.mem_univ l)
  have hpos (x : V) (hx : x ≠ 0) : 0 < N x := by
    by_contra! hn
    apply hx
    ext l
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right ((hterm x l).trans hn) (hμ l))
  let S := {x : V | N x = 1}
  have hnorm (x : V) (hx : x ≠ 0) : (N x)⁻¹ • x ∈ S := by
    change N _ = 1
    rw [hsmul, abs_of_pos (inv_pos.mpr (hpos x hx)), inv_mul_cancel₀ (hpos x hx).ne']
  have hcont : Continuous N := by
    dsimp [N, weightedL1]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply i).comp continuous_subtype_val).abs)
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcont continuous_const)
    apply (Metric.isBounded_iff_subset_closedBall (0 : V)).mpr
    refine ⟨∑ l, (μ l)⁻¹, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x.val‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun l _ => (inv_pos.mpr (hμ l)).le)).mpr
    intro l
    have ht := hterm x l
    rw [show N x = 1 from hx, mul_comm] at ht
    exact ((le_div_iff₀ (hμ l)).mpr ht).trans (by
      simpa only [one_div] using Finset.single_le_sum (f := fun i => 1 / μ i)
        (fun i _ => (one_div_pos.mpr (hμ i)).le) (Finset.mem_univ l))
  let b := Module.finBasis ℝ V
  let T := Set.univ.pi (fun _ : Fin (Module.finrank ℝ V) => S)
  let u := fun k => (N (b k))⁻¹ • b k
  have hu : u ∈ T := fun k _ => hnorm _ (b.ne_zero k)
  have hd : Continuous (fun v => |b.det v|) := by
    apply Continuous.abs
    change Continuous (fun v => (b.toMatrix v).det)
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  obtain ⟨v, hv, hmax⟩ := (isCompact_univ_pi fun _ => hS).exists_isMaxOn ⟨u, hu⟩ hd.continuousOn
  have hdu : b.det u ≠ 0 := by
    dsimp only [u]
    rw [b.det.map_smul_univ, b.det_self, smul_eq_mul, mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => inv_ne_zero (hpos _ (b.ne_zero k)).ne'
  have hdv := (abs_pos.mpr hdu).trans_le (hmax hu)
  obtain ⟨hli, hsp⟩ := (b.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hdv))
  let e := Module.Basis.mk hli hsp.ge
  have he (i) : e i = v i := Module.Basis.mk_apply _ _ _
  refine ⟨e, fun i => he i ▸ hv i (Set.mem_univ i), ?_⟩
  intro x i
  by_cases hx : x = 0
  · simp [hx, weightedL1]
  have hup : Function.update v i ((N x)⁻¹ • x) ∈ T := by
    intro j hj
    by_cases h : j = i
    · simpa [h] using hnorm x hx
    · simpa [Function.update_of_ne h] using hv j hj
  have hc := congrArg (fun f : V →ₗ[ℝ] ℝ => f ((N x)⁻¹ • x))
    (b.det_smul_mk_coord_eq_det_update hli hsp.ge i)
  change b.det v * e.repr ((N x)⁻¹ • x) i = b.det (Function.update v i _) at hc
  have hb := hmax hup
  change |b.det (Function.update v i _)| ≤ |b.det v| at hb
  rw [← hc, abs_mul] at hb
  have hle : |e.repr ((N x)⁻¹ • x) i| ≤ 1 := (mul_le_mul_iff_right₀ hdv).mp (by simpa using hb)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (hpos x hx)] at hle
  exact (inv_mul_le_iff₀ (hpos x hx)).mp hle |>.trans_eq (mul_one _)

end AngularRank
