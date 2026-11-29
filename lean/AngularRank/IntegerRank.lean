import AngularRank.IntegerHeights
import AngularRank.ZeroDefectBudget
import AngularRank.FinitePlaces
import AngularRank.Auerbach

/-! # Rank and height in the field of normalized integer directions -/

namespace AngularRank.IntegerHeight

open NumberField
noncomputable section

/-- Apply the zero-defect trace and matching estimates to the finite places,
including the supports of all the integer denominators in the place family. -/
theorem field_bound {L : Type} [Field L] [NumberField L] {n : ℕ} (hn : 2 ≤ n)
    {σ : L →+* ℝ} {x y : Fin n → L} (h : BandConfiguration σ x y)
    (hr : ∀ w : InfinitePlace L, w.IsReal)
    (hb : ∀ (w : InfinitePlace L) (i j : Fin n), i ≠ j →
      Real.sqrt 3 / 2 ≤ w (cosL x y i j) ∧ w (cosL x y i j) < 1)
    (N a b : Fin n → ℤ) (hN : ∀ i, 0 < N i)
    (hx : ∀ i, (N i : L) * (x i)^2 = (a i : L)^2)
    (hy : ∀ i, (N i : L) * (y i)^2 = (b i : L)^2) :
    (n : ℝ) * ((n : ℝ) - 1) * (Real.log 3 / 2) ≤
      5 * (mulRank (cosineSet σ x y) : ℝ) * ∑ i, Real.log (N i : ℝ) := by
  classical
  obtain ⟨Qv, cert, bound, active⟩ := finitePlaceCertificates L n σ x y hn h
  let supp i := Function.support fun v : FinitePlace L => Real.log (v (N i : L))
  have hfin : (⋃ i, supp i).Finite := Set.finite_iUnion fun i =>
    finite_log_support (by exact_mod_cast (hN i).ne' : (N i : L) ≠ 0)
  obtain ⟨S, hS, hs⟩ := Assembly.exists_place_support h (active.union hfin)
  have hden i : supp i ⊆ ↑S := fun _ hv => hS (Or.inr (Set.mem_iUnion_of_mem i hv))
  let m := Fintype.card ↥S
  let e : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
  let μ (_ : Fin m) : ℝ := 1
  let W (l : Fin m) := finiteW x y (e l).val
  let Q (l : Fin m) := Qv (e l).val
  let d : ℝ := Module.finrank ℚ L
  let g := (1/2 : ℝ) * Real.log 3
  let ρ : ℝ := mulRank (cosineSet σ x y)
  have hd : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have reindex (f : FinitePlace L → ℝ) : ∑ l, f (e l).val = ∑ v ∈ S, f v := by
    rw [e.sum_comp (fun p => f p.val)]
    exact Finset.sum_coe_sort S f
  have eval_sum (A : FinitePlace L → Mat n) (i j : Fin n) :
      weightedSum μ (fun l => A (e l).val) i j = ∑ v ∈ S, A v i j := by
    simpa only [weightedSum_apply, μ, one_mul] using reindex (fun v => A v i j)
  have bounds (i j : Fin n) (hij : i ≠ j) := TotallyReal.finite_budgets h hr hb S hij
    (hs i j hij).1 (hs i j hij).2 Qv (fun v => bound v i j hij)
  have gap (i j) (hij : i ≠ j) : weightedSum μ Q i j ≤ -(d*g) := by
    rw [eval_sum Qv]
    exact (bounds i j hij).2
  have loss (i j) (hij : i ≠ j) : 0 ≤ -(weightedSum μ W i j) := by
    rw [eval_sum (finiteW x y)]
    simpa only [finiteW, if_neg hij, Finset.sum_neg_distrib, neg_neg] using (bounds i j hij).1.1
  have rank : ((placeTable W).rank : ℝ) ≤ ρ := by
    dsimp only [W, finiteW, ρ]
    exact_mod_cast h.rank_place_evaluations (fun l a => -Real.log ((e l).val a))
      (fun l _ _ ha hb => neg_log_abv_mul (e l).val.val ha hb)
  have hμ (l : Fin m) : 0 < μ l := zero_lt_one
  have budget := Budgets.zero_defect_budget hn hμ (mul_pos hd band_gap_constants.1)
    (fun l => cert (e l).val) gap loss rank
    (auerbachLemma m μ hμ (Submodule.span ℝ (Set.range (placeTable W).row)))
  let cost (v : FinitePlace L) := matchingMax (fun i j => max (-(finiteW x y v i j)) 0)
  change _ ≤ 10 * ρ * ∑ l, 1 * cost (e l).val at budget
  simp only [one_mul, reindex cost] at budget
  have heights := sum_matching h hr S N a b hN hden hx hy
  change 2 * ∑ v ∈ S, cost v ≤ d * _ at heights
  have prod := mul_le_mul_of_nonneg_left heights (show 0 ≤ 5 * ρ by dsimp [ρ]; positivity)
  apply (mul_le_mul_iff_right₀ hd).mp
  change (n : ℝ) * ((n : ℝ)-1) * (d * ((1/2 : ℝ) * Real.log 3)) ≤ _ at budget
  change d * _ ≤ d * (5 * ρ * _)
  linarith only [budget, prod]

end
end AngularRank.IntegerHeight
