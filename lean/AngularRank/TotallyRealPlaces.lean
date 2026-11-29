import AngularRank.AssemblyProof

/-! # The sum over finite places in Remark 4.4 -/

namespace AngularRank.TotallyReal
open NumberField
open scoped Classical
noncomputable section
variable {L : Type*} [Field L] [NumberField L] {n : ℕ} {σ : L →+* ℝ} {x y : Fin n → L}

local notation "g" => ((1/2 : ℝ) * Real.log 3)
local notation "f" => (Real.log (2 / Real.sqrt 3))

/-- The real-place band in Remark 4.4 is a bound on the absolute cosine.
Both possible signs give the same cosine loss and determinant gap. -/
theorem local_bounds (h : BandConfiguration σ x y) {i j} (hij : i ≠ j)
    (w : InfinitePlace L) (hw : w.IsReal)
    (hc : Real.sqrt 3 / 2 ≤ w (cosL x y i j) ∧ w (cosL x y i j) < 1) :
    (0 ≤ -Real.log (w (cosL x y i j)) ∧ -Real.log (w (cosL x y i j)) ≤ f) ∧
      g ≤ Real.log (w (cosL x y i j / detL x y i j)) := by
  let c := cosL x y i j
  let d := detL x y i j
  have hp : 0 < w c := w.1.pos_iff.mpr (h.cos_ne_zero hij)
  have hd : 0 < w d := w.1.pos_iff.mpr (h.det_ne_zero hij)
  have iden : d^2+c^2=1 := by
    calc
      _ = (x i^2+y i^2)*(x j^2+y j^2) := by dsimp [c,d,cosL,detL]; ring
      _ = 1 := by rw [h.unit,h.unit,one_mul]
  have sq : (w d)^2 + (w c)^2 = 1 := by
    rw [← InfinitePlace.norm_embedding_of_isReal hw,← InfinitePlace.norm_embedding_of_isReal hw,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    simpa only [map_add,map_pow,map_one] using congrArg (InfinitePlace.embedding_of_isReal hw) iden
  have hc₂ := (sq_le_sq₀ (by positivity : 0 ≤ √3 / 2) hp.le).mpr hc.1
  have hd₂ : w d ≤ 1/2 := by nlinarith only [sq,hc₂,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨⟨neg_nonneg.mpr (Real.log_nonpos hp.le hc.2.le),?_⟩,?_⟩
  · rw [← Real.log_inv,inv_eq_one_div]
    exact Real.log_le_log (one_div_pos.mpr hp) ((div_le_div_iff₀ hp (by positivity)).mpr (by linarith only [hc.1]))
  · change g ≤ Real.log (w (c/d))
    rw [map_div₀, show g = Real.log (√3) by rw [Real.log_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring]
    exact Real.log_le_log (by positivity) ((le_div_iff₀ hd).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hd₂ (Real.sqrt_nonneg 3),hc.1]))

/-- In a totally real field the full omitted archimedean sum has exactly
the field degree many terms of multiplicity one. -/
theorem card_places (hr : ∀ w : InfinitePlace L, w.IsReal) :
    Fintype.card (InfinitePlace L) = Module.finrank ℚ L := by
  simpa [fun w => (hr w).mult_eq_one] using InfinitePlace.sum_mult_eq (K := L)

/-- The product formula in Remark 4.4 with all real-place terms moved to the other side. -/
theorem finite_log_sum (σ : L →+* ℝ) (hr : ∀ w : InfinitePlace L, w.IsReal)
    (S : Finset (FinitePlace L)) {a : L} (ha : a ≠ 0)
    (hs : (Function.support fun v : FinitePlace L => Real.log (v a)) ⊆ ↑S) :
    ∑ v ∈ S, Real.log (v a) = -(∑ w : InfinitePlace L, Real.log (w a)) := by
  have h := log_product_formula_on σ ha S hs
  simp only [fun w => (hr w).mult_eq_one,Nat.cast_one,one_mul] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (distinguishedPlace σ)),distinguishedPlace_apply]
  linarith only [h]

/-- The two product formulas of Remark 4.4, before division by the degree. -/
theorem finite_budgets (h : BandConfiguration σ x y) (hr : ∀ w : InfinitePlace L, w.IsReal)
    (hb : ∀ w : InfinitePlace L, ∀ i j, i ≠ j →
      Real.sqrt 3 / 2 ≤ w (cosL x y i j) ∧ w (cosL x y i j) < 1)
    (S : Finset (FinitePlace L)) {i j} (hij : i ≠ j)
    (hs : (Function.support fun v : FinitePlace L => Real.log (v (cosL x y i j))) ⊆ ↑S)
    (ht : (Function.support fun v : FinitePlace L => Real.log (v (cosL x y i j / detL x y i j))) ⊆ ↑S)
    (Q : FinitePlace L → Mat n) (hQ : ∀ v, Q v i j ≤ Real.log (v (cosL x y i j)) - Real.log (v (detL x y i j))) :
    (0 ≤ ∑ v ∈ S, Real.log (v (cosL x y i j)) ∧
      (∑ v ∈ S, Real.log (v (cosL x y i j))) ≤ (Module.finrank ℚ L : ℝ)*f) ∧
    (∑ v ∈ S, Q v i j) ≤ -((Module.finrank ℚ L : ℝ)*g) := by
  let c := cosL x y i j
  let d := detL x y i j
  have localB (w : InfinitePlace L) := local_bounds h hij w (hr w) (hb w i j hij)
  have hf := finite_log_sum σ hr S (h.cos_ne_zero hij) hs
  have hg := finite_log_sum σ hr S (div_ne_zero (h.cos_ne_zero hij) (h.det_ne_zero hij)) ht
  rw [← Finset.sum_neg_distrib] at hf
  rw [hf]
  refine ⟨⟨Finset.sum_nonneg fun w _ => (localB w).1.1, ?_⟩,?_⟩
  · simpa [card_places hr] using Finset.sum_le_sum (s := Finset.univ) (fun w _ => (localB w).1.2)
  · calc
      _ ≤ ∑ v ∈ S, Real.log (v (c / d)) := by
        apply Finset.sum_le_sum
        intro v _
        have hvc : v c ≠ 0 := v.1.ne_zero_iff.mpr (h.cos_ne_zero hij)
        have hvd : v d ≠ 0 := v.1.ne_zero_iff.mpr (h.det_ne_zero hij)
        rw [map_div₀,Real.log_div hvc hvd]
        exact hQ v
      _ = _ := hg
      _ ≤ _ := by
        apply neg_le_neg
        simpa [card_places hr] using (Finset.sum_le_sum (s := Finset.univ) (fun w _ => (localB w).2))

end
end AngularRank.TotallyReal
