import AngularRank.TotallyRealPlaces

/-! # The finite-place cost of an integer direction

The positive local height of a unit vector pays for one endpoint in a
negative matching. The product formula sums these endpoint costs.
-/

namespace AngularRank.IntegerHeight

open NumberField
noncomputable section
variable {L : Type*} [Field L] [NumberField L] {n : ℕ}

/-- The exponential of the positive local height of a pair of coordinates. -/
def size (v : FinitePlace L) (x y : L) : ℝ := max 1 (max (v x) (v y))

/-- A matching charges each endpoint at most once. -/
private theorem matching_le {w : Fin n → Fin n → ℝ} (H : Fin n → ℝ) (hH : ∀ i, 0 ≤ H i)
    (hw : ∀ i j, i ≠ j → w i j ≤ H i + H j) : matchingMax w ≤ ∑ i, H i := by
  obtain ⟨A, hA, hmax⟩ := matchingMax_attained w
  rw [hmax]
  calc
    _ ≤ ∑ e ∈ A, (H e.1 + H e.2) := Finset.sum_le_sum fun e he => hw _ _ (hA.1 e he).ne
    _ = ∑ e ∈ A, ∑ i, if e.1 = i ∨ e.2 = i then H i else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have split (i) : (if e.1 = i ∨ e.2 = i then H i else 0) =
          (if e.1 = i then H i else 0) + (if e.2 = i then H i else 0) := by
        by_cases h : e.1 = i <;> by_cases h' : e.2 = i <;> simp [h, h']
        exact ((hA.1 e he).ne (h.trans h'.symm)).elim
      simp [split, Finset.sum_add_distrib]
    _ = ∑ i, ((A.filter fun e => e.1 = i ∨ e.2 = i).card : ℝ) * H i := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hA.2 i : (_ : ℝ) ≤ 1) (hH i)).trans_eq (one_mul _)

/-- The ultrametric triangle inequality bounds the negative matching by the sum of local heights. -/
theorem local_matching {σ : L →+* ℝ} {x y : Fin n → L} (h : BandConfiguration σ x y)
    (v : FinitePlace L) :
    matchingMax (fun i j => max (-(finiteW x y v i j)) 0) ≤ ∑ i, Real.log (size v (x i) (y i)) := by
  let s i := size v (x i) (y i)
  have hs i : 1 ≤ s i := le_max_left _ _
  have hp i : 0 < s i := zero_lt_one.trans_le (hs i)
  have hx i : v (x i) ≤ s i := (le_max_left ..).trans (le_max_right ..)
  have hy i : v (y i) ≤ s i := (le_max_right ..).trans (le_max_right ..)
  apply matching_le _ (fun i => Real.log_nonneg (hs i))
  intro i j hij
  simp only [finiteW, if_neg hij, neg_neg]
  apply max_le _ (add_nonneg (Real.log_nonneg (hs i)) (Real.log_nonneg (hs j)))
  rw [← Real.log_mul (hp i).ne' (hp j).ne']
  apply Real.log_le_log (v.1.pos_iff.mpr (h.cos_ne_zero hij))
  apply (v.add_le _ _).trans
  simp only [map_mul]
  exact max_le (mul_le_mul (hx i) (hx j) (v.1.nonneg _) (hp i).le)
    (mul_le_mul (hy i) (hy j) (v.1.nonneg _) (hp i).le)

/-- Squaring the normalized coordinates clears the square-root denominator,
including when one coordinate vanishes. -/
theorem local_denominator (v : FinitePlace L) {N a b : ℤ} (hN : 0 < N) {x y : L}
    (hx : (N : L) * x^2 = (a : L)^2) (hy : (N : L) * y^2 = (b : L)^2) :
    2 * Real.log (size v x y) ≤ -Real.log (v (N : L)) := by
  have integral (k : ℤ) : v (k : L) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
    exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one L _ _
  have coord (u : L) (k : ℤ) (he : (N : L) * u^2 = (k : L)^2) :
      v (N : L) * (v u)^2 ≤ 1 := by
    rw [← map_pow, ← map_mul, he, map_pow]
    have hk : 0 ≤ v (k : L) := v.1.nonneg _
    simpa only [one_pow] using (sq_le_sq₀ hk zero_le_one).mpr (integral k)
  have denom : v (N : L) * (size v x y)^2 ≤ 1 := by
    unfold size
    rcases le_total (v x) (v y) with h | h
    · rw [max_eq_right h]
      rcases le_total 1 (v y) with h' | h'
      · simpa [max_eq_right h'] using coord y b hy
      · simpa [max_eq_left h'] using integral N
    · rw [max_eq_left h]
      rcases le_total 1 (v x) with h' | h'
      · simpa [max_eq_right h'] using coord x a hx
      · simpa [max_eq_left h'] using integral N
  have hpos : 0 < v (N : L) := v.1.pos_iff.mpr (by exact_mod_cast hN.ne')
  have hsize : 0 < size v x y := zero_lt_one.trans_le (le_max_left ..)
  have hl := Real.log_nonpos (mul_nonneg hpos.le (sq_nonneg _)) denom
  rw [Real.log_mul hpos.ne' (pow_ne_zero _ hsize.ne'), Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl]

/-- The product formula for each positive integer denominator sums the local
matching bounds over the chosen finite places. -/
theorem sum_matching {σ : L →+* ℝ} {x y : Fin n → L} (h : BandConfiguration σ x y)
    (hr : ∀ w : InfinitePlace L, w.IsReal) (S : Finset (FinitePlace L))
    (N a b : Fin n → ℤ) (hN : ∀ i, 0 < N i)
    (hs : ∀ i, (Function.support fun v : FinitePlace L => Real.log (v (N i : L))) ⊆ ↑S)
    (hx : ∀ i, (N i : L) * (x i)^2 = (a i : L)^2)
    (hy : ∀ i, (N i : L) * (y i)^2 = (b i : L)^2) :
    2 * ∑ v ∈ S, matchingMax (fun i j => max (-(finiteW x y v i j)) 0) ≤
      (Module.finrank ℚ L : ℝ) * ∑ i, Real.log (N i : ℝ) := by
  have at_infty (w : InfinitePlace L) (i) : w (N i : L) = (N i : ℝ) := by
    rw [← InfinitePlace.norm_embedding_of_isReal (hr w), map_intCast, Real.norm_eq_abs,
      abs_of_pos (by exact_mod_cast hN i)]
  calc
    _ ≤ 2 * ∑ v ∈ S, ∑ i, Real.log (size v (x i) (y i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => local_matching h v) (by norm_num)
    _ = ∑ i, ∑ v ∈ S, 2 * Real.log (size v (x i) (y i)) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ v ∈ S, -Real.log (v (N i : L)) := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun v _ => local_denominator v (hN i) (hx i) (hy i)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_neg_distrib, TotallyReal.finite_log_sum σ hr S (by exact_mod_cast (hN i).ne') (hs i), neg_neg]
      simp [at_infty, TotallyReal.card_places hr]

end
end AngularRank.IntegerHeight
