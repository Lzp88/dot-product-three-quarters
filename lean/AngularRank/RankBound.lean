import AngularRank.Places
import Mathlib.RingTheory.Localization.Module

/-! # The dimension count in Section 4.3

On positive elements the real logarithm detects multiplicative relations.
Thus a real-independent family of rows of local evaluations gives a
rational-independent family of real logarithms.
-/

namespace AngularRank

noncomputable section

variable {L : Type*} [Field L] {n m : ℕ} {σ₀ : L →+* ℝ} {x y : Fin n → L}

/-- The additive evaluations of products used in “The dimension” in Section 4.3. -/
theorem neg_log_abv_mul (v : AbsoluteValue L ℝ) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    -Real.log (v (a * b)) = -Real.log (v a) + -Real.log (v b) := by
  rw [map_mul, Real.log_mul (v.ne_zero_iff.mpr ha) (v.ne_zero_iff.mpr hb), neg_add]

private def evaluationHom (f : L → ℝ)
    (hf : ∀ a b : L, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b) : Lˣ →* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (f a)
  map_one' := by
    change f 1 = 0
    have := hf 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at this
    linarith
  map_mul' a b := congrArg Multiplicative.ofAdd (hf a b a.ne_zero b.ne_zero)

/-- For “The dimension” in Section 4.3, independent rows give rationally independent real logarithms. -/
private theorem independent_logs_of_rows {ι : Type*} [Fintype ι]
    (a : ι → L) (ha : ∀ i, 0 < σ₀ (a i)) (f : Fin m → L → ℝ)
    (hf : ∀ l a b, a ≠ 0 → b ≠ 0 → f l (a * b) = f l a + f l b)
    (hr : LinearIndependent ℝ (fun i l => f l (a i))) :
    LinearIndependent ℚ (fun i => Real.log (σ₀ (a i))) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply Fintype.linearIndependent_iff.mpr
  intro d hd
  have hlog : Real.log (∏ i, σ₀ (a i) ^ d i) = 0 := by
    rw [Real.log_prod (fun i _ => zpow_ne_zero _ (ha i).ne')]
    simpa only [Real.log_zpow, zsmul_eq_mul] using hd
  have he := congrArg Real.exp hlog
  rw [Real.exp_log (Finset.prod_pos fun i _ => zpow_pos (ha i) _), Real.exp_zero] at he
  let u (i : ι) : Lˣ := Units.mk0 (a i) (fun hz => (ha i).ne' (by simp [hz]))
  have hprod : ∏ i, u i ^ d i = 1 := by
    apply Units.ext
    apply σ₀.injective
    simpa [Units.coe_prod, u] using he
  have hrows : (∑ i, (d i : ℝ) • (fun l => f l (a i))) = 0 := by
    ext l
    have heval := congrArg Multiplicative.toAdd (congrArg (evaluationHom (f l) (hf l)) hprod)
    simp only [map_prod, map_zpow, map_one, toAdd_prod, toAdd_zpow, toAdd_one] at heval
    change ∑ i, d i • f l (a i) = 0 at heval
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zsmul_eq_mul]
      using heval
  intro i
  exact_mod_cast Fintype.linearIndependent_iff.mp hr (fun i => (d i : ℝ)) hrows i

/-- The cosine set used in the rational span in “The dimension” of Section 4.3 is finite. -/
private theorem finite_cosineSet (σ₀ : L →+* ℝ) (x y : Fin n → L) :
    (cosineSet σ₀ x y).Finite := by
  apply (Set.finite_range (fun e : Fin n × Fin n => σ₀ (cosL x y e.1 e.2))).subset
  rintro _ ⟨i, j, _, rfl⟩
  exact ⟨(i, j), rfl⟩

/-- The table rank bound in “The dimension” of Section 4.3, with zero diagonal. -/
theorem BandConfiguration.rank_place_evaluations (h : BandConfiguration σ₀ x y)
    (f : Fin m → L → ℝ) (hf : ∀ l a b, a ≠ 0 → b ≠ 0 → f l (a * b) = f l a + f l b) :
    (placeTable (fun l i j => if i = j then 0 else f l (cosL x y i j))).rank ≤
      mulRank (cosineSet σ₀ x y) := by
  classical
  let B := placeTable (fun l i j => if i = j then 0 else f l (cosL x y i j))
  change B.rank ≤ _
  rw [B.rank_eq_finrank_span_row]
  let V := Submodule.span ℚ (Real.log '' cosineSet σ₀ x y)
  let _ : Module.Finite ℚ V :=
    Module.Finite.span_of_finite ℚ ((finite_cosineSet σ₀ x y).image Real.log)
  obtain ⟨b, hb, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range B.row)
  choose p hp using hb
  let a k := if (p k).1 = (p k).2 then (1 : L) else cosL x y (p k).1 (p k).2
  have ha k : 0 < σ₀ (a k) := by
    dsimp only [a]
    split
    · simp
    · exact h.cos_pos ‹_›
  have hrows : (fun k l => f l (a k)) = b := by
    funext k l
    rw [← hp k]
    change f l (a k) = if _ then _ else _
    dsimp only [a]
    split
    · have hone := hf l 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at hone
      linarith
    · rfl
  have hl := independent_logs_of_rows a ha f hf (hrows.symm ▸ hind)
  have hsub : Submodule.span ℚ (Set.range (fun k => Real.log (σ₀ (a k)))) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    dsimp only [a]
    split
    · simp
    · exact Submodule.subset_span ⟨_, ⟨(p k).1, (p k).2, ‹_›, rfl⟩, rfl⟩
  have hle := Submodule.finrank_mono hsub
  rwa [finrank_span_eq_card hl, Fintype.card_fin] at hle

/-- The final lower bound on the multiplicative rank in “The dimension” of Section 4.3. -/
theorem BandConfiguration.one_le_mulRank (h : BandConfiguration σ₀ x y) (hn : 2 ≤ n) :
    1 ≤ mulRank (cosineSet σ₀ x y) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  let V := Submodule.span ℚ (Real.log '' cosineSet σ₀ x y)
  let _ : Module.Finite ℚ V :=
    Module.Finite.span_of_finite ℚ ((finite_cosineSet σ₀ x y).image Real.log)
  change 0 < Module.finrank ℚ V
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨Real.log (σ₀ (cosL x y i j)), Submodule.subset_span ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩⟩, ?_⟩
  exact fun hz => (Real.log_neg (h.cos_pos hij) (h.band i j hij).2).ne (congrArg Subtype.val hz)

end

end AngularRank
