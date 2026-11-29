import AngularRank.WeightedPalette
import AngularRank.Rays

/-! # Weighted rank cost for rays ordered by occupancy -/

namespace AngularRank.Reduction

noncomputable section

/-- The occupancy of ray k in zero-based indexing, extended by zero beyond the last ray. -/
def Rays.occupancy {P : Finset Point} {d : ℕ} (R : Rays P d) (k : ℕ) : ℕ :=
  if hk : k < d then (R.A ⟨k,hk⟩).card else 0

theorem Rays.occupancy_antitone {P : Finset Point} {d : ℕ} (R : Rays P d) : Antitone R.occupancy := by
  intro a b hab
  by_cases hb : b < d
  · simp only [Rays.occupancy, dif_pos hb, dif_pos (hab.trans_lt hb)]
    exact R.ordered (show (⟨a, hab.trans_lt hb⟩ : Fin d) ≤ ⟨b,hb⟩ from hab)
  · simp [Rays.occupancy, hb]

/-- The multiplicative rank of the off-diagonal cosines of rays 0 through k, inclusive. -/
def Rays.prefixRank {P : Finset Point} {d : ℕ} (R : Rays P d) (k : Fin d) : ℕ :=
  let e := Fin.castLE k.isLt
  mulRank (cosineSet (RingHom.id ℝ) (fun i => Real.cos (R.θ (e i))) (fun i => Real.sin (R.θ (e i))))

/-- The full palette pays once for the largest occupancy and half of each
prefix rank weighted by the drop to the next occupancy. -/
theorem weighted_rank_cost (hFreiman : FreimanLemma) {P : Finset Point} {d : ℕ}
    (hd : 0 < d) (R : Rays P d) :
    (R.occupancy 0 : ℝ) + (1/2 : ℝ) * ∑ k : Fin d,
      ((R.occupancy k : ℝ) - R.occupancy (k.val+1)) * R.prefixRank k ≤ (dotSet P).card := by
  classical
  let o : Fin d := ⟨0,hd⟩
  let w (i j : Fin d) := Real.log (R.g i j) - Real.log (R.g o o)
  let B (i : Fin d) := (R.A i).image Real.log
  let T := (dotSet P).image (fun t => Real.log t - Real.log (R.g o o))
  have hc (i : Fin d) : (B i).card = R.occupancy i := by
    rw [Rays.occupancy, dif_pos i.isLt]
    exact Finset.card_image_of_injOn (Real.log_injOn_pos.mono (fun x hx => R.apos i x hx))
  have hzero i : 0 ∈ B i := by simpa [B] using Finset.mem_image_of_mem Real.log (R.one i)
  obtain ⟨X,hX,charged⟩ := Weighted.prefix_spaces hFreiman hd w B T R.occupancy
    R.occupancy_antitone (by simp [Rays.occupancy]) hc (sub_self _) hzero (by
      intro i j a ha b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨_, R.products.mpr ⟨i,j,u,hu,v,hv,rfl⟩, ?_⟩
      rw [Real.log_mul (mul_pos (R.g_pos i j) (R.apos _ _ hu)).ne' (R.apos _ _ hv).ne',
        Real.log_mul (R.g_pos i j).ne' (R.apos _ _ hu).ne']
      dsimp [w]
      ring)
  have rank (k : Fin d) : (R.prefixRank k : ℝ) ≤ Weighted.dimension (X (k.val+1)) := by
    let e := Fin.castLE k.isLt
    let V := Weighted.space (X (k.val+1))
    let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (X (k.val+1)).finite_toSet
    have mem (i j : Fin (k.val+1)) : w (e i) (e j) ∈ V :=
      hX _ _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    let S := cosineSet (RingHom.id ℝ) (fun i => Real.cos (R.θ (e i))) (fun i => Real.sin (R.θ (e i)))
    have leV : Submodule.span ℚ (Real.log '' S) ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i,j,_,rfl⟩, rfl⟩
      let u := e i
      let v := e j
      let c := cosL (fun l => Real.cos (R.θ l)) (fun l => Real.sin (R.θ l)) u v
      change Real.log c ∈ V
      have ratio : c = R.g u v / Real.sqrt (R.g u u * R.g v v) := by
        rw [R.g_self, R.g_self, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (R.pos u).le,
          Real.sqrt_sq (R.pos v).le, R.g_eq]
        field_simp [(R.pos u).ne', (R.pos v).ne']
        rfl
      have eqn : Real.log c = w u v - (1/2 : ℚ) • w u u - (1/2 : ℚ) • w v v := by
        rw [ratio, Real.log_div (R.g_pos u v).ne' (Real.sqrt_pos.mpr (mul_pos (R.g_pos u u) (R.g_pos v v))).ne',
          Real.log_sqrt (mul_pos (R.g_pos u u) (R.g_pos v v)).le,
          Real.log_mul (R.g_pos u u).ne' (R.g_pos v v).ne']
        simp [Rat.smul_def, w]
        ring
      rw [eqn]
      exact V.sub_mem (V.sub_mem (mem i j) (V.smul_mem _ (mem i i))) (V.smul_mem _ (mem j j))
    exact_mod_cast Submodule.finrank_mono leV
  have sums := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin d) _ =>
    mul_le_mul_of_nonneg_left (rank k) (sub_nonneg.mpr (show (R.occupancy (k.val+1) : ℝ) ≤ R.occupancy k by
      exact_mod_cast R.occupancy_antitone (Nat.le_succ k.val)))
  rw [← Fin.sum_univ_eq_sum_range] at charged
  have ht : (T.card : ℝ) ≤ (dotSet P).card := by exact_mod_cast (Finset.card_image_le : T.card ≤ _)
  linarith only [charged, sums, ht]

end
end AngularRank.Reduction
