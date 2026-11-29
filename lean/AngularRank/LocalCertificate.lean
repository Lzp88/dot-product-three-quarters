import AngularRank.LocalTreeMetric
import AngularRank.FiniteScaling

/-! # The trace, joint estimate and gap in the proof of Theorem 4.1 -/

namespace AngularRank.FiniteLocal.Tower

open scoped Classical
noncomputable section
variable {n : ℕ} (T : Tower n)

def W : Mat n := T.forest.C - T.K

private theorem q_eq (i j : Fin n) : T.forest.Q i j = T.forest.M i j - 2*T.forest.C i j := by
  rw [SignedForest.Q_apply,SignedForest.C_apply]
  by_cases hi : i ∈ T.forest.positive <;> by_cases hj : j ∈ T.forest.positive <;>
    simp [SignedForest.sign,hi,hj] <;> ring

/-- The valuation matrix decomposes as C minus the half tree distance in Theorem 4.1. -/
theorem W_eq (i j) : T.W i j = T.V i j - (T.depth i + T.depth j)/2 := by
  change T.forest.C i j - T.K i j = _
  rw [(T.levels_counts i j).1,T.K_eq]
  ring

/-- The off-diagonal gap of Theorem 4.1 follows from the two level counts. -/
theorem gap (i j) : T.forest.Q i j ≤ T.D i j - T.V i j := by
  linarith only [T.q_eq i j,(T.levels_counts i j).1,(T.levels_counts i j).2]

/-- The forest decomposition agrees with the prescribed zero diagonal in Theorem 4.1. -/
theorem W_diag (i) : T.W i i = 0 := by
  change T.forest.C i i - T.K i i = _
  simp [SignedForest.C_diag,T.K_metric.diag]

/-- Lemma 5.2(iii). A positive opposite-sign count forces the two primitive
vectors to have identical fixed endpoints. -/
theorem common_of_C_pos {i j} (h : 0 < T.forest.C i j) : T.forest.Common i j := by
  by_contra hn
  have hm : T.forest.M i j = 0 := by
    rw [SignedForest.M,SignedForest.kernel_apply]
    apply Finset.sum_eq_zero
    intro U hU
    by_cases hi : i ∈ U
    · have hj : j ∉ U := fun hj => hn ⟨U,hU,hi,hj⟩
      simp [SignedForest.ind,hj]
    · simp [SignedForest.ind,hi]
  simp [SignedForest.C_apply,hm] at h

/-- The disjoint supports in the proof of Theorem 4.1 identify the positive
and negative parts of the valuation matrix exactly. -/
theorem parts (i j : Fin n) :
    max (T.W i j) 0 = T.forest.C i j ∧ max (-(T.W i j)) 0 = T.K i j := by
  have hc := T.forest.C_nonneg i j
  have hk := T.K_metric.nonneg i j
  rcases hc.eq_or_lt with hz | hp
  · simp [W,← hz,max_eq_right (neg_nonpos.mpr hk),max_eq_left hk]
  · simp [W,T.K_common (T.common_of_C_pos hp),max_eq_left hc,max_eq_right (neg_nonpos.mpr hc)]

private theorem conditional {v : Fin n → ℝ} (hv : ∑ i, v i = 0) :
    0 ≤ quad T.W v + quad T.forest.Q v / 2 := by
  have eq : quad T.W v + quad T.forest.Q v / 2 = quad T.forest.M v / 2 - quad T.K v := by
    simp only [quad_eq_sum,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [T.q_eq]
    change v i*v j*(T.forest.C i j - T.K i j) + _ = _
    ring
  rw [eq]
  linarith only [quad_nonneg T.forest.matrices_posSemidef.1 v,T.K_conditional hv]

/-- The projection of Lemma 3.6 uses the identity and multiplicity one. Every
mixed node has at least two labels, and the same-sign error on every root is zero. -/
theorem certificate (hn : 2 ≤ n) (hsymm : ∀ i j, T.W i j = T.W j i) :
    Certificate T.W T.forest.Q 0 (1/2) (5/2) 6 := by
  have hdom (i j : Fin n) (hc : T.forest.Common i j) : T.forest.C i j = T.W i j := by
    simp [W,T.K_common hc]
  have hz : T.forest.H id T.W = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with h
    · change max (T.forest.C i j - T.K i j) 0 = 0
      rw [SignedForest.C_apply, if_pos h.2,T.K_common h.1]
      norm_num
    · rfl
  obtain ⟨ht,hm⟩ := T.forest.projection hn id 1 (by decide) (by
    intro i
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) T.W hsymm T.W_diag
    (fun i j hc _ => (hdom i j hc).le)
  have hall : T.forest.nodes.filter (fun U => 2 ≤ U.card) = T.forest.nodes :=
    Finset.filter_true_of_mem fun _ h => T.nodes_large h
  rw [hall, ← SignedForest.trace_Q, ← SignedForest.mass_Q] at ht
  rw [hz] at hm
  change total T.forest.C ≤ _ + 1/2 * total T.forest.Q + 2*0 at hm
  change T.forest.Q.trace ≤ 1/2 * total T.forest.Q + _ at ht
  have hk (i j) : max (-(T.W i j)) 0 ≤ T.K i j := (T.parts i j).2.le
  have hsum : total T.W = total T.forest.C - total T.K := by simp [W,total,Finset.sum_sub_distrib]
  have hnK : 0 ≤ total T.K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => T.K_metric.nonneg i j
  refine ⟨T.forest.matrices_posSemidef.2,le_rfl, fun _ => T.conditional,?_,?_⟩
  · norm_num at ht ⊢
    linarith only [ht]
  · apply (spreading hn T.W T.K hsymm T.W_diag T.K_metric hk).2
    norm_num at hm ⊢
    linarith only [hm,hsum,hnK,total_nonneg T.forest.matrices_posSemidef.2]

/-- A mixed orbit forces a positive cosine valuation. This gives the last
paragraph of Section 5 even if only the cosine valuations are known to vanish. -/
theorem Q_zero_of_W_zero (h : T.W = 0) : T.forest.Q = 0 := by
  have empty : T.forest.nodes = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro U hu
    obtain ⟨k,hk,hU⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨i,⟨hi,j,hj⟩,rfl⟩ := T.mem_layer.mp hU
    have ho := T.mem_orbit.mpr (Or.inr hj)
    have hc : T.forest.Common i j := ⟨_,hu,T.mem_orbit.mpr (Or.inl rfl),ho⟩
    have hs : ¬(i ∈ T.forest.positive ↔ j ∈ T.forest.positive) := fun hs =>
      (Nat.not_le.mpr hi) ((T.fixed k i).mp (hj.trans ((T.sign_eq ho hi).mp hs).symm))
    have zeroC : T.forest.C i j = 0 := by
      have hz := congrFun (congrFun h i) j
      change T.forest.C i j - T.K i j = 0 at hz
      simpa [T.K_common hc] using hz
    have cm : T.forest.C i j = T.forest.C j i := by
      rw [SignedForest.C_apply,SignedForest.C_apply,if_neg hs,if_neg (fun he => hs he.symm)]
      simpa using T.forest.matrices_posSemidef.1.isHermitian.apply j i
    by_cases hp : i ∈ T.forest.positive
    · exact (T.forest.C_pos hp (fun hj => hs (iff_of_true hp hj)) hc).ne' zeroC
    · have hjp : j ∈ T.forest.positive := by by_contra h; exact hs (iff_of_false hp h)
      obtain ⟨U,hU,hiU,hjU⟩ := hc
      exact (T.forest.C_pos hjp hp ⟨U,hU,hjU,hiU⟩).ne' (cm ▸ zeroC)
  simp [SignedForest.Q,SignedForest.kernel,empty]

end
end AngularRank.FiniteLocal.Tower
