import AngularRank.WhitneyComparison

/-! # Samplewise applications of the signed-forest lemmas in Sections 6.3–6.5 -/

namespace AngularRank.Whitney
open Grid Real Set
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The nodal occupancy sum in Section 6.3. -/
def N (z : Fin n → ℂ) (g : Sample) := (Fst z g).Q.trace
/-- The nodal squared imbalance in Section 6.3. -/
def D (z : Fin n → ℂ) (g : Sample) := SignedForest.mass (Fst z g).Q
/-- The ordered opposite-sign mass in Section 6.3. -/
def B (z : Fin n → ℂ) (g : Sample) := SignedForest.mass (Fst z g).C
/-- Section 6.4 counts ordered pairs in a common Whitney cell, including singleton cells. -/
def S (z : Fin n → ℂ) (g : Sample) : ℝ :=
  ∑ p, ∑ q, if root g (signedPoint z p) = root g (signedPoint z q) then 1 else 0

/-- Numerical bounds on the same-sign constant for the absorption step of Lemma 6.6. -/
theorem c₀_bounds : 0 ≤ c₀ ∧ c₀ ≤ 1/100 := by
  have h : 0 < 1-a^2/2 := by norm_num [a]
  have hlo := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hlo
  have hhi := log_nonpos h.le (by nlinarith [sq_nonneg a])
  unfold a at hlo hhi
  unfold c₀ a
  norm_num at *
  constructor <;> linarith

/-- Numerical bounds on the node weight for Lemmas 6.5(iii) and 6.6. -/
theorem w_bounds : 1/2 ≤ w ∧ w ≤ 1 := by
  have hlo := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at hlo
  have hhi := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold w
  constructor <;> linarith

/-- Symmetry required by the projection and spreading lemmas in Sections 6.4–6.5. -/
theorem W_symm (z : Fin n → ℂ) (i j : Fin n) : planarW z i j = planarW z j i := by
  simp [planarW, eq_comm, add_comm, mul_comm]
/-- The diagonal contribution of W vanishes in Sections 6.4–6.5. -/
theorem W_diag (z : Fin n → ℂ) (i : Fin n) : planarW z i i = 0 := by simp [planarW]

/-- Shared-node depth is symmetric in its two signed labels in Section 6.3. -/
theorem depth_symm {α : Type*} [Fintype α] [DecidableEq α] (X : α → ℂ) (g : Sample) (p q : α) :
    depth X g p q = depth X g q p := by
  simp only [depth, SignedForest.M, SignedForest.kernel_apply]
  apply Finset.sum_congr rfl
  intro A _
  rw [mul_comm (SignedForest.ind A p) (SignedForest.ind A q)]

/-- All depth contributions in Lemma 6.5 are nonnegative. -/
theorem depth_nonneg {α : Type*} [Fintype α] [DecidableEq α] (X : α → ℂ) (g : Sample) (p q : α) :
    0 ≤ depth X g p q := by
  rw [depth,SignedForest.M,SignedForest.kernel_apply]
  apply Finset.sum_nonneg
  intro A hA
  apply mul_nonneg ((forest X ∅ g).weight_pos A hA).le
  simp only [SignedForest.ind]
  split_ifs <;> norm_num

/-- The unsigned forest kernel equals the realized shared depth of Section 6.3. -/
theorem M_eq_depth (z : Fin n → ℂ) (g : Sample) (p q) :
    (Fst z g).M p q = depth (signedPoint z) g p q := rfl

/-- A point and its own antipode cannot share a Whitney root in Section 6.4. -/
theorem antipode_roots {g : Sample} {x : ℂ} (hx : x ≠ 0) : root g x ≠ root g (-x) := by
  intro he
  obtain ⟨k,ha,hl⟩ := (root_eq_iff hx (neg_ne_zero.mpr hx)).mp he
  exact no_antipodes ha hl

/-- The opposite-sign entry bound in a single root from Lemma 6.5(i). -/
private theorem opposite_dom {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hX : Function.Injective (signedPoint z)) {g : Sample} (hg : Valid g) (i j : Fin n)
    (hr : root g (z i) = root g (-z j)) :
    depth (signedPoint z) g (i,true) (j,false) ≤ planarW z i j := by
  have hij : i ≠ j := by rintro rfl; exact antipode_roots (hz _) hr
  exact (opposite_depth hz hX hg hij hr).2

/-- For Section 6.4, Lemma 6.5(i) supplies the opposite-sign hypothesis of Lemma 3.6. -/
theorem projection_dom {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hX : Function.Injective (signedPoint z)) {g : Sample} (hg : Valid g)
    (p q : Fin n × Bool) (hc : (Fst z g).Common p q)
    (hs : ¬(p ∈ (Fst z g).positive ↔ q ∈ (Fst z g).positive)) :
    (Fst z g).C p q ≤ planarW z p.1 q.1 := by
  rw [SignedForest.C_apply,if_neg hs,M_eq_depth]
  have hr := common_root (signed_nonzero hz) hc
  obtain ⟨i,e⟩ := p
  obtain ⟨j,f⟩ := q
  change ¬((i,e) ∈ positives n ↔ (j,f) ∈ positives n) at hs
  cases e <;> cases f <;> simp [positives] at hs
  · rw [depth_symm,W_symm]
    exact opposite_dom hz hX hg j i hr.symm
  · exact opposite_dom hz hX hg i j hr

/-- Lemma 6.6 bounds the same-sign projection error by the root occupancy times c₀. -/
theorem H_le {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) (g : Sample) :
    (Fst z g).H Prod.fst (planarW z) ≤ c₀ * S z g := by
  simp only [SignedForest.H,S,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  by_cases hc : (Fst z g).Common p q ∧ (p ∈ (Fst z g).positive ↔ q ∈ (Fst z g).positive)
  · rw [if_pos hc,if_pos (common_root (signed_nonzero hz) hc.1),mul_one]
    apply max_le _ c₀_bounds.1
    obtain ⟨i,e⟩ := p
    obtain ⟨j,f⟩ := q
    by_cases hij : i = j
    · subst j; exact (W_diag _ _).le.trans c₀_bounds.1
    have hr := common_root (signed_nonzero hz) hc.1
    have he := hc.2
    change ((i,e) ∈ positives n ↔ (j,f) ∈ positives n) at he
    cases e <;> cases f <;> simp [positives] at he
    · exact same_sign hz hd hij (Or.inr hr)
    · exact same_sign hz hd hij (Or.inl hr)
  · rw [if_neg hc]
    split <;> simp [c₀_bounds.1]

/-- The two projection bounds from Lemmas 3.5–3.6 at multiplicity two, before averaging. -/
theorem sample_projection {z : Fin n → ℂ} (hn : 2 ≤ n) (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) {g : Sample} (hg : Valid g) :
    N z g ≤ D z g / 2 + (15/2) * matchingMax (fun i j => |planarW z i j|) ∧
    B z g ≤ 8*zValue (planarW z) + D z g/2 + 2*c₀*S z g := by
  let f := Fst z g
  have hf (i : Fin n) : (Finset.univ.filter fun p : Fin n × Bool => p.1 = i).card ≤ 2 := by
    have he : (Finset.univ.filter fun p : Fin n × Bool => p.1 = i) =
        {(i,true),(i,false)} := by ext ⟨j,e⟩; cases e <;> simp
    simp [he]
  obtain ⟨h₁,h₂⟩ := f.projection hn Prod.fst 2 (by decide) hf _ (W_symm z) (W_diag z)
    (projection_dom hz (signedPoint_injective hz hd) hg)
  have hfilter : f.nodes.filter (fun A => 2 ≤ A.card) = f.nodes :=
    Finset.filter_eq_self.mpr fun A hA => node_card hA
  rw [hfilter] at h₁
  constructor
  · change f.Q.trace ≤ SignedForest.mass f.Q / 2 + _
    rw [f.trace_Q, f.mass_Q]
    linarith
  · change SignedForest.mass f.C ≤ 8*zValue (planarW z) + SignedForest.mass f.Q/2 + _
    have hh : f.H Prod.fst (planarW z) ≤ c₀ * S z g := H_le hz hd g
    linarith

/-- The sum of oriented depths is half the ordered opposite-sign mass in Section 6.5. -/
theorem opposite_sum (z : Fin n → ℂ) (g : Sample) :
    ∑ i, ∑ j, depth (signedPoint z) g (i,true) (j,false) = B z g/2 := by
  have h (i j : Fin n) : (Fst z g).C (i,false) (j,true) = depth (signedPoint z) g (j,true) (i,false) := by
    rw [SignedForest.C_apply, M_eq_depth,depth_symm]
    simp [forest,positives]
  have hp (i j : Fin n) : (Fst z g).C (i,true) (j,false) = depth (signedPoint z) g (i,true) (j,false) := by
    rw [SignedForest.C_apply, if_neg (by simp [forest,positives]),M_eq_depth]
  have hs (i j : Fin n) (e : Bool) : (Fst z g).C (i,e) (j,e) = 0 := by
    rw [SignedForest.C_apply]; simp [forest,positives]
  unfold B SignedForest.mass
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,h,hp,hs,Finset.sum_add_distrib,Finset.sum_const_zero,zero_add,add_zero]
  rw [Finset.sum_comm (f := fun i j => depth (signedPoint z) g (j,true) (i,false))]
  ring

/-- The root occupancy inequality in Lemma 6.6, with a separate allowance for each diagonal pair. -/
theorem root_occupancy {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hX : Function.Injective (signedPoint z)) {g : Sample} (hg : Valid g) :
    w*S z g ≤ D z g + 2*B z g + 2*w*n := by
  let f := Fst z g
  let X := signedPoint z
  have pair (p q : Fin n × Bool) :
      w*(if root g (X p) = root g (X q) then 1 else 0) ≤
        f.M p q + (if p=q then w else 0) := by
    change _ ≤ depth X g p q + _
    by_cases he : p = q
    · subst q; simpa using (depth_nonneg X g p p)
    rw [if_neg he,add_zero]
    by_cases hr : root g (X p) = root g (X q)
    · rw [if_pos hr,depth_levels _ _ he]
      apply mul_le_mul_of_nonneg_left _ w_pos.le
      obtain ⟨k,ha,hl⟩ := (root_eq_iff (signed_nonzero hz _) (signed_nonzero hz _)).mp hr
      have hk := in_window hX hg he ha hl
      have hh : Admissible g k (X p) ∧ lab g k (X p) = lab g k (X q) := ⟨ha,hl⟩
      exact (by simpa only [if_pos hh] using
        (Finset.single_le_sum (f := fun l => if Admissible g l (X p) ∧ lab g l (X p) = lab g l (X q)
          then (1:ℝ) else 0) (fun l _ => by split <;> norm_num) hk))
    · simpa [hr] using (depth_nonneg X g p q)
  have sums := Finset.sum_le_sum (s := Finset.univ) fun p _ => Finset.sum_le_sum (s := Finset.univ) fun q _ => pair p q
  have m (p q : Fin n × Bool) : f.M p q = f.Q p q + 2*f.C p q := by
    rw [SignedForest.Q_apply,SignedForest.C_apply]
    unfold SignedForest.sign
    split_ifs <;> simp_all <;> ring
  simp only [m,Finset.sum_add_distrib,← Finset.mul_sum] at sums
  change w*(∑ p, ∑ q, if root g (X p) = root g (X q) then (1:ℝ) else 0) ≤ _
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at sums
  unfold D B SignedForest.mass
  linarith

end
end AngularRank.Whitney
