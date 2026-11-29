import AngularRank.WhitneyProjection

/-! # Packing Whitney cells of comparable radii in Section 6.4 -/

namespace AngularRank.Whitney
open Grid Real Set
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- A packing constant for display `near`. It counts square labels at one dyadic scale
in an annulus of log-radius width `2κ`. -/
def boxBound (κ : ℝ) : ℤ := ⌈2 * exp κ * exp κ / b⌉ + 3

/-- The finite square of integer labels used to count possible roots in the packing step of Lemma 6.6. -/
def boxLabels (κ : ℝ) := (Finset.Icc (-boxBound κ) (boxBound κ)) ×ˢ
  (Finset.Icc (-boxBound κ) (boxBound κ))

/-- The geometric packing factor in Lemma 6.6 for an interval of log-radii of prescribed width. -/
def nearConstant (κ : ℝ) : ℝ := 2 * (boxLabels κ).card

/-- The ordered index-pair count on the left of display `near`. -/
def nearCount (z : Fin n → ℂ) (κ : ℝ) : ℝ :=
  ∑ i, ∑ j, if |log ‖z i‖ - log ‖z j‖| ≤ κ then 1 else 0

/-- The fixed-scale square used to pack all indices within log-distance `κ` of `x`. -/
def packingLevel (g : Sample) (κ : ℝ) (x : ℂ) := below g (b*‖x‖ / exp κ)

/-- Log-distance at most κ implies the multiplicative radius bounds in the packing step of Lemma 6.6. -/
private theorem near_radii {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {κ : ℝ}
    (h : |log ‖x‖ - log ‖y‖| ≤ κ) :
    ‖x‖ / exp κ ≤ ‖y‖ ∧ ‖y‖ ≤ exp κ * ‖x‖ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hr := exp_le_exp.mpr (show log ‖x‖ ≤ log ‖y‖ + κ by linarith)
  have hs := exp_le_exp.mpr (show log ‖y‖ ≤ κ + log ‖x‖ by linarith)
  rw [exp_add, exp_log (norm_pos_iff.mpr hx), exp_log (norm_pos_iff.mpr hy)] at hr hs
  exact ⟨(div_le_iff₀ (exp_pos _)).mpr hr,hs⟩

/-- Each comparable-radius point lies in an admissible cell at the common packing level in Lemma 6.6. -/
private theorem packing_adm {g : Sample} {κ : ℝ} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : |log ‖x‖ - log ‖y‖| ≤ κ) : Admissible g (packingLevel g κ x) y := by
  apply (adm_iff hy).mpr
  by_contra! hl
  have hbig := (side_mono g) hl.le
  apply (not_lt_of_ge hbig)
  apply lt_of_le_of_lt _ (root_bounds g hy).1
  have he := (below_bounds g (div_pos (mul_pos b_pos (norm_pos_iff.mpr hx)) (exp_pos κ))).1
  apply le_trans he
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (near_radii hx hy h).1 b_pos.le)

/-- The two coordinate bounds put each comparable-radius point in the finite square of labels in Lemma 6.6. -/
private theorem packing_label {g : Sample} {x y : ℂ} {κ : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : |log ‖x‖ - log ‖y‖| ≤ κ) :
    lab g (packingLevel g κ x) y ∈ boxLabels κ := by
  let k := packingLevel g κ x
  have hr := (near_radii hx hy h).2
  have hs : b*‖x‖ / exp κ < 2*s g k := (below_bounds g (div_pos (mul_pos b_pos (norm_pos_iff.mpr hx)) (exp_pos κ))).2
  have hh : ‖y‖ / s g k ≤ 2 * exp κ * exp κ / b := by
    rw [div_le_div_iff₀ (side_pos _ _) b_pos]
    have ht := (div_lt_iff₀ (exp_pos _)).mp hs
    nlinarith [mul_le_mul_of_nonneg_right hr b_pos.le, mul_lt_mul_of_pos_right ht (exp_pos κ)]
  have coord {t u : ℝ} (ht : |t| ≤ ‖y‖) (hu : u ∈ Ioc 0 1) :
      cell (s g k) u t ∈ Finset.Icc (-boxBound κ) (boxBound κ) := by
    have hceil := Int.le_ceil (2 * exp κ * exp κ / b)
    have hnorm : |t / s g k| ≤ ((⌈2 * exp κ * exp κ / b⌉ : ℤ):ℝ) := by
      rw [abs_div,abs_of_pos (side_pos _ _)]
      exact (div_le_div_of_nonneg_right ht (side_pos _ _).le).trans (hh.trans hceil)
    obtain ⟨hlo,hhi⟩ := abs_le.mp hnorm
    have h₁ := Int.floor_le (t / s g k - u)
    have h₂ := Int.lt_floor_add_one (t / s g k - u)
    rw [Finset.mem_Icc]; unfold cell boxBound
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith [hu.1,hu.2]
  have hu (u : offsets) : shift u k ∈ Ioc 0 1 := by
    simpa only [shift,zero_add] using (AddCircle.equivIoc 1 0 (u.val k)).property
  rw [lab_axes,boxLabels,Finset.mem_product]
  have hre := Complex.abs_re_le_norm (rotation g * y)
  have him := Complex.abs_im_le_norm (rotation g * y)
  rw [norm_mul,norm_rotation,one_mul] at hre him
  exact ⟨coord hre (hu _),coord him (hu _)⟩

/-- Lemma 6.6, display `near`. Orient a near pair toward a root of at least as large
occupancy and pack the smaller roots using a common dyadic scale. -/
theorem near_pairs (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (g : Sample) (κ : ℝ) :
    nearCount z κ ≤ nearConstant κ * S z g := by
  let r (i : Fin n) := root g (z i)
  let group (i : Fin n) := Finset.univ.filter fun j => r j = r i
  let small (i : Fin n) := Finset.univ.filter fun j => |log ‖z i‖-log ‖z j‖| ≤ κ ∧
    (group j).card ≤ (group i).card
  have degree (i : Fin n) : (small i).card ≤ (boxLabels κ).card * (group i).card := by
    let label' (j : Fin n) := lab g (packingLevel g κ (z i)) (z j)
    have maps : MapsTo label' (small i) (boxLabels κ) :=
      fun j hj => packing_label (hz i) (hz j) (Finset.mem_filter.mp hj).2.1
    rw [Finset.card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _u ∈ boxLabels κ, (group i).card := by
        apply Finset.sum_le_sum
        intro u _
        let T := (small i).filter fun j => label' j = u
        change T.card ≤ _
        by_cases ht : T.Nonempty
        · obtain ⟨j,hj⟩ := ht
          have hj' := (Finset.mem_filter.mp ((Finset.mem_filter.mp hj).1)).2
          refine le_trans (Finset.card_le_card (t := group j) ?_) hj'.2
          intro l hl
          have hl' := (Finset.mem_filter.mp ((Finset.mem_filter.mp hl).1)).2
          apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply (root_eq_iff (hz _) (hz _)).mpr
          exact ⟨_,packing_adm (hz i) (hz l) hl'.1,
            (Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hj).2.symm⟩
        · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
      _ = _ := by simp
  let hit (i j : Fin n) : ℝ := if j ∈ small i then 1 else 0
  have split_pair (i j : Fin n) :
      (if |log ‖z i‖-log ‖z j‖| ≤ κ then (1:ℝ) else 0) ≤ hit i j + hit j i := by
    rcases le_total (group i).card (group j).card with h | h <;>
      by_cases hh : |log ‖z i‖-log ‖z j‖| ≤ κ <;>
      simp [hit,small,h,hh,abs_sub_comm (log ‖z j‖) (log ‖z i‖)] <;> split <;> norm_num
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ)
    fun j _ => split_pair i j
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => hit j i)] at hs
  have hhit (i : Fin n) : ∑ j, hit i j = (small i).card := by simp [hit]
  simp_rw [hhit] at hs
  have hS : (∑ i, ((group i).card : ℝ)) ≤ S z g := by
    unfold S
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
    have he (i : Fin n) : ((group i).card : ℝ) = ∑ j, if root g (z i) = root g (z j) then 1 else 0 := by
      simp [group,r,eq_comm,Finset.sum_boole]
    simp_rw [he]
    simp only [signedPoint,if_true,Bool.false_eq_true,if_false]
    have nn (x y : Fin n → ℂ) : 0 ≤ ∑ i, ∑ j, (if root g (x i) = root g (y j) then (1:ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
    linarith [nn z (fun i => -z i),nn (fun i => -z i) z,nn (fun i => -z i) (fun i => -z i)]
  have hdeg : (∑ i, ((small i).card : ℝ)) ≤ (boxLabels κ).card * ∑ i, ((group i).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by exact_mod_cast degree i
  unfold nearConstant
  change (∑ i, ∑ j, _) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (boxLabels κ).card)]

end
end AngularRank.Whitney
