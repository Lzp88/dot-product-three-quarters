import AngularRank.WhitneyDepth
import AngularRank.GridKernel

/-! # The samplewise comparisons in Lemma 6.5 -/

namespace AngularRank.Whitney
open Grid Real Set
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The positive signed labels in Section 6.3. -/
def positives (n : ℕ) : Finset (Fin n × Bool) := Finset.univ.filter fun p => p.2 = true

/-- The particular signed forest attached to the planar configuration and one outcome. -/
abbrev Fst (z : Fin n → ℂ) (g : Sample) := forest (signedPoint z) (positives n) g

/-- The same-sign error constant in Lemma 6.5(ii). -/
def c₀ : ℝ := -log (1 - a^2/2) / 2

/-- The additive constant of Lemma 6.5(iii). -/
def c₁ : ℝ := log (2/b) + 5*w

/-- Each signed label in Section 6.3 has a Whitney root away from the origin. -/
theorem signed_nonzero {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) (p : Fin n × Bool) :
    signedPoint z p ≠ 0 := by cases p with | mk i e => cases e <;> simp [signedPoint,hz]

/-- The depth formula and square diameter give the norm bound of Lemma 6.5(i). -/
private theorem depth_bound {α : Type*} [Fintype α] [DecidableEq α] {X : α → ℂ}
    (hX : Function.Injective X) {g : Sample} (hg : Valid g) {p q : α}
    (hpq : p ≠ q) (hn : ∀ p, X p ≠ 0) (hr : root g (X p) = root g (X q)) :
    0 < depth X g p q ∧ depth X g p q ≤
      log (2 * √(‖X p‖ * ‖X q‖) / ‖X p - X q‖) := by
  obtain ⟨l,hl,hd⟩ := depth_formula hX hg hpq (hn p) (hn q) hr
  let r := rootLevel g (X p)
  obtain ⟨t,ha,he⟩ := (root_eq_iff (hn _) (hn _)).mp hr
  have htop : lab g r (X p) = lab g r (X q) := nested_cells _ _ ((adm_iff (hn p)).mp ha) he
  have hlr := (side_mono g) (hl.2 htop)
  rw [hd]
  refine ⟨log_pos ((one_lt_div (side_pos g l)).mpr (by linarith [side_pos g r])),?_⟩
  have hs := diameter hl.1
  have hmin : s g r ≤ a * min ‖X p‖ ‖X q‖ := by
    rw [mul_min_of_nonneg _ _ a_pos.le]
    exact le_min ((root_spec g (hn p)).1 _ rfl) ((root_spec g (hn p)).1 _ htop.symm)
  have hmean : min ‖X p‖ ‖X q‖ ≤ √(‖X p‖ * ‖X q‖) := by
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_left ..) (min_le_right ..) (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  apply log_le_log (div_pos (mul_pos (by norm_num) (side_pos _ _)) (side_pos _ _))
  rw [div_le_div_iff₀ (side_pos _ _) (norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hpq)))]
  have h₁ := mul_le_mul hmin hs (norm_nonneg _) (mul_nonneg a_pos.le (le_min (norm_nonneg _) (norm_nonneg _)))
  have h₂ : a * √2 ≤ 1 := by unfold a; nlinarith [show √2 ≤ (2:ℝ) by norm_num]
  calc
    _ ≤ 2 * (a * √2) * (min ‖X p‖ ‖X q‖ * s g l) := by linarith [h₁]
    _ ≤ 2 * 1 * (min ‖X p‖ ‖X q‖ * s g l) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        (mul_nonneg (le_min (norm_nonneg _) (norm_nonneg _)) (side_pos _ _).le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hmean (side_pos g l).le]

/-- Lemma 6.5(i), the opposite-sign depth estimate for every realization of the grid. -/
theorem opposite_depth {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hX : Function.Injective (signedPoint z)) {g : Sample} (hg : Valid g) {i j : Fin n} (hij : i ≠ j)
    (hr : root g (z i) = root g (-z j)) :
    0 < depth (signedPoint z) g (i,true) (j,false) ∧
      depth (signedPoint z) g (i,true) (j,false) ≤ planarW z i j := by
  simpa only [signedPoint, Bool.false_eq_true, if_false, if_true, norm_neg, sub_neg_eq_add,
    planarW, if_neg hij] using depth_bound hX hg (p := (i,true)) (q := (j,false))
      (by simp) (signed_nonzero hz) hr

/-- The squared difference estimate used in the parallelogram argument of Lemma 6.5(ii). -/
private theorem same_sign_dist {g : Sample} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hr : root g x = root g y) :
    ‖x-y‖^2 ≤ 2*a^2*(‖x‖*‖y‖) := by
  obtain ⟨k,ha,he⟩ := (root_eq_iff hx hy).mp hr
  have h := diameter he
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, sq_sqrt (by norm_num)] at hsq
  have hr' := mul_le_mul (ha _ rfl) (ha _ he.symm) (side_pos _ _).le (mul_nonneg a_pos.le (norm_nonneg _))
  nlinarith

/-- Lemma 6.5(ii), the same-sign upper bound in either orientation of the signed pair. -/
theorem same_sign {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) {g : Sample} {i j : Fin n} (hij : i ≠ j)
    (hr : root g (z i) = root g (z j) ∨ root g (-z i) = root g (-z j)) :
    planarW z i j ≤ c₀ := by
  have hdist : ‖z i-z j‖^2 ≤ 2*a^2*(‖z i‖*‖z j‖) := by
    rcases hr with h | h
    · exact same_sign_dist (hz _) (hz _) h
    · simpa only [neg_sub_neg, norm_neg, norm_sub_rev (z j) (z i)] using
        same_sign_dist (neg_ne_zero.mpr (hz i)) (neg_ne_zero.mpr (hz j)) h
  have hp := norm_pos_iff.mpr (hz i)
  have hq := norm_pos_iff.mpr (hz j)
  have hs : 0 < ‖z i + z j‖ := norm_pos_iff.mpr fun he => (hd _ _ hij).2 (eq_neg_of_add_eq_zero_left he)
  have ha : 0 < 1 - a^2/2 := by norm_num [a]
  have hnorm : (1-a^2/2)*((2*‖z i‖)*(2*‖z j‖)) ≤ ‖z i + z j‖^2 := by
    have hpar : ‖z i+z j‖^2 + ‖z i-z j‖^2 = 2*‖z i‖^2+2*‖z j‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
      ring
    nlinarith [sq_nonneg (‖z i‖-‖z j‖)]
  have hl := log_le_log (mul_pos ha (by positivity)) hnorm
  rw [log_mul ha.ne' (by positivity), log_mul (by positivity) (by positivity), log_pow] at hl
  unfold c₀
  linarith [planarW_all hz hd i j]

end
end AngularRank.Whitney
