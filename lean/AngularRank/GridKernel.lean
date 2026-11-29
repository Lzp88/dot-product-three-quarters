import AngularRank.GridOccupied
import AngularRank.AssemblyDefs
import AngularRank.Basic

/-! # Lemma 6.2. The correction matrix at an infinite place -/

namespace AngularRank.Grid

open Matrix Real Filter
open scoped Topology
noncomputable section

variable {n : ℕ}

/-- Section 6.2, the configuration of signed points, indexed by the original index and a sign. -/
def signedPoint (z : Fin n → ℂ) (p : Fin n × Bool) : ℂ :=
  if p.2 then z p.1 else -z p.1

/-- Distinctness of the signed points from the hypotheses of Theorem 4.2. -/
theorem signedPoint_injective {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) : Function.Injective (signedPoint z) := by
  intro ⟨i, a⟩ ⟨j, b⟩ h
  by_cases hij : i = j
  · subst j
    cases a <;> cases b <;> simp_all [signedPoint, neg_eq_self, eq_comm (a := z i) (b := -z i)]
  · obtain ⟨hne, hopp⟩ := hd i j hij
    cases a <;> cases b <;> simp_all [signedPoint, neg_eq_iff_eq_neg]

private def inc (A : Finset (Fin n × Bool)) (p : Fin n × Bool) : ℝ := if p ∈ A then 1 else 0

/-- Lemma 6.2(b), factoring common membership into the two point indicators. -/
private theorem together_mul (A : Finset (Fin n × Bool)) (p q : Fin n × Bool) :
    together A p q = inc A p * inc A q := by
  by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> simp [together, inc, hp, hq]

/-- Section 6.2, the signed incidence vector of a cell. -/
def chi (A : Finset (Fin n × Bool)) (i : Fin n) := inc A (i, true) - inc A (i, false)

/-- Section 6.2, the unsigned incidence vector of a cell. -/
def psi (A : Finset (Fin n × Bool)) (i : Fin n) := inc A (i, true) + inc A (i, false)

private def outerSum (m : Finset (Fin n × Bool) → ℝ) (v : Finset (Fin n × Bool) → Fin n → ℝ) : Mat n :=
  ∑ A, m A • vecMulVec (v A) (v A)

/-- Display `Qdef`, entrywise expansion of a sum of weighted outer products. -/
private theorem outerSum_apply (m : Finset (Fin n × Bool) → ℝ) (v : Finset (Fin n × Bool) → Fin n → ℝ)
    (i j : Fin n) : outerSum m v i j = ∑ A, m A * (v A i * v A j) := by
  simp [outerSum, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]

/-- Lemma 6.2(a,c), nonnegative sums of real rank-one squares are positive semidefinite. -/
private theorem outerSum_psd {m : Finset (Fin n × Bool) → ℝ} (hm : ∀ A, 0 ≤ m A)
    (v : Finset (Fin n × Bool) → Fin n → ℝ) : (outerSum m v).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro A _
  apply Matrix.PosSemidef.smul _ (hm A)
  simpa using Matrix.posSemidef_vecMulVec_self_star (v A)

/-- The integrated occupied-cell outer products of Section 6.2, omitting the full class. -/
def gram (z : Fin n → ℂ) (v : Finset (Fin n × Bool) → Fin n → ℝ) : Mat n :=
  outerSum (mass (signedPoint z)) v

/-- Display `Qdef` of Section 6.2. The weights include integration against `ds/s`. -/
def correction (z : Fin n → ℂ) : Mat n := 1 + (1 / 2 : ℝ) • gram z chi

/-- Lemma 6.2(a), positivity of the integrated occupied-cell Gram matrix. -/
private theorem gram_psd (z : Fin n → ℂ) (v : Finset (Fin n × Bool) → Fin n → ℝ) :
    (gram z v).PosSemidef := outerSum_psd (mass_nonneg _) v

/-- Lemma 6.2(b), an entry of the Gram matrix is the weighted sum of products of incidences. -/
private theorem gram_apply (z : Fin n → ℂ) (v : Finset (Fin n × Bool) → Fin n → ℝ) (i j : Fin n) :
    gram z v i j = ∑ A, mass (signedPoint z) A * (v A i * v A j) := outerSum_apply ..

/-- Lemma 6.2(a), the correction dominates the identity, is positive semidefinite,
and its entry sum `E` is at least `n`. -/
theorem correction_positive (z : Fin n → ℂ) :
    (correction z - 1).PosSemidef ∧ (correction z).PosSemidef ∧ (n : ℝ) ≤ total (correction z) := by
  have h := (gram_psd z chi).smul (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have h₁ : (correction z - 1).PosSemidef := by simpa [correction] using h
  refine ⟨h₁, Matrix.PosSemidef.one.add h, ?_⟩
  have ht := total_nonneg h₁
  simpa [total, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply] using ht

private def common (z : Fin n → ℂ) (p q : Fin n × Bool) :=
  ∑ A, mass (signedPoint z) A * together A p q

/-- Lemma 6.2(b), the integrated common-cell count difference is a logarithm of distances. -/
private theorem common_diff {z : Fin n → ℂ} (hz : Function.Injective (signedPoint z))
    {p q a b : Fin n × Bool} (hp : p ≠ q) (ha : a ≠ b) :
    common z p q - common z a b =
      log (‖signedPoint z a - signedPoint z b‖ / ‖signedPoint z p - signedPoint z q‖) := by
  rw [← mass_pair_diff _ hz hp ha]
  simp [common, mul_sub, Finset.sum_sub_distrib]

/-- Lemma 6.2(b), the four terms from expanding the two signed incidences. -/
private theorem signed_gram_apply (z : Fin n → ℂ) (i j : Fin n) :
    gram z chi i j =
      (common z (i, true) (j, true) - common z (i, true) (j, false)) +
      (common z (i, false) (j, false) - common z (i, false) (j, true)) := by
  simp only [gram_apply, chi, common, together_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  ring

/-- Lemma 6.2(b), the exact off-diagonal logarithm for the matrix of display `Qdef`. -/
theorem correction_offdiag {z : Fin n → ℂ} (hz : Function.Injective (signedPoint z))
    {i j : Fin n} (hij : i ≠ j) :
    correction z i j = log (‖z i + z j‖ / ‖z i - z j‖) := by
  have h₁ := common_diff hz (p := (i, true)) (q := (j, true)) (a := (i, true)) (b := (j, false))
    (by simp [hij]) (by simp)
  have h₂ := common_diff hz (p := (i, false)) (q := (j, false)) (a := (i, false)) (b := (j, true))
    (by simp [hij]) (by simp)
  rw [correction, Matrix.add_apply, Matrix.one_apply, if_neg hij, zero_add, Matrix.smul_apply,
    smul_eq_mul, signed_gram_apply, h₁, h₂]
  simp only [signedPoint, Bool.false_eq_true, if_false, if_true, sub_neg_eq_add,
    show ‖ - z i + z j‖ = ‖z i - z j‖ by rw [show -z i + z j = -(z i - z j) by abel, norm_neg],
    show -z i - z j = -(z i + z j) by abel, norm_neg]
  ring

/-- Display `W-all` in Section 6, including the diagonal. -/
theorem planarW_all {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) (i j : Fin n) :
    2 * planarW z i j = -2 * log ‖z i + z j‖ + log (2 * ‖z i‖) + log (2 * ‖z j‖) := by
  by_cases h : i = j
  · subst j
    simp [planarW, ← two_mul]
    ring
  · have ha : z i + z j ≠ 0 := fun e => (hd i j h).2 (eq_neg_of_add_eq_zero_left e)
    have hp : 0 < ‖z i‖ * ‖z j‖ := mul_pos (norm_pos_iff.mpr (hz i)) (norm_pos_iff.mpr (hz j))
    rw [planarW, if_neg h, log_div (by positivity) (norm_ne_zero_iff.mpr ha),
      log_mul (by norm_num) (Real.sqrt_pos.mpr hp).ne', log_sqrt hp.le,
      log_mul (norm_ne_zero_iff.mpr (hz i)) (norm_ne_zero_iff.mpr (hz j)),
      log_mul (by norm_num) (norm_ne_zero_iff.mpr (hz i)),
      log_mul (by norm_num) (norm_ne_zero_iff.mpr (hz j))]
    ring

/-- The radial term `K` in Section 6, display `split`. -/
def radialGap (z : Fin n → ℂ) (i j : Fin n) := |log ‖z i‖ - log ‖z j‖| / 2

/-- The nonnegative term `Y` in Section 6, display `split`. -/
def planarY (z : Fin n → ℂ) (i j : Fin n) := log (2 * max ‖z i‖ ‖z j‖ / ‖z i + z j‖)

/-- Display `split` preceding Section 6.1 and its bound on the negative part of `W`. -/
theorem planar_split {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) {i j : Fin n} (hij : i ≠ j) :
    0 ≤ planarY z i j ∧ planarW z i j = planarY z i j - radialGap z i j ∧
      max (-planarW z i j) 0 ≤ radialGap z i j := by
  have hi := norm_pos_iff.mpr (hz i)
  have hj := norm_pos_iff.mpr (hz j)
  have hp : 0 < ‖z i + z j‖ :=
    norm_pos_iff.mpr fun h => (hd i j hij).2 (eq_neg_of_add_eq_zero_left h)
  have hY : 0 ≤ planarY z i j := by
    apply log_nonneg ((one_le_div hp).mpr _)
    linarith [norm_add_le (z i) (z j), le_max_left ‖z i‖ ‖z j‖, le_max_right ‖z i‖ ‖z j‖]
  have hW := planarW_all hz hd i j
  rw [log_mul (by norm_num) hi.ne', log_mul (by norm_num) hj.ne'] at hW
  have he : planarW z i j = planarY z i j - radialGap z i j := by
    unfold planarY radialGap
    rcases le_total ‖z i‖ ‖z j‖ with h | h
    · rw [max_eq_right h, log_div (by positivity) hp.ne', log_mul (by norm_num) hj.ne',
        abs_of_nonpos (sub_nonpos.mpr (log_le_log hi h))]
      linarith
    · rw [max_eq_left h, log_div (by positivity) hp.ne', log_mul (by norm_num) hi.ne',
        abs_of_nonneg (sub_nonneg.mpr (log_le_log hj h))]
      linarith
  exact ⟨hY, he, max_le (by linarith) (div_nonneg (abs_nonneg _) (by norm_num))⟩

/-- The truncated matrices `Q_S` and `P_S` of Lemma 6.2(c), with `v = chi` and `v = psi`. -/
def truncGram (z : Fin n → ℂ) (v : Finset (Fin n × Bool) → Fin n → ℝ) (S : ℝ) : Mat n :=
  outerSum (fun A => truncMass (signedPoint z) A S) v

/-- Lemma 6.2(c), entrywise convergence of the truncated signed sum to twice the correction
above the identity. The full occupied class has identically zero signed vector. -/
theorem truncGram_limit {z : Fin n → ℂ} (hz : Function.Injective (signedPoint z)) (i j : Fin n) :
    Tendsto (fun S => truncGram z chi S i j) atTop (𝓝 (gram z chi i j)) := by
  simp only [truncGram, gram, outerSum_apply]
  apply tendsto_finsetSum
  intro A _
  by_cases h : A = Finset.univ
  · simp [h, chi, inc]
  · exact (truncMass_limit _ hz h).mul_const _

/-- The exact entrywise identity for `P_S-Q_S` in the proof of Lemma 6.2(c). -/
theorem truncated_kernel {z : Fin n → ℂ} (hz : Function.Injective (signedPoint z))
    {S : ℝ} (hS : 0 ≤ S) (i j : Fin n) :
    truncGram z psi S i j - truncGram z chi S i j =
      4 * ∫ s in (0 : ℝ)..S, F (‖z i + z j‖ / s) / s := by
  let X := signedPoint z
  have h₁ := truncMass_pair X hz (p := (i, true)) (q := (j, false)) (by simp) hS
  have h₂ := truncMass_pair X hz (p := (i, false)) (q := (j, true)) (by simp) hS
  simp only [X, signedPoint, Bool.false_eq_true, if_false, if_true, sub_neg_eq_add,
    show -z i - z j = -(z i + z j) by abel, norm_neg] at h₁ h₂
  calc
    _ = 2 * ((∑ A, truncMass X A S * together A (i, true) (j, false)) +
        ∑ A, truncMass X A S * together A (i, false) (j, true)) := by
      simp only [truncGram, outerSum_apply, psi, chi, together_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      dsimp [X]
      ring
    _ = _ := by rw [h₁, h₂]; ring

/-- Lemma 6.2(c), row and column constants vanish in a zero-sum quadratic form. -/
private theorem quad_separable (v a : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j, v i * v j * (a i + a j)) = 0 := by
  have h (i j : Fin n) : v i * v j * (a i + a j) =
      (v i * a i) * v j + v i * (v j * a j) := by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hv, mul_zero, zero_mul]
  simp

/-- Lemma 6.2(c), conditional positivity in the form used by the certificate. -/
theorem correction_conditional {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    0 ≤ quad (planarW z) v + quad (correction z) v / 2 := by
  have hX := signedPoint_injective hz hd
  let a (S : ℝ) (i : Fin n) := 2 * (log S + cF) - 2 * log (2 * ‖z i‖)
  have hentry (i j : Fin n) : Tendsto (fun S => truncGram z psi S i j - (a S i + a S j)) atTop
      (𝓝 (gram z chi i j + 4 * planarW z i j)) := by
    have hdij := norm_pos_iff.mpr (sub_ne_zero.mpr
      (hX.ne (show (i, true) ≠ (j, false) by simp)))
    change 0 < ‖z i - -z j‖ at hdij
    rw [sub_neg_eq_add] at hdij
    have ht := ((truncGram_limit hX i j).add ((trunc_limit hdij).const_mul 4)).add_const
      (2 * log (2 * ‖z i‖) + 2 * log (2 * ‖z j‖) - 4 * cF)
    convert ht.congr' (f₂ := fun S => truncGram z psi S i j - (a S i + a S j)) ?_ using 2
    · linarith [planarW_all hz hd i j]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
      dsimp [a]
      linarith [truncated_kernel hX hS i j]
  have ht := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (hentry i j).const_mul (v i * v j)
  have hlim : 0 ≤ ∑ i, ∑ j, v i * v j * (gram z chi i j + 4 * planarW z i j) :=
    ge_of_tendsto ht (.of_forall fun S => by
      simp only [mul_sub, Finset.sum_sub_distrib, quad_separable v (a S) hv, sub_zero]
      rw [← quad_eq_sum]
      exact quad_nonneg (outerSum_psd (fun A => truncMass_nonneg (signedPoint z) A S) psi) v)
  have hform : 0 ≤ quad (gram z chi) v + 4 * quad (planarW z) v := by
    have hij (i j : Fin n) : v i * v j * (gram z chi i j + 4 * planarW z i j) =
        v i * v j * gram z chi i j + 4 * (v i * v j * planarW z i j) := by ring
    simpa only [quad_eq_sum, hij, Finset.sum_add_distrib, ← Finset.mul_sum] using hlim
  have hQ : quad (correction z) v = quad 1 v + (1 / 2 : ℝ) * quad (gram z chi) v := by
    simp only [correction, quad_eq_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith [quad_nonneg (Q := 1) Matrix.PosSemidef.one v]

/-- Lemma 6.2(a–c) together for the specific matrix in display `Qdef`, under the
configuration hypotheses of the frozen Theorem 4.2. -/
theorem kernel_identities {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) :
    (correction z - 1).PosSemidef ∧ (correction z).PosSemidef ∧
      (n : ℝ) ≤ total (correction z) ∧
      (∀ i j, i ≠ j → correction z i j = log (‖z i + z j‖ / ‖z i - z j‖)) ∧
      ∀ v : Fin n → ℝ, (∑ i, v i) = 0 → 0 ≤ quad (planarW z) v + quad (correction z) v / 2 := by
  obtain ⟨hI, hQ, hE⟩ := correction_positive z
  exact ⟨hI, hQ, hE, fun _ _ hij => correction_offdiag (signedPoint_injective hz hd) hij,
    correction_conditional hz hd⟩

/-- Section 6.2, the truncated common-cell count for a pair at distance `r`. -/
def truncatedCount (r S : ℝ) := ∫ s in (0 : ℝ)..S, F (r / s) / s

/-- The comparison remark at the end of Section 6.2: the limits of the centered common-cell
counts are precisely the entries of `W` and the off-diagonal entries of `Q`. -/
theorem truncated_comparison {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun S => truncatedCount ‖z i + z j‖ S -
      (truncatedCount (2 * ‖z i‖) S + truncatedCount (2 * ‖z j‖) S) / 2) atTop (𝓝 (planarW z i j)) ∧
    Tendsto (fun S => truncatedCount ‖z i - z j‖ S - truncatedCount ‖z i + z j‖ S)
      atTop (𝓝 (correction z i j)) := by
  have hp : 0 < ‖z i + z j‖ :=
    norm_pos_iff.mpr fun h => (hd i j hij).2 (eq_neg_of_add_eq_zero_left h)
  have hm := norm_pos_iff.mpr (sub_ne_zero.mpr (hd i j hij).1)
  have h (r : ℝ) (hr : 0 < r) : Tendsto (fun S => truncatedCount r S - log S) atTop (𝓝 (cF - log r)) :=
    trunc_limit hr
  constructor
  · have ht := (h _ hp).sub (((h _ (mul_pos (by norm_num : (0 : ℝ) < 2) (norm_pos_iff.mpr (hz i)))).add
      (h _ (mul_pos (by norm_num : (0 : ℝ) < 2) (norm_pos_iff.mpr (hz j))))).div_const 2)
    convert ht using 2
    · ring
    · linarith [planarW_all hz hd i j]
  · rw [correction_offdiag (signedPoint_injective hz hd) hij, log_div hp.ne' hm.ne']
    convert (h _ hm).sub (h _ hp) using 2
    · ring
    · ring

end
end AngularRank.Grid
