import AngularRank.Basic
import AngularRank.Maximal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The basic, quadratic and joint bounds of Proposition 3.4

For display (6), `trace_pos`, `total_le_trace`, and `sum_abs_le_two_trace`
bound the correction matrix. `F_nonneg` and `total_F_le_trace` bound the
signed weighted sum, and `finrank_le` gives the subsequent row-span bound.
For (7), `hquad_mem` and `hquad_L1` put the quadratic tests in the row span
and bound their norm. `quadratic_budget` applies Lemma 3.1 to these tests.
For (8), `J_nonneg` and `D_nonneg` give the signs of the two budget terms,
and `joint_budget` sums the joint inequalities of Definition 3.2.
-/

namespace AngularRank.Budgets

open scoped BigOperators

noncomputable section

variable {m n : ℕ} {μ δ : Fin m → ℝ} {W Q : Fin m → Mat n} {θ C₁ C₂ ρ g b : ℝ}

local notation "Qsum" => weightedSum μ Q
local notation "F" => -(weightedSum μ W)
local notation "T" => Matrix.trace (weightedSum μ Q)
local notation "V" => Submodule.span ℝ (Set.range (Matrix.row (placeTable W)))
local notation "Z" => (∑ l, μ l * zValue (W l))
local notation "J" => ((n : ℝ) * ∑ l, μ l * matchingMax (fun i j => max (-(W l i j)) 0))
local notation "D" => (∑ l, μ l * δ l)

variable (hn : 2 ≤ n) (hμ : ∀ l, 0 < μ l) (hdiag : ∀ l i, W l i i = 0)
  (hC₂ : 1 ≤ C₂) (hcert : ∀ l, Certificate (W l) (Q l) (δ l) θ C₁ C₂)
  (hg : 0 < g) (hb : 0 ≤ b ∧ b ≤ 1) (hgap : ∀ i j, i ≠ j → weightedSum μ Q i j ≤ -g)
  (hF : ∀ i j, i ≠ j → 0 ≤ -(weightedSum μ W i j) ∧ -(weightedSum μ W i j) ≤ b * g)
  (hρ : 1 ≤ ρ) (hrank : ((placeTable W).rank : ℝ) ≤ ρ)
  (hAuerbach : HasAuerbachBasis μ (Submodule.span ℝ (Set.range (placeTable W).row)))

/-! ## Display (6) -/

private def offDiag (A : Mat n) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, A i j

private theorem total_split (A : Mat n) : total A = A.trace + offDiag A := by
  rw [total, Matrix.trace, offDiag, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ (A i) (Finset.mem_univ i)).symm

private theorem offDiag_mono {A B : Mat n} (h : ∀ i j, i ≠ j → A i j ≤ B i j) :
    offDiag A ≤ offDiag B :=
  Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j hj => h i j (Finset.ne_of_mem_erase hj).symm

private theorem offDiag_neg (A : Mat n) : offDiag (-A) = -offDiag A := by
  simp [offDiag, Finset.sum_neg_distrib]

include hμ hcert in
private theorem Qsum_psd : Matrix.PosSemidef Qsum :=
  weightedSum_posSemidef (fun l => (hμ l).le) fun l => (hcert l).psd

include hn hμ hcert hg hgap in
theorem trace_pos : 0 < T := by
  have hoff : offDiag Qsum ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (-g) := calc
    _ ≤ offDiag (n := n) (fun _ _ => -g) := offDiag_mono hgap
    _ = _ := by simp [offDiag, Finset.card_erase_of_mem, mul_assoc]
  have hn₁ : 0 < n - 1 := by omega
  have hn₀ : 0 < n := by omega
  have hcount : 0 < (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by positivity
  have htotal := total_nonneg (Qsum_psd hμ hcert)
  rw [total_split] at htotal
  linarith only [htotal, hoff, mul_neg_of_pos_of_neg hcount (neg_neg_of_pos hg)]

include hg hgap in
theorem total_le_trace : total Qsum ≤ T := by
  rw [total_split]
  apply add_le_of_nonpos_right
  exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj =>
    (hgap i j (Finset.ne_of_mem_erase hj).symm).trans (neg_nonpos.mpr hg.le)

include hμ hcert hg hgap in
theorem sum_abs_le_two_trace : (∑ i, ∑ j, |Qsum i j|) ≤ 2 * T := by
  let A : Mat n := fun i j => |Qsum i j|
  have hpsd := Qsum_psd hμ hcert
  have hdiagA : A.trace = T :=
    Finset.sum_congr rfl fun i _ => abs_of_nonneg (diag_nonneg hpsd i)
  have hoff : offDiag A ≤ -offDiag Qsum := by
    rw [← offDiag_neg]
    apply offDiag_mono
    intro i j hij
    exact (abs_of_nonpos ((hgap i j hij).trans (neg_nonpos.mpr hg.le))).le
  change total A ≤ _
  rw [total_split, hdiagA]
  have htotal := total_nonneg hpsd
  rw [total_split] at htotal
  linarith

include hdiag hF in
theorem F_nonneg (i j : Fin n) : 0 ≤ F i j := by
  by_cases hij : i = j
  · subst j
    simp [weightedSum_apply, hdiag]
  · exact (hF i j hij).1

include hμ hdiag hcert hg hb hgap hF in
theorem total_F_le_trace : total F ≤ T := by
  have hdiagF : Matrix.trace F = 0 := by simp [Matrix.trace, Matrix.diag, weightedSum_apply, hdiag]
  have hoff : offDiag F ≤ -offDiag Qsum := by
    rw [← offDiag_neg]
    apply offDiag_mono
    intro i j hij
    have hbg : b * g ≤ g := by simpa using mul_le_mul_of_nonneg_right hb.2 hg.le
    calc
      F i j ≤ g := ((hF i j hij).2).trans hbg
      _ ≤ (-Qsum) i j := by simpa only [Matrix.neg_apply, neg_neg] using neg_le_neg (hgap i j hij)
  have htotal := total_nonneg (Qsum_psd hμ hcert)
  rw [total_split] at htotal
  rw [total_split, hdiagF, zero_add]
  linarith

include hrank in
theorem finrank_le : (Module.finrank ℝ V : ℝ) ≤ ρ := by
  simpa only [finrank_rowSpan_placeTable] using hrank

/-! ## Display (7) -/

theorem hquad_mem (v : Fin n → ℝ) : (fun l => quad (W l) v) ∈ V := by
  have hexpand : (fun l => quad (W l) v) =
      ∑ i, ∑ j, (v i * v j) • (placeTable W).row (i, j) := by
    funext l
    simp [quad_eq_sum, Finset.sum_apply, Matrix.row, placeTable]
  rw [hexpand]
  exact Submodule.sum_mem V fun i _ => Submodule.sum_mem V fun j _ =>
    Submodule.smul_mem V _ (Submodule.subset_span ⟨(i, j), rfl⟩)

include hμ hdiag hcert hg hb hgap hF in
theorem hquad_L1 (v : Fin n → ℝ) (hsum : (∑ i, v i) = 0) (hv : ∀ i, |v i| ≤ 1) :
    weightedL1 μ (fun l => quad (W l) v) ≤ 3 * T := by
  have hlocal (l : Fin m) : |quad (W l) v| ≤ quad (W l) v + quad (Q l) v := by
    exact abs_le.mpr ⟨by linarith only [(hcert l).conditional_pos v hsum],
      le_add_of_nonneg_right (quad_nonneg (hcert l).psd v)⟩
  have hW : quad (weightedSum μ W) v ≤ total F := calc
    _ ≤ |quad (weightedSum μ W) v| := le_abs_self _
    _ ≤ ∑ i, ∑ j, |weightedSum μ W i j| := abs_quad_le_sum_abs _ hv
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      abs_of_nonpos (neg_nonneg.mp (F_nonneg hdiag hF i j))
  have hQ : quad Qsum v ≤ 2 * T :=
    (le_abs_self _).trans ((abs_quad_le_sum_abs Qsum hv).trans
      (sum_abs_le_two_trace hμ hcert hg hgap))
  calc
    _ ≤ ∑ l, μ l * (quad (W l) v + quad (Q l) v) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hlocal l) (hμ l).le
    _ = quad (weightedSum μ W) v + quad Qsum v := by
      simp only [quad_weightedSum, mul_add, Finset.sum_add_distrib]
    _ ≤ 3 * T := by linarith only [hW, hQ, total_F_le_trace hμ hdiag hcert hg hb hgap hF]

include hμ hdiag hcert hg hb hgap hF hrank hAuerbach in
theorem quadratic_budget : Z ≤ 3 * ρ * T := by
  obtain ⟨Λ, hΛ, hmass, heval⟩ := hAuerbach.exists_envelope
  have hz (l : Fin m) : zValue (W l) ≤ Λ l * (3 * T) := by
    apply zValue_le
    intro v hsum hv
    let x : V := ⟨fun k => quad (W k) v, hquad_mem v⟩
    exact (neg_le_abs _).trans ((heval x l).trans (mul_le_mul_of_nonneg_left
      (hquad_L1 hμ hdiag hcert hg hb hgap hF v hsum hv) (hΛ l)))
  calc
    _ ≤ ∑ l, μ l * (Λ l * (3 * T)) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hz l) (hμ l).le
    _ = (Module.finrank ℝ V : ℝ) * (3 * T) := by rw [← hmass, Finset.sum_mul]; simp [mul_assoc]
    _ ≤ ρ * (3 * T) := mul_le_mul_of_nonneg_right (finrank_le hrank)
      (mul_nonneg (by norm_num) (Qsum_psd hμ hcert).trace_nonneg)
    _ = 3 * ρ * T := by ring

/-! ## Display (8) -/

include hμ in
theorem J_nonneg : 0 ≤ J :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ =>
    mul_nonneg (hμ l).le (matchingMax_nonneg _))

include hμ hcert in
theorem D_nonneg : 0 ≤ D :=
  Finset.sum_nonneg fun l _ => mul_nonneg (hμ l).le (hcert l).defect_nonneg

include hμ hdiag hC₂ hcert hg hb hgap hF hρ hrank hAuerbach in
theorem joint_budget : J + (n : ℝ) ^ 2 * D ≤ 7 * C₂ * ρ * T := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    mul_le_mul_of_nonneg_left (hcert l).joint_le (hμ l).le
  have hweighted : J + (n : ℝ) ^ 2 * D + 3 * total (weightedSum μ W) ≤
      C₂ * (total Qsum + Z) := by
    simpa only [total_weightedSum, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      mul_left_comm] using hsum
  have hneg : total F = -total (weightedSum μ W) := by simp [total, Finset.sum_neg_distrib]
  have hZ := quadratic_budget hμ hdiag hcert hg hb hgap hF hrank hAuerbach
  have hC : 0 ≤ C₂ := zero_le_one.trans hC₂
  calc
    J + (n : ℝ) ^ 2 * D ≤ C₂ * (total Qsum + Z) + 3 * total F := by
      linarith only [hweighted, hneg]
    _ ≤ C₂ * (T + 3 * ρ * T) + 3 * T := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (total_le_trace hg hgap) hZ) hC)
      (mul_le_mul_of_nonneg_left (total_F_le_trace hμ hdiag hcert hg hb hgap hF) (by norm_num))
    _ = (C₂ * (1 + 3 * ρ) + 3) * T := by ring
    _ ≤ 7 * C₂ * ρ * T := by
      apply mul_le_mul_of_nonneg_right _ (Qsum_psd hμ hcert).trace_nonneg
      linarith only [le_mul_of_one_le_right hC hρ, hC₂]

end

end AngularRank.Budgets
