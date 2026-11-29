import AngularRank.Budgets

/-!
# The matching budget of Proposition 3.4

`pair_le` is display (9). Between displays (9) and (10), `hsigned_mem` puts each
signed matching in the row span, and `hsigned_L1` bounds its weighted norm.
`matching_budget` applies the envelope of Lemma 3.1 to prove display (10).
-/

namespace AngularRank.Budgets

open scoped BigOperators

noncomputable section

variable {m n : ℕ} {μ : Fin m → ℝ} {W : Fin m → Mat n} {ρ : ℝ}

local notation "V" => Submodule.span ℝ (Set.range (Matrix.row (placeTable W)))
local notation "M" => (∑ l, μ l * matchingMax (fun i j => |W l i j|))
local notation "Mneg" => (∑ l, μ l * matchingMax (fun i j => max (-(W l i j)) 0))
local notation "J" => ((n : ℝ) * Mneg)

variable (hμ : ∀ l, 0 < μ l) (hF : ∀ i j, i ≠ j → 0 ≤ -(weightedSum μ W i j))
  (hrank : ((placeTable W).rank : ℝ) ≤ ρ)
  (hAuerbach : HasAuerbachBasis μ (Submodule.span ℝ (Set.range (placeTable W).row)))

include hF in
theorem pair_le {i j : Fin n} (hij : i ≠ j) :
    (∑ l, μ l * |W l i j|) ≤ 2 * ∑ l, μ l * max (-(W l i j)) 0 := by
  have hentry (x : ℝ) : |x| = 2 * max (-x) 0 + x := by
    rcases le_total 0 x with hx | hx
    · simp [abs_of_nonneg hx, max_eq_right (neg_nonpos.mpr hx)]
    · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
  calc
    _ = 2 * (∑ l, μ l * max (-(W l i j)) 0) + weightedSum μ W i j := by
      simp only [hentry, weightedSum_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        mul_left_comm]
    _ ≤ _ := add_le_of_nonpos_right (neg_nonneg.mp (hF i j hij))

theorem hsigned_mem (edges : Finset (Fin n × Fin n)) (ε : Fin n × Fin n → ℝ) :
    (fun l => ∑ e ∈ edges, ε e * W l e.1 e.2) ∈ V := by
  have hexpand : (fun l => ∑ e ∈ edges, ε e * W l e.1 e.2) =
      ∑ e ∈ edges, ε e • (placeTable W).row e := by
    funext l
    simp [Finset.sum_apply, Matrix.row, placeTable]
  rw [hexpand]
  exact Submodule.sum_mem V fun e _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨e, rfl⟩)

include hμ hF in
theorem hsigned_L1 {edges : Finset (Fin n × Fin n)} (he : IsMatching edges)
    (ε : Fin n × Fin n → ℝ) (hε : ∀ e ∈ edges, |ε e| = 1) :
    weightedL1 μ (fun l => ∑ e ∈ edges, ε e * W l e.1 e.2) ≤ 2 * Mneg := by
  calc
    _ ≤ ∑ l, μ l * ∑ e ∈ edges, |W l e.1 e.2| :=
      Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (abs_signedMatchingSum_le_sum_abs (W l) edges ε hε) (hμ l).le
    _ = ∑ e ∈ edges, ∑ l, μ l * |W l e.1 e.2| := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ e ∈ edges, 2 * ∑ l, μ l * max (-(W l e.1 e.2)) 0 :=
      Finset.sum_le_sum fun e he' => pair_le hF (he.1 e he').ne
    _ = 2 * ∑ l, μ l * ∑ e ∈ edges, max (-(W l e.1 e.2)) 0 := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ 2 * Mneg := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (matchingSum_le_matchingMax (fun i j => max (-(W l i j)) 0) he) (hμ l).le

include hμ hF hrank hAuerbach in
theorem matching_budget : (n : ℝ) * M ≤ 2 * ρ * J := by
  obtain ⟨Λ, hΛ, hmass, heval⟩ := hAuerbach.exists_envelope
  have hplace (l : Fin m) : matchingMax (fun i j => |W l i j|) ≤ Λ l * (2 * Mneg) := by
    obtain ⟨edges, ε, he, hε, hmax⟩ := signedMatchingSum_attained (W l)
    let x : V := ⟨fun k => ∑ e ∈ edges, ε e * W k e.1 e.2, hsigned_mem edges ε⟩
    calc
      _ = (x : Fin m → ℝ) l := hmax.symm
      _ ≤ |(x : Fin m → ℝ) l| := le_abs_self _
      _ ≤ Λ l * weightedL1 μ x := heval x l
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsigned_L1 hμ hF he ε (fun e _ => hε e)) (hΛ l)
  have hM : M ≤ (Module.finrank ℝ V : ℝ) * (2 * Mneg) := calc
    _ ≤ ∑ l, μ l * (Λ l * (2 * Mneg)) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hplace l) (hμ l).le
    _ = _ := by simp only [← mul_assoc, ← Finset.sum_mul, hmass]
  calc
    _ ≤ (n : ℝ) * ((Module.finrank ℝ V : ℝ) * (2 * Mneg)) :=
      mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
    _ = (Module.finrank ℝ V : ℝ) * (2 * J) := by ring
    _ ≤ ρ * (2 * J) := mul_le_mul_of_nonneg_right (finrank_le hrank)
      (mul_nonneg (by norm_num) (J_nonneg (W := W) hμ))
    _ = _ := by ring

end

end AngularRank.Budgets
