import AngularRank.Matching

/-!
# The two-budget proposition

Proposition 3.4 of the paper: certificates at every place, a negative gap of
the summed correction matrix, and a bound `ρ` for the dimension of the span of
the matrices `W_ℓ` give `(1 - θ) n ≤ 14 C₁ C₂ ρ²`.
`Budgets.summed_trace` sums the trace clause of Definition 3.2.
`Budgets.trace_chain` combines displays (6), (8), and (10) in the last
inequality chain of the proof. `two_budgets` cancels the positive trace.
-/

namespace AngularRank

open scoped BigOperators

noncomputable section

namespace Budgets

/-- The weighted sum of the local trace inequalities in the final step of Proposition 3.4. -/
theorem summed_trace {m n : ℕ} {μ δ : Fin m → ℝ} {W Q : Fin m → Mat n} {θ C₁ C₂ : ℝ}
    (hμ : ∀ l, 0 < μ l) (hcert : ∀ l, Certificate (W l) (Q l) (δ l) θ C₁ C₂) :
    (weightedSum μ Q).trace ≤ θ * total (weightedSum μ Q) +
      C₁ * (∑ l, μ l * matchingMax (fun i j => |W l i j|)) + C₁ * (n : ℝ) * ∑ l, μ l * δ l := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    mul_le_mul_of_nonneg_left (hcert l).trace_le (hμ l).le
  simpa only [trace_weightedSum, total_weightedSum, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, mul_left_comm] using hsum

/-- The final chain of Proposition 3.4, before cancelling the common trace factor. -/
theorem trace_chain {N T E M J D θ C₁ C₂ ρ : ℝ}
    (hN : 0 ≤ N) (hθ : 0 ≤ θ) (hC₁ : 0 ≤ C₁) (hρ : 1 ≤ ρ) (hD : 0 ≤ D)
    (hE : E ≤ T) (htrace : T ≤ θ * E + C₁ * M + C₁ * N * D)
    (hmatch : N * M ≤ 2 * ρ * J) (hjoint : J + N ^ 2 * D ≤ 7 * C₂ * ρ * T) :
    (1 - θ) * N * T ≤ 14 * C₁ * C₂ * ρ ^ 2 * T := by
  have hsub : (1 - θ) * T ≤ C₁ * M + C₁ * N * D := by
    linarith only [htrace, mul_le_mul_of_nonneg_left hE hθ]
  have hcoef : C₁ ≤ 2 * C₁ * ρ := by
    linarith only [le_mul_of_one_le_right hC₁ hρ, hC₁]
  calc
    _ ≤ C₁ * (N * M) + C₁ * (N ^ 2 * D) := by
      linarith only [mul_le_mul_of_nonneg_left hsub hN]
    _ ≤ C₁ * (2 * ρ * J) + C₁ * (N ^ 2 * D) :=
      add_le_add (mul_le_mul_of_nonneg_left hmatch hC₁) le_rfl
    _ ≤ (2 * C₁ * ρ) * (J + N ^ 2 * D) := by
      linarith only [mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg N) hD)]
    _ ≤ (2 * C₁ * ρ) * (7 * C₂ * ρ * T) := mul_le_mul_of_nonneg_left hjoint
      (mul_nonneg (mul_nonneg (by norm_num) hC₁) (zero_le_one.trans hρ))
    _ = _ := by ring

end Budgets

/-- **Proposition 3.4 (two budgets).** Let `W_ℓ` be real symmetric `n × n`
matrices with zero diagonal, `n ≥ 2`, with weights `μ_ℓ > 0`, each with a
certificate `(Q_ℓ, δ_ℓ)` with the same constants `(θ, C₁, C₂)`. Put
`Q = ∑ μ_ℓ Q_ℓ` and `F = -∑ μ_ℓ W_ℓ`, and suppose that `Q i j ≤ -g` and
`0 ≤ F i j ≤ b g` for `i ≠ j`, where `g > 0` and `0 ≤ b ≤ 1`, and that the span
of the `W_ℓ` has dimension at most `ρ`, with `ρ ≥ 1`. Then
`(1 - θ) n ≤ 14 C₁ C₂ ρ²`. -/
theorem two_budgets {m n : ℕ} (hn : 2 ≤ n)
    (μ δ : Fin m → ℝ) (W Q : Fin m → Mat n) (θ C₁ C₂ ρ g b : ℝ)
    (hμ : ∀ l, 0 < μ l)
    (hsymm : ∀ l i j, W l i j = W l j i)
    (hdiag : ∀ l i, W l i i = 0)
    (hθ : 0 ≤ θ ∧ θ < 1) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hcert : ∀ l, Certificate (W l) (Q l) (δ l) θ C₁ C₂)
    (hg : 0 < g) (hb : 0 ≤ b ∧ b ≤ 1)
    (hgap : ∀ i j, i ≠ j → weightedSum μ Q i j ≤ -g)
    (hF : ∀ i j, i ≠ j →
      0 ≤ -(weightedSum μ W i j) ∧ -(weightedSum μ W i j) ≤ b * g)
    (hρ : 1 ≤ ρ) (hrank : ((placeTable W).rank : ℝ) ≤ ρ)
    (hAuerbach : HasAuerbachBasis μ
      (Submodule.span ℝ (Set.range (placeTable W).row))) :
    (1 - θ) * (n : ℝ) ≤ 14 * C₁ * C₂ * ρ ^ 2 := by
  -- Each matching stores its edges in increasing order, so symmetry is unnecessary here.
  let _ := hsymm
  have hchain := Budgets.trace_chain (Nat.cast_nonneg n) hθ.1 (zero_le_one.trans hC₁) hρ
    (Budgets.D_nonneg hμ hcert) (Budgets.total_le_trace hg hgap) (Budgets.summed_trace hμ hcert)
    (Budgets.matching_budget hμ (fun i j hij => (hF i j hij).1) hrank hAuerbach)
    (Budgets.joint_budget hμ hdiag hC₂ hcert hg hb hgap hF hρ hrank hAuerbach)
  exact (mul_le_mul_iff_left₀ (Budgets.trace_pos hn hμ hcert hg hgap)).mp hchain

end

end AngularRank
