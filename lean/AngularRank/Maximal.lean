import AngularRank.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The weighted maximal inequality (Lemma 3.1)

`HasAuerbachBasis.exists_envelope` proves the pointwise estimate and mass
identity used in displays (7) and (10). `maximal_inequality_of_bound` and
`maximal_inequality` give the uniform-bound and supremum forms of Lemma 3.1.
`finrank_rowSpan_placeTable` identifies the dimension just after display (6).
-/

namespace AngularRank

open scoped BigOperators

noncomputable section

variable {m n : ℕ} {μ : Fin m → ℝ} {V : Submodule ℝ (Fin m → ℝ)}

/-- The sum of the absolute values of the basis vectors at each place controls
evaluation there. Its weighted mass is exactly the dimension of the space. -/
theorem HasAuerbachBasis.exists_envelope (hA : HasAuerbachBasis μ V) :
    ∃ Λ : Fin m → ℝ, (∀ l, 0 ≤ Λ l) ∧
      (∑ l, μ l * Λ l) = (Module.finrank ℝ V : ℝ) ∧
      ∀ (x : V) (l : Fin m), |(x : Fin m → ℝ) l| ≤ Λ l * weightedL1 μ x := by
  obtain ⟨e, hunit, hcoord⟩ := hA
  refine ⟨fun l => ∑ k, |(e k : Fin m → ℝ) l|, ?_, ?_, ?_⟩
  · exact fun l => Finset.sum_nonneg fun k _ => abs_nonneg _
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    change ∑ k, weightedL1 μ (e k) = _
    simp [hunit]
  · intro x l
    have hexpand : ∑ k, e.repr x k * (e k : Fin m → ℝ) l = (x : Fin m → ℝ) l := by
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] using congrArg (fun y : V => (y : Fin m → ℝ) l) (e.sum_repr x)
    calc
      |(x : Fin m → ℝ) l| = |∑ k, e.repr x k * (e k : Fin m → ℝ) l| := congrArg abs hexpand.symm
      _ ≤ ∑ k, |e.repr x k * (e k : Fin m → ℝ) l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |(e k : Fin m → ℝ) l| * weightedL1 μ x := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hcoord x k) (abs_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm

/-- Lemma 3.1 with a uniform bound on the norms of the family. -/
theorem maximal_inequality_of_bound (hA : HasAuerbachBasis μ V) (hμ : ∀ l, 0 ≤ μ l)
    {S : Set V} (hS : S.Nonempty) {B : ℝ} (hB : ∀ x ∈ S, weightedL1 μ x ≤ B) :
    (∑ l, μ l * sSup ((fun x : V => |(x : Fin m → ℝ) l|) '' S)) ≤
      (Module.finrank ℝ V : ℝ) * B := by
  obtain ⟨Λ, hΛ, hmass, heval⟩ := hA.exists_envelope
  have hsup (l : Fin m) : sSup ((fun x : V => |(x : Fin m → ℝ) l|) '' S) ≤ Λ l * B := by
    apply csSup_le (hS.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact (heval x l).trans (mul_le_mul_of_nonneg_left (hB x hx) (hΛ l))
  calc
    _ ≤ ∑ l, μ l * (Λ l * B) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hsup l) (hμ l)
    _ = _ := by simp only [← mul_assoc, ← Finset.sum_mul, hmass]

/-- Lemma 3.1 in the paper's supremum form. -/
theorem maximal_inequality (hA : HasAuerbachBasis μ V) (hμ : ∀ l, 0 ≤ μ l)
    {S : Set V} (hS : S.Nonempty) (hB : BddAbove ((fun x : V => weightedL1 μ x) '' S)) :
    (∑ l, μ l * sSup ((fun x : V => |(x : Fin m → ℝ) l|) '' S)) ≤
      (Module.finrank ℝ V : ℝ) * sSup ((fun x : V => weightedL1 μ x) '' S) :=
  maximal_inequality_of_bound hA hμ hS fun x hx => le_csSup hB ⟨x, hx, rfl⟩

theorem finrank_rowSpan_placeTable (W : Fin m → Mat n) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (placeTable W).row)) = (placeTable W).rank :=
  (placeTable W).rank_eq_finrank_span_row.symm

end

end AngularRank
