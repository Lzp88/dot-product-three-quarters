import AngularRank.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Extremal quantities and matrix identities for Proposition 3.4

The matching lemmas justify the maxima from the introduction and the signed
tests in displays (9)–(10). The quadratic expansion, box bound, and supremum
lemmas justify the tests for `Z(W)` in display (7). The positivity lemmas give
the matrix bounds in (6). The weighted sum identities let us sum the clauses
of Definition 3.2 in (7), (8), and the final trace estimate.
-/

namespace AngularRank

open scoped BigOperators

noncomputable section

variable {m n : ℕ}

/-- The finite set of candidate values in the definition of `matchingMax`. -/
abbrev matchingValues (weight : Fin n → Fin n → ℝ) : Set ℝ :=
  {s | ∃ edges : Finset (Fin n × Fin n), IsMatching edges ∧ s = ∑ e ∈ edges, weight e.1 e.2}

theorem isMatching_empty : IsMatching (∅ : Finset (Fin n × Fin n)) := by
  simp [IsMatching]

theorem matchingValues_finite (weight : Fin n → Fin n → ℝ) : (matchingValues weight).Finite := by
  refine (Set.finite_range (fun edges : Finset (Fin n × Fin n) =>
    ∑ e ∈ edges, weight e.1 e.2)).subset ?_
  rintro s ⟨edges, _, rfl⟩
  exact ⟨edges, rfl⟩

theorem matchingValues_zero_mem (weight : Fin n → Fin n → ℝ) : 0 ∈ matchingValues weight :=
  ⟨∅, isMatching_empty, by simp⟩

theorem matchingValues_nonempty (weight : Fin n → Fin n → ℝ) : (matchingValues weight).Nonempty :=
  ⟨0, matchingValues_zero_mem weight⟩

theorem matchingSum_le_matchingMax (weight : Fin n → Fin n → ℝ)
    {edges : Finset (Fin n × Fin n)} (he : IsMatching edges) :
    ∑ e ∈ edges, weight e.1 e.2 ≤ matchingMax weight :=
  le_csSup (matchingValues_finite weight).bddAbove ⟨edges, he, rfl⟩

theorem matchingMax_attained (weight : Fin n → Fin n → ℝ) :
    ∃ edges : Finset (Fin n × Fin n), IsMatching edges ∧
      matchingMax weight = ∑ e ∈ edges, weight e.1 e.2 :=
  (matchingValues_nonempty weight).csSup_mem (matchingValues_finite weight)

/-- The empty matching gives the lower bound even when some weights are negative. -/
theorem matchingMax_nonneg (weight : Fin n → Fin n → ℝ) : 0 ≤ matchingMax weight :=
  le_csSup (matchingValues_finite weight).bddAbove (matchingValues_zero_mem weight)

/-- The triangle inequality for the signed tests in the proof of display (10). -/
theorem abs_signedMatchingSum_le_sum_abs (W : Mat n) (edges : Finset (Fin n × Fin n))
    (ε : Fin n × Fin n → ℝ) (hε : ∀ e ∈ edges, |ε e| = 1) :
    |∑ e ∈ edges, ε e * W e.1 e.2| ≤ ∑ e ∈ edges, |W e.1 e.2| := by
  calc
    _ ≤ ∑ e ∈ edges, |ε e * W e.1 e.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e ∈ edges, |W e.1 e.2| := Finset.sum_congr rfl fun e he' => by
      rw [abs_mul, hε e he', one_mul]

theorem abs_signedMatchingSum_le (W : Mat n) {edges : Finset (Fin n × Fin n)}
    (he : IsMatching edges) (ε : Fin n × Fin n → ℝ) (hε : ∀ e ∈ edges, |ε e| = 1) :
    |∑ e ∈ edges, ε e * W e.1 e.2| ≤ matchingMax (fun i j => |W i j|) :=
  (abs_signedMatchingSum_le_sum_abs W edges ε hε).trans
    (matchingSum_le_matchingMax (fun i j => |W i j|) he)

theorem signedMatchingSum_le (W : Mat n) {edges : Finset (Fin n × Fin n)}
    (he : IsMatching edges) (ε : Fin n × Fin n → ℝ) (hε : ∀ e ∈ edges, |ε e| = 1) :
    ∑ e ∈ edges, ε e * W e.1 e.2 ≤ matchingMax (fun i j => |W i j|) :=
  (le_abs_self _).trans (abs_signedMatchingSum_le W he ε hε)

theorem signedMatchingSum_attained (W : Mat n) :
    ∃ (edges : Finset (Fin n × Fin n)) (ε : Fin n × Fin n → ℝ),
      IsMatching edges ∧ (∀ e, |ε e| = 1) ∧
        ∑ e ∈ edges, ε e * W e.1 e.2 = matchingMax (fun i j => |W i j|) := by
  obtain ⟨edges, he, hmax⟩ := matchingMax_attained (fun i j => |W i j|)
  refine ⟨edges, fun e => if 0 ≤ W e.1 e.2 then 1 else -1, he, ?_, ?_⟩
  · intro e
    by_cases h : 0 ≤ W e.1 e.2 <;> simp [h]
  · rw [hmax]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : 0 ≤ W e.1 e.2
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]

theorem quad_eq_sum (A : Mat n) (v : Fin n → ℝ) :
    quad A v = ∑ i, ∑ j, (v i * v j) * A i j := by
  simp [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem abs_quad_le_sum_abs (A : Mat n) {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    |quad A v| ≤ ∑ i, ∑ j, |A i j| := by
  rw [quad_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have hij : |v i| * |v j| ≤ 1 := by
    simpa using mul_le_mul (hv i) (hv j) (abs_nonneg _) zero_le_one
  simpa using mul_le_mul_of_nonneg_right hij (abs_nonneg (A i j))

/-- The values taken by the admissible quadratic tests in `zValue`. -/
abbrev zValues (W : Mat n) : Set ℝ :=
  {s | ∃ v : Fin n → ℝ, (∑ i, v i) = 0 ∧ (∀ i, |v i| ≤ 1) ∧ s = -(quad W v)}

theorem zValues_zero_mem (W : Mat n) : 0 ∈ zValues W :=
  ⟨0, by simp, by simp, by simp [quad_eq_sum]⟩

theorem zValues_nonempty (W : Mat n) : (zValues W).Nonempty :=
  ⟨0, zValues_zero_mem W⟩

theorem zValues_bddAbove (W : Mat n) : BddAbove (zValues W) := by
  refine ⟨∑ i, ∑ j, |W i j|, ?_⟩
  rintro _ ⟨v, _, hv, rfl⟩
  exact (neg_le_abs _).trans (abs_quad_le_sum_abs W hv)

theorem neg_quad_le_zValue (W : Mat n) {v : Fin n → ℝ}
    (hsum : (∑ i, v i) = 0) (hv : ∀ i, |v i| ≤ 1) : -(quad W v) ≤ zValue W :=
  le_csSup (zValues_bddAbove W) ⟨v, hsum, hv, rfl⟩

theorem zValue_nonneg (W : Mat n) : 0 ≤ zValue W :=
  le_csSup (zValues_bddAbove W) (zValues_zero_mem W)

/-- Bound the supremum by proving a uniform bound for all admissible tests. -/
theorem zValue_le (W : Mat n) {B : ℝ}
    (hB : ∀ v : Fin n → ℝ, (∑ i, v i) = 0 → (∀ i, |v i| ≤ 1) → -(quad W v) ≤ B) :
    zValue W ≤ B := by
  apply csSup_le (zValues_nonempty W)
  rintro _ ⟨v, hsum, hv, rfl⟩
  exact hB v hsum hv

theorem total_eq_quad_one (A : Mat n) : total A = quad A (fun _ => 1) := by
  simp [total, quad_eq_sum]

theorem quad_nonneg {Q : Mat n} (hQ : Q.PosSemidef) (v : Fin n → ℝ) : 0 ≤ quad Q v := by
  simpa [quad] using hQ.dotProduct_mulVec_nonneg v

theorem diag_nonneg {Q : Mat n} (hQ : Q.PosSemidef) (i : Fin n) : 0 ≤ Q i i :=
  hQ.diag_nonneg

theorem total_nonneg {Q : Mat n} (hQ : Q.PosSemidef) : 0 ≤ total Q := by
  rw [total_eq_quad_one]
  exact quad_nonneg hQ _

theorem weightedSum_apply (μ : Fin m → ℝ) (A : Fin m → Mat n) (i j : Fin n) :
    weightedSum μ A i j = ∑ l, μ l * A l i j := by
  simp [weightedSum, Matrix.sum_apply]

theorem trace_weightedSum (μ : Fin m → ℝ) (A : Fin m → Mat n) :
    (weightedSum μ A).trace = ∑ l, μ l * (A l).trace := by
  simp [weightedSum, Matrix.trace_sum, Matrix.trace_smul]

theorem quad_weightedSum (μ : Fin m → ℝ) (A : Fin m → Mat n) (v : Fin n → ℝ) :
    quad (weightedSum μ A) v = ∑ l, μ l * quad (A l) v := by
  simp [weightedSum, quad, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]

theorem total_weightedSum (μ : Fin m → ℝ) (A : Fin m → Mat n) :
    total (weightedSum μ A) = ∑ l, μ l * total (A l) := by
  simp only [total_eq_quad_one, quad_weightedSum]

theorem weightedSum_posSemidef {μ : Fin m → ℝ} {Q : Fin m → Mat n}
    (hμ : ∀ l, 0 ≤ μ l) (hQ : ∀ l, (Q l).PosSemidef) : (weightedSum μ Q).PosSemidef :=
  Matrix.posSemidef_sum _ fun l _ => (hQ l).smul (hμ l)

end

end AngularRank
