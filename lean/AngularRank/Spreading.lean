import AngularRank.Basic

/-! # Lemma 3.3, spreading a matching over the rows of a pseudometric -/

namespace AngularRank

/-- The four entrywise conditions on the pseudometric in Lemma 3.3. -/
structure IsPseudometricMatrix {n : ℕ} (K : Mat n) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  symm : ∀ i j, K i j = K j i
  diag : ∀ i, K i i = 0
  triangle : ∀ i k j, K i j ≤ K i k + K k j

/-- Lemma 3.3, including the sufficient condition for the joint clause of a certificate. -/
theorem spreading {n : ℕ} (_hn : 2 ≤ n) (W K : Mat n)
    (_hsymm : ∀ i j, W i j = W j i) (_hdiag : ∀ i, W i i = 0) (hK : IsPseudometricMatrix K)
    (hdom : ∀ i j, max (-(W i j)) 0 ≤ K i j) :
    (n : ℝ) * matchingMax (fun i j => max (-(W i j)) 0) ≤ total K ∧
    ∀ (Q : Mat n) (δ C₂ : ℝ), total K + (n : ℝ)^2 * δ + 3 * total W ≤ C₂ * (total Q + zValue W) →
      (n : ℝ) * matchingMax (fun i j => max (-(W i j)) 0) + (n : ℝ)^2 * δ + 3 * total W ≤
        C₂ * (total Q + zValue W) := by
  obtain ⟨A, hA, hmax⟩ := matchingMax_attained (fun i j => max (-(W i j)) 0)
  have row (k : Fin n) : (∑ e ∈ A, max (-(W e.1 e.2)) 0) ≤ ∑ i, K k i := by
    calc
      _ ≤ ∑ e ∈ A, (K k e.1 + K k e.2) := Finset.sum_le_sum fun e _ =>
        (hdom ..).trans (by simpa only [hK.symm e.1 k] using hK.triangle e.1 k e.2)
      _ = ∑ e ∈ A, ∑ i, if e.1 = i ∨ e.2 = i then K k i else 0 := by
        apply Finset.sum_congr rfl
        intro e he
        have split (i) : (if e.1 = i ∨ e.2 = i then K k i else 0) =
            (if e.1 = i then K k i else 0) + (if e.2 = i then K k i else 0) := by
          have hne := (hA.1 e he).ne
          by_cases h : e.1 = i <;> by_cases h' : e.2 = i <;> simp [h, h']
          exact (hne (h.trans h'.symm)).elim
        simp [split, Finset.sum_add_distrib]
      _ = ∑ i, ((A.filter fun e => e.1 = i ∨ e.2 = i).card : ℝ) * K k i := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hA.2 i : (_ : ℝ) ≤ 1) (hK.nonneg k i)).trans_eq (one_mul _)
  have bound : (n : ℝ) * matchingMax (fun i j => max (-(W i j)) 0) ≤ total K := by
    simpa [total, hmax] using Finset.sum_le_sum (s := Finset.univ) (fun k _ => row k)
  exact ⟨bound, fun Q δ C₂ h => by linarith⟩

end AngularRank
