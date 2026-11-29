import AngularRank.WhitneyProjection

/-! # Signed incidences in the proof of Lemma 6.4 -/

namespace AngularRank.Whitney
open Grid Matrix
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The label of the antipode of a signed point. -/
def flip (p : Fin n × Bool) := (p.1,!p.2)

/-- Flipping a signed label gives the antipodal point in Lemma 6.4. -/
theorem point_flip (z : Fin n → ℂ) (p : Fin n × Bool) : signedPoint z (flip p) = -signedPoint z p := by
  obtain ⟨i,t⟩ := p
  cases t <;> simp [signedPoint,flip]

/-- The contribution of one signed point to the trace loss in Lemma 6.4. -/
def single (p : Fin n × Bool) (A : Finset (Fin n × Bool)) : ℝ := if p ∈ A ∧ flip p ∉ A then 1 else 0

/-- The squared signed imbalance of an occupied cell, as in Lemma 6.4. -/
def energy (A : Finset (Fin n × Bool)) : ℝ := (∑ i, chi A i)^2

/-- One-point trace contributions in Lemma 6.4 are nonnegative. -/
theorem single_nonneg (p : Fin n × Bool) (A) : 0 ≤ single p A := by unfold single; split <;> norm_num
/-- The full signed class contributes zero to the one-point trace count in Lemma 6.4. -/
theorem single_univ (p : Fin n × Bool) : single p Finset.univ = 0 := by simp [single]
/-- The full signed class has zero imbalance in Lemma 6.4. -/
theorem energy_univ : energy (Finset.univ : Finset (Fin n × Bool)) = 0 := by
  have he (i : Fin n) : chi Finset.univ i = 0 := by
    change (if (i,true) ∈ Finset.univ then (1:ℝ) else 0) - (if (i,false) ∈ Finset.univ then 1 else 0) = 0
    simp
  simp [energy,he]

/-- The signed cell incidence of Section 6.2 is the difference of the two membership indicators. -/
private theorem chi_eq (A : Finset (Fin n × Bool)) (i : Fin n) :
    chi A i = (if (i,true) ∈ A then 1 else 0) - (if (i,false) ∈ A then 1 else 0) := rfl

/-- The forest imbalance in Lemma 6.4 equals the sum of the cell's signed incidences. -/
theorem imbalance_eq (z : Fin n → ℂ) (g : Sample) (A : Finset (Fin n × Bool)) :
    (Fst z g).imbalance A = ∑ i, chi A i := by
  let pos := A ∩ positives n
  let neg := A \ positives n
  change (pos.card : ℝ) - neg.card = _
  have count (T : Finset (Fin n × Bool)) : (T.card : ℝ) = ∑ p, if p ∈ T then 1 else 0 := by simp
  rw [count pos,count neg]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [pos,neg,positives,chi_eq,Finset.sum_sub_distrib]

/-- The squared-incidence trace in Lemma 6.4 counts exactly the labels whose antipodes are absent. -/
theorem trace_cell (A : Finset (Fin n × Bool)) : ∑ i, chi A i ^ 2 = ∑ p, single p A := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (i,true) ∈ A <;> by_cases h' : (i,false) ∈ A <;> simp [chi_eq,single,flip,h,h']

/-- The exclusion of antipodes makes this trace count equal to occupancy on every Whitney node in Lemma 6.4. -/
theorem node_trace (z : Fin n → ℂ) {g : Sample} {A : Finset (Fin n × Bool)} {k : ℤ}
    (ha : Occurs (signedPoint z) g k A) : (A.card : ℝ) = ∑ p, single p A := by
  have ex (p : Fin n × Bool) (hp : p ∈ A) : flip p ∉ A := by
    obtain ⟨_,q,rfl,hq⟩ := ha
    have hl := (Finset.mem_filter.mp hp).2
    have had := (adm_congr hl).mpr hq
    intro hf
    have he := hl.trans (Finset.mem_filter.mp hf).2.symm
    change lab g k (signedPoint z p) = lab g k (signedPoint z (flip p)) at he
    rw [point_flip] at he
    exact no_antipodes had he
  have he (p : Fin n × Bool) : single p A = if p ∈ A then 1 else 0 := by
    by_cases h : p ∈ A <;> simp [single,h,ex]
  simp [he]

/-- Entrywise expansion of the integrated Gram matrix of display `Qdef` used in Lemma 6.4. -/
private theorem gram_eq (z : Fin n → ℂ) (i j : Fin n) :
    gram z chi i j = ∑ A, mass (signedPoint z) A * (chi A i * chi A j) := by
  change (∑ A, mass (signedPoint z) A • vecMulVec (chi A) (chi A)) i j = _
  simp [Matrix.sum_apply,Matrix.vecMulVec_apply,smul_eq_mul]

/-- Expanding display Qdef against the all-ones vector gives the integrated squared
imbalance in the first estimate of Lemma 6.4. -/
theorem correction_total (z : Fin n → ℂ) :
    2*(total (correction z) - n) = ∑ A, mass (signedPoint z) A * energy A := by
  have he : total (gram z chi) = ∑ A, mass (signedPoint z) A * energy A := by
    unfold total
    simp_rw [gram_eq]
    calc
      _ = ∑ i, ∑ A, ∑ j, mass (signedPoint z) A * (chi A i * chi A j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro A _
        simp only [energy,pow_two,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_comm
  rw [← he]
  simp [total,correction,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Finset.sum_add_distrib,← Finset.mul_sum]

/-- Expanding the trace in display Qdef gives the sum of all the one-point
contributions used in the second estimate of Lemma 6.4. -/
theorem correction_trace (z : Fin n → ℂ) :
    2*((correction z).trace - n) = ∑ p, ∑ A, mass (signedPoint z) A * single p A := by
  have he : (gram z chi).trace = ∑ p, ∑ A, mass (signedPoint z) A * single p A := by
    change ∑ i, gram z chi i i = _
    simp_rw [gram_eq,← pow_two]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,trace_cell,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← he]
  simp [correction,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]

end
end AngularRank.Whitney
