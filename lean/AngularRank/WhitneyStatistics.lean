import AngularRank.WhitneyAverage

/-! # Statistics of occupied cells on one sample and their integrals -/

namespace AngularRank.Whitney
open Grid Real Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

variable {α : Type*} [Fintype α]

/-- Section 6.3 also uses all occupied cells, before the Whitney cutoff. -/
def Full (X : α → ℂ) (g : Sample) (k : ℤ) (A : Finset α) : Prop :=
  1 < A.card ∧ ∃ p, A = members (lab g k ∘ X) p

/-- The node contribution in Lemma 6.4 is supported on occupied cells. -/
theorem full_of_occurs {X : α → ℂ} {g : Sample} {k : ℤ} {A : Finset α}
    (h : Occurs X g k A) : Full X g k A := ⟨h.1,h.2.imp fun _ h => h.1⟩

/-- Any member of an occupied subset identifies its entire cell, as used in the trace loss of Lemma 6.4. -/
theorem full_members {X : α → ℂ} {g : Sample} {k : ℤ} {A : Finset α}
    (h : Full X g k A) {p : α} (hp : p ∈ A) : A = members (lab g k ∘ X) p := by
  obtain ⟨_,q,rfl⟩ := h
  have e : lab g k (X p) = lab g k (X q) := (Finset.mem_filter.mp hp).2
  ext i
  simp [members,Function.comp_apply,e]

/-- The event of seeing a specified signed subset in Lemma 6.4 is measurable. -/
private theorem measurable_class (X : α → ℂ) (k : ℤ) (A : Finset α) (p : α) :
    MeasurableSet {g : Sample | A = members (lab g k ∘ X) p} := by
  have h : Measurable (fun g : Sample => fun q => lab g k (X q)) :=
    measurable_pi_lambda _ fun q => meas_lab k (X q)
  exact ((Set.to_countable {l : α → ℤ × ℤ | A = members l p}).measurableSet).preimage h

/-- Measurability of an occupied subset at a given level in Lemma 6.4. -/
theorem measurable_full (X : α → ℂ) (k : ℤ) (A : Finset α) :
    MeasurableSet {g : Sample | Full X g k A} := by
  by_cases hc : 1 < A.card
  · simp only [Full,hc,true_and,ofPred_exists]
    exact MeasurableSet.iUnion fun p => measurable_class X k A p
  · simp [Full,hc]

/-- Measurability of an admissible occupied subset at a given level in Lemma 6.4. -/
theorem measurable_occurs (X : α → ℂ) (k : ℤ) (A : Finset α) :
    MeasurableSet {g : Sample | Occurs X g k A} := by
  by_cases hc : 1 < A.card
  · simp only [Occurs,hc,true_and,ofPred_exists]
    exact MeasurableSet.iUnion fun p => (measurable_class X k A p).inter (measurable_admissible k _)
  · simp [Occurs,hc]

/-- An unweighted Whitney node sum for one realization. Multiplication by `w` gives the
sum used in Sections 6.3–6.5. -/
def nodeStat (X : α → ℂ) (f : Finset α → ℝ) (g : Sample) : ℝ :=
  ∑ k ∈ window X, ∑ A : Finset α, if Occurs X g k A then f A else 0

/-- The bounded finite Whitney sums in Lemma 6.4 are integrable. -/
theorem integrable_stat (X : α → ℂ) (f : Finset α → ℝ) : Integrable (nodeStat X f) raw := by
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro A _
  exact (integrable_const (f A)).indicator (measurable_occurs X k A)

/-- Nonnegative cell contributions give a nonnegative sample statistic in Lemma 6.4. -/
theorem stat_nonneg (X : α → ℂ) {f : Finset α → ℝ} (hf : ∀ A, 0 ≤ f A) (g : Sample) :
    0 ≤ nodeStat X f g := by
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg fun A _ => by split <;> simp [hf]

/-- The unweighted node sum as a nonnegative sum over all integer levels, vanishing off
the finite window. -/
theorem stat_enn (X : α → ℂ) (hX : Function.Injective X) {f : Finset α → ℝ} (hf : ∀ A, 0 ≤ f A)
    {g : Sample} (hg : Valid g) :
    ENNReal.ofReal (nodeStat X f g) = ∑' k : ℤ, ∑ A : Finset α,
      if Occurs X g k A then ENNReal.ofReal (f A) else 0 := by
  rw [tsum_eq_sum (s := window X) (fun k hk => Finset.sum_eq_zero fun A _ => if_neg (fun ho => by
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp ho.1
    obtain ⟨h,ha⟩ := occurs_cell ho hp
    rw [h] at hq
    exact hk (in_window hX hg hpq ha ((Finset.mem_filter.mp hq).2).symm)))]
  unfold nodeStat
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun A _ => by split <;> simp [hf])]
  apply Finset.sum_congr rfl
  intro k _
  rw [ENNReal.ofReal_sum_of_nonneg (fun A _ => by split <;> simp [hf])]
  apply Finset.sum_congr rfl
  intro A _
  split <;> simp

variable [DecidableEq α]

/-- The Section 6.2 occupied-cell indicator is the indicator of the full-cell event used in Lemma 6.4. -/
private theorem occupied_as_ind (X : α → ℂ) (A : Finset α) (g : Sample) (k : ℤ) :
    occupiedAt X A g.1 g.2 k = if Full X g k A then 1 else 0 := by
  by_cases h : Full X g k A
  · rw [if_pos h]
    change ENNReal.ofReal (if 1 < A.card ∧ ∃ p, A = members (fun q => gridLabel g.1 g.2 k (X q)) p then 1 else 0) = 1
    split <;> simp_all [Full,lab,Function.comp_def]
  · rw [if_neg h]
    change ENNReal.ofReal (if 1 < A.card ∧ ∃ p, A = members (fun q => gridLabel g.1 g.2 k (X q)) p then 1 else 0) = 0
    split <;> simp_all [Full,lab,Function.comp_def]

/-- The finite signed-subset sum can be interchanged with the nonnegative level sum in Lemma 6.4. -/
private theorem sum_levels_comm {β : Type*} (T : Finset β) (f : ℤ → β → ℝ≥0∞) :
    (∑' k, ∑ i ∈ T, f k i) = ∑ i ∈ T, ∑' k, f k i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => simp [Finset.sum_insert ha,ENNReal.tsum_add,ih]

/-- The all-scale statistic in the definition of `correction` is exactly the integral
of the statistic of the realized occupied cells. -/
theorem full_stat_integral (X : α → ℂ) (hX : Function.Injective X) {f : Finset α → ℝ}
    (hf : ∀ A, 0 ≤ f A) (hu : f Finset.univ = 0) :
    (∫⁻ g, ∑' k : ℤ, ∑ A : Finset α, if Full X g k A then ENNReal.ofReal (f A) else 0 ∂raw) =
      ENNReal.ofReal (∑ A, mass X A * f A) := by
  have hm (A : Finset α) (k : ℤ) : Measurable (fun g : Sample => occupiedAt X A g.1 g.2 k) := by
    simp_rw [occupied_as_ind]
    exact Measurable.ite (measurable_full X k A) measurable_const measurable_const
  have he (g : Sample) (k : ℤ) (A : Finset α) :
      (if Full X g k A then ENNReal.ofReal (f A) else 0) =
        occupiedAt X A g.1 g.2 k * ENNReal.ofReal (f A) := by rw [occupied_as_ind]; split <;> simp
  simp_rw [he,sum_levels_comm,ENNReal.tsum_mul_right]
  rw [lintegral_finsetSum _ (fun A _ => (Measurable.tsum (hm A)).mul_const _),
    ENNReal.ofReal_sum_of_nonneg (fun A _ => mul_nonneg (mass_nonneg _ _) (hf _))]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A = Finset.univ
  · simp [hA,hu]
  · rw [lintegral_mul_const _ (Measurable.tsum (hm A)),ENNReal.ofReal_mul (mass_nonneg _ _),
      mass_eq_expected_count X hX hA,raw,lintegral_prod _ (Measurable.tsum (hm A)).aemeasurable]
    rfl

/-- Pointwise domination of admissible cells by all occupied cells is averaged only
after it has been applied on one common grid sample. -/
theorem expected_stat_le (X : α → ℂ) (hX : Function.Injective X) {f : Finset α → ℝ}
    (hf : ∀ A, 0 ≤ f A) (hu : f Finset.univ = 0) :
    (∫ g, nodeStat X f g ∂raw) ≤ ∑ A, mass X A * f A := by
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun A _ => mul_nonneg (mass_nonneg _ _) (hf _))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_stat _ _) (.of_forall (stat_nonneg _ hf)),
    ← full_stat_integral X hX hf hu]
  apply lintegral_mono_ae
  filter_upwards [valid_ae] with g hg
  rw [stat_enn X hX hf hg]
  apply ENNReal.tsum_le_tsum
  intro k
  apply Finset.sum_le_sum
  intro A _
  by_cases h : Occurs X g k A <;> simp [full_of_occurs, *]

end
end AngularRank.Whitney
