import AngularRank.WeakFreiman

/-! # Counting new logarithmic generators in a finite palette

The palette elements already counted lie in the rational span of the current
generators. A translate outside that span pays for a dimension increase.
-/

namespace AngularRank.Reduction.Weighted

open Classical
noncomputable section

abbrev space (X : Finset ℝ) := Submodule.span ℚ (X : Set ℝ)

abbrev dimension (X : Finset ℝ) : ℝ := Module.finrank ℚ (space X)

/-- The part of the logarithmic palette in the current span. -/
def inside (T X : Finset ℝ) := T.filter (fun z => z ∈ space X)

private theorem insert_dimension (X : Finset ℝ) (g : ℝ) :
    dimension (insert g X) ≤ dimension X + 1 := by
  let Z : Finset ℝ := {g}
  let _ : Module.Finite ℚ (space X) := Module.Finite.span_of_finite ℚ X.finite_toSet
  let _ : Module.Finite ℚ (space Z) := Module.Finite.span_of_finite ℚ Z.finite_toSet
  have eqn := Submodule.finrank_sup_add_finrank_inf_eq (space Z) (space X)
  have hZ := finrank_span_finset_le_card (R := ℚ) Z
  have hcard : Z.card = 1 := Finset.card_singleton _
  have eqsp : space (insert g X) = space Z ⊔ space X := by
    simp only [space, Z, Finset.coe_insert, Finset.coe_singleton, ← Submodule.span_union,
      Set.singleton_union]
  unfold dimension
  rw [eqsp]
  exact_mod_cast (show Module.finrank ℚ (space Z ⊔ space X : Submodule ℚ ℝ) ≤
    Module.finrank ℚ (space X) + 1 by change Module.finrank ℚ (space Z) ≤ Z.card at hZ; omega)

/-- Adjoining a batch of generators costs at least h palette elements per new
dimension if each generator has a block of size h in its coset of the old span. -/
theorem adjoin_cost (T X G : Finset ℝ) (h : ℕ)
    (blocks : ∀ g ∈ G, ∃ F : Finset ℝ, F ⊆ T ∧ h ≤ F.card ∧ ∀ z ∈ F, z-g ∈ space X) :
    (h : ℝ) * (dimension (X ∪ G) - dimension X) ≤
      ((inside T (X ∪ G)).card : ℝ) - (inside T X).card := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | @insert g G hg ih =>
    have prev := ih (fun a ha => blocks a (Finset.mem_insert_of_mem ha))
    let Y := X ∪ G
    have grow : space X ≤ space Y := Submodule.span_mono Finset.subset_union_left
    have grow' : space Y ≤ space (insert g Y) := Submodule.span_mono (Finset.subset_insert ..)
    have sub : inside T Y ⊆ inside T (insert g Y) := fun z hz => by
      obtain ⟨ht, hy⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨ht, grow' hy⟩
    have step : (h : ℝ) * (dimension (insert g Y) - dimension Y) ≤
        ((inside T (insert g Y)).card : ℝ) - (inside T Y).card := by
      by_cases hin : g ∈ space Y
      · have same : space (insert g Y) = space Y := by
          apply le_antisymm _ grow'
          apply Submodule.span_le.mpr
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hin
          · exact Submodule.subset_span hu
        have eqdim : dimension (insert g Y) = dimension Y := by unfold dimension; rw [same]
        rw [eqdim, sub_self, mul_zero, sub_nonneg]
        exact_mod_cast Finset.card_le_card sub
      · obtain ⟨F, hT, hc, hF⟩ := blocks g (Finset.mem_insert_self ..)
        have fresh : F ⊆ inside T (insert g Y) \ inside T Y := by
          intro z hz
          have hdiff := grow (hF z hz)
          have hg' : g ∈ space (insert g Y) := Submodule.subset_span (Finset.mem_insert_self ..)
          apply Finset.mem_sdiff.mpr
          refine ⟨Finset.mem_filter.mpr ⟨hT hz, ?_⟩, ?_⟩
          · simpa using (space (insert g Y)).add_mem (grow' hdiff) hg'
          · intro hy
            exact hin (by simpa using (space Y).sub_mem (Finset.mem_filter.mp hy).2 hdiff)
        have hcard := hc.trans (Finset.card_le_card fresh)
        rw [Finset.card_sdiff_of_subset sub] at hcard
        have inc : h + (inside T Y).card ≤ (inside T (insert g Y)).card := by
          have := Finset.card_le_card sub
          omega
        have rinc : (h : ℝ) + (inside T Y).card ≤ (inside T (insert g Y)).card := by exact_mod_cast inc
        have hd := insert_dimension Y g
        linarith only [rinc, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    rw [Finset.union_insert]
    change (h : ℝ) * (dimension (insert g Y) - dimension X) ≤ _
    change (h : ℝ) * (dimension Y - dimension X) ≤ _ at prev
    change _ ≤ ((inside T (insert g Y)).card : ℝ) - (inside T X).card
    linarith only [prev,step]

/-- Summation by parts for a sequence ending at zero. -/
theorem sum_drops (h r : ℕ → ℝ) (d : ℕ) (hend : h d = 0) :
    ∑ k ∈ Finset.range d, (h k - h (k+1)) * r (k+1) =
      h 0 * r 0 + ∑ k ∈ Finset.range d, h k * (r (k+1) - r k) := by
  have tel := Finset.sum_range_sub (fun k => h k * r k) d
  simp only [hend, zero_mul, zero_sub] at tel
  have eqn : ∑ k ∈ Finset.range d, (h k - h (k+1)) * r (k+1) =
      (∑ k ∈ Finset.range d, h k * (r (k+1) - r k)) -
      ∑ k ∈ Finset.range d, (h (k+1)*r (k+1) - h k*r k) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eqn, tel]
  ring

end
end AngularRank.Reduction.Weighted
