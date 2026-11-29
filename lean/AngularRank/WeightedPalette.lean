import AngularRank.RankIncrements

/-! # Paying for every prefix from one palette

At each prefix, first adjoin first-row products with a radial element, then
the pin products of the prefix. Palette counts telescope across both steps.
-/

namespace AngularRank.Reduction.Weighted

open Classical
open scoped Pointwise
noncomputable section

/-- Rational spans for all prefixes, with their total weighted dimension cost. -/
theorem prefix_spaces (hFreiman : FreimanLemma) {d : ℕ} (hd : 0 < d)
    (w : Fin d → Fin d → ℝ) (B : Fin d → Finset ℝ) (T : Finset ℝ) (h : ℕ → ℕ)
    (hord : Antitone h) (hend : h d = 0) (hc : ∀ i : Fin d, (B i).card = h i)
    (hw : w ⟨0,hd⟩ ⟨0,hd⟩ = 0) (hz : ∀ i, 0 ∈ B i)
    (hT : ∀ i j a, a ∈ B i → ∀ b ∈ B j, w i j + a + b ∈ T) :
    ∃ X : ℕ → Finset ℝ,
      (∀ k (i j : Fin d), i.val ≤ k → j.val ≤ k → w i j ∈ space (X (k+1))) ∧
      (h 0 : ℝ) + (1/2 : ℝ) * ∑ k ∈ Finset.range d,
        ((h k : ℝ) - h (k+1)) * dimension (X (k+1)) ≤ T.card := by
  classical
  let o : Fin d := ⟨0,hd⟩
  let H := B o
  let I (k : ℕ) := Finset.univ.filter (fun i : Fin d => i.val ≤ k)
  let rows k := (I k).biUnion (fun i => (B i).image (fun b => w o i + b))
  let pins k := (I k ×ˢ I k).image (fun ij => w ij.1 ij.2)
  let X : ℕ → Finset ℝ := Nat.rec H (fun k prev => (prev ∪ rows k) ∪ pins k)
  let Y k := X k ∪ rows k
  have step k : X (k+1) = Y k ∪ pins k := rfl
  have hHX (k) : H ⊆ X k := by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih => exact ih.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have memRow (k) (i : Fin d) (hi : i ∈ I k) (b) (hb : b ∈ B i) : w o i + b ∈ space (Y k) :=
    Submodule.subset_span (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image_of_mem _ hb⟩) : w o i + b ∈ Y k)
  have memPin k (i j : Fin d) (hi : i.val ≤ k) (hj : j.val ≤ k) : w i j ∈ space (X (k+1)) := by
    apply Submodule.subset_span
    rw [step]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩)
  refine ⟨X, memPin, ?_⟩
  let p k : ℝ := (inside T (X k)).card
  have charge k : (h k : ℝ) * (dimension (X (k+1)) - dimension (X k)) ≤ p (k+1) - p k := by
    have first := adjoin_cost T (X k) (rows k) (h k) (by
      intro g hg
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      refine ⟨H.image (fun a => w o i + b + a), ?_, ?_, ?_⟩
      · intro z hz'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz'
        simpa [add_assoc, add_left_comm, add_comm] using hT o i a ha b hb
      · rw [Finset.card_image_of_injective _ (add_right_injective _), show H.card = h 0 from hc o]
        exact hord (Nat.zero_le k)
      · intro z hz'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz'
        simpa using (Submodule.subset_span (hHX k ha) : a ∈ space (X k)))
    have second := adjoin_cost T (Y k) (pins k) (h k) (by
      intro g hg
      obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hg
      have hi := (Finset.mem_product.mp hij).1
      refine ⟨(B i).image (fun a => w i j + a), ?_, ?_, ?_⟩
      · intro z hz'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz'
        simpa using hT i j a ha 0 (hz j)
      · rw [Finset.card_image_of_injective _ (add_right_injective _), hc]
        exact hord (Finset.mem_filter.mp hi).2
      · intro z hz'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz'
        have base : w o i ∈ space (Y k) := by simpa using memRow k i hi 0 (hz i)
        simpa using (space (Y k)).sub_mem (memRow k i hi a ha) base)
    change (h k : ℝ) * (dimension (Y k) - dimension (X k)) ≤
      ((inside T (Y k)).card : ℝ) - p k at first
    change (h k : ℝ) * (dimension (X (k+1)) - dimension (Y k)) ≤
      p (k+1) - (inside T (Y k)).card at second
    linarith only [first,second]
  have initial : H + H ⊆ inside T (X 0) := by
    intro z hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz'
    exact Finset.mem_filter.mpr ⟨by simpa [o, hw] using hT o o a ha b hb,
      (space H).add_mem (Submodule.subset_span ha) (Submodule.subset_span hb)⟩
  have hbase := weak_freiman_add hFreiman H (hz o)
  change (1 + dimension (X 0)/2) * (H.card : ℝ) ≤ _ at hbase
  rw [show H.card = h 0 from hc o] at hbase
  have hinit : ((H+H).card : ℝ) ≤ p 0 := by dsimp only [p]; exact_mod_cast Finset.card_le_card initial
  have hlast : p d ≤ T.card := by dsimp only [p, inside]; exact_mod_cast Finset.card_filter_le T _
  have hmono : p 0 ≤ p d := by
    have inc : inside T (X 0) ⊆ inside T (X d) := fun z hz' =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1,
        (Submodule.span_mono (hHX d)) (Finset.mem_filter.mp hz').2⟩
    dsimp only [p]
    exact_mod_cast Finset.card_le_card inc
  have sum := Finset.sum_le_sum (s := Finset.range d) (fun k _ => charge k)
  rw [Finset.sum_range_sub] at sum
  rw [sum_drops (fun k => (h k : ℝ)) (fun k => dimension (X k)) d (by simp [hend])]
  linarith only [sum, hbase, hinit, hlast, hmono]

end
end AngularRank.Reduction.Weighted
