import AngularRank.WhitneyGeometry
import AngularRank.GridOccupied
import AngularRank.Forest

/-! # The finite signed forest of one grid sample, Section 6.3 -/

namespace AngularRank.Whitney
open Grid Real Set MeasureTheory
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The section's logarithmic-phase range, including both representatives of the endpoint. -/
def Valid (g : Sample) := g.1 ∈ Icc 0 w

/-- Reference phase for bounding the occupied levels in Section 6.3. -/
private def base : Sample := (0,0,0,0)

/-- The logarithmic phase changes a fixed side by a factor of at most two in Section 6.3. -/
private theorem base_sides {g : Sample} (hg : Valid g) (k : ℤ) :
    s base k ≤ s g k ∧ s g k ≤ 2 * s base k := by
  have h := exp_le_exp.mpr hg.2
  rw [w, exp_log (by norm_num)] at h
  simp only [s, side, base, exp_zero, one_mul]
  exact ⟨le_mul_of_one_le_left (by positivity) (one_le_exp hg.1), mul_le_mul_of_nonneg_right h (by positivity)⟩

/-- A finite range containing every occupied admissible level for the given signed configuration. -/
def window (X : α → ℂ) : Finset ℤ := Finset.univ.biUnion fun p : α => Finset.univ.biUnion fun q : α =>
  Finset.Icc (below base (‖X p - X q‖ / (2 * √2))) (below base (a * ‖X p‖))

omit [DecidableEq α] in
/-- Every admissible cell containing a distinct pair lies in the finite level range. -/
theorem in_window {X : α → ℂ} (hX : Function.Injective X) {g : Sample} (hg : Valid g)
    {k : ℤ} {p q : α} (hpq : p ≠ q) (ha : Admissible g k (X p)) (hl : lab g k (X p) = lab g k (X q)) :
    k ∈ window X := by
  have hd := diameter hl
  have hs := base_sides hg k
  have hpos : 0 < ‖X p - X q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hpq))
  have hR := (side_pos g k).trans_le (ha _ rfl)
  apply Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
  apply Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, ?_⟩
  apply Finset.mem_Icc.mpr
  refine ⟨below_le_of_le_side (by positivity) ((div_le_iff₀ (by positivity)).mpr ?_),
    (side_le_iff hR).mp (hs.1.trans (ha _ rfl))⟩
  nlinarith [mul_le_mul_of_nonneg_left hs.2 (sqrt_nonneg 2)]

/-- An occurrence of a signed subset in an occupied admissible geometric cell. -/
def Occurs (X : α → ℂ) (g : Sample) (k : ℤ) (A : Finset α) : Prop :=
  1 < A.card ∧ ∃ p, A = members (lab g k ∘ X) p ∧ Admissible g k (X p)

/-- All levels contributing the same node of the signed forest. -/
def levels (X : α → ℂ) (g : Sample) (A : Finset α) : Finset ℤ := by
  classical
  exact (window X).filter fun k => Occurs X g k A

omit [DecidableEq α] in
/-- Each label in a realized node recovers its whole cell and its admissibility in Section 6.3. -/
theorem occurs_cell {X : α → ℂ} {g : Sample} {k : ℤ} {A : Finset α}
    (ho : Occurs X g k A) {p : α} (hp : p ∈ A) :
    A = members (lab g k ∘ X) p ∧ Admissible g k (X p) := by
  obtain ⟨_, t, rfl, ht⟩ := ho
  have he : lab g k (X p) = lab g k (X t) := (Finset.mem_filter.mp hp).2
  exact ⟨by ext j; simp [members, Function.comp_apply, he], (adm_congr he).mpr ht⟩

/-- The Section 6.3 forest. Repeated geometric cells with the same signed subset contribute
their combined weight, as stipulated in Section 3. -/
def forest (X : α → ℂ) (pos : Finset α) (g : Sample) : SignedForest α where
  nodes := Finset.univ.filter fun A => (levels X g A).Nonempty
  positive := pos
  weight A := w * (levels X g A).card
  weight_pos A hA := mul_pos w_pos (by exact_mod_cast Finset.card_pos.mpr (Finset.mem_filter.mp hA).2)
  laminar := by
    classical
    intro A hA B hB
    by_cases h : Disjoint A B
    · exact Or.inl h
    obtain ⟨p,hp,hq⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨l,hl⟩ := (Finset.mem_filter.mp hB).2
    obtain ⟨rfl,_⟩ := occurs_cell (Finset.mem_filter.mp hk).2 hp
    obtain ⟨rfl,_⟩ := occurs_cell (Finset.mem_filter.mp hl).2 hq
    rcases le_total k l with hkl | hlk
    · exact Or.inr (Or.inl fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        nested_cells _ _ hkl (Finset.mem_filter.mp hj).2⟩)
    · exact Or.inr (Or.inr fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        nested_cells _ _ hlk (Finset.mem_filter.mp hj).2⟩)

/-- Occupancy in Section 6.3 requires at least two signed labels. -/
theorem node_card {X : α → ℂ} {pos : Finset α} {g : Sample} {A : Finset α}
    (h : A ∈ (forest X pos g).nodes) : 1 < A.card := by
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp h).2
  exact (Finset.mem_filter.mp hk).2.1

/-- The root identifier includes the level as well as the integer square coordinates. -/
def root (g : Sample) (x : ℂ) : ℤ × (ℤ × ℤ) :=
  (rootLevel g x, lab g (rootLevel g x) x)

/-- Two nonzero points share their maximal Whitney square exactly when some admissible
square contains both. This includes points in singleton Whitney cells. -/
theorem root_eq_iff {g : Sample} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    root g x = root g y ↔ ∃ k, Admissible g k x ∧ lab g k x = lab g k y := by
  constructor
  · intro h
    obtain ⟨hl,he⟩ := Prod.mk.inj h
    exact ⟨_, (root_spec g hx).1, hl ▸ he⟩
  · rintro ⟨k,ha,he⟩
    have hb := (adm_congr he).mp ha
    have same (l : ℤ) (hl : k ≤ l) := nested_cells _ _ hl he
    have h₁ := same _ ((adm_iff hx).mp ha)
    have h₂ := same _ ((adm_iff hy).mp hb)
    have hi := (adm_iff hy).mp ((adm_congr h₁).mp (root_spec g hx).1)
    have hj := (adm_iff hx).mp ((adm_congr h₂).mpr (root_spec g hy).1)
    simp only [root, le_antisymm hi hj, h₂]

/-- Labels in a common forest node share their Whitney root, as used in Lemma 6.6. -/
theorem common_root {X : α → ℂ} (hn : ∀ p, X p ≠ 0) {pos : Finset α} {g : Sample} {p q : α}
    (h : (forest X pos g).Common p q) : root g (X p) = root g (X q) := by
  obtain ⟨A,hA,hp,hq⟩ := h
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hA).2
  obtain ⟨he,ha⟩ := occurs_cell (Finset.mem_filter.mp hk).2 hp
  rw [he] at hq
  exact (root_eq_iff (hn _) (hn _)).mpr ⟨k,ha,((Finset.mem_filter.mp hq).2).symm⟩

/-- An arbitrary statistic of the nodes can be summed by occupied class or by level. -/
theorem sum_nodes (X : α → ℂ) (pos : Finset α) (g : Sample) (f : Finset α → ℝ) :
    (∑ A ∈ (forest X pos g).nodes, (forest X pos g).weight A * f A) =
      w * ∑ k ∈ window X, ∑ A : Finset α, if Occurs X g k A then f A else 0 := by
  classical
  simp only [forest, Finset.sum_filter]
  have h (A : Finset α) :
      (if (levels X g A).Nonempty then w * ((levels X g A).card : ℝ) * f A else 0) =
        w * ∑ k ∈ window X, if Occurs X g k A then f A else 0 := by
    by_cases he : (levels X g A).Nonempty
    · rw [if_pos he, ← Finset.sum_filter]
      simp [levels, mul_assoc]
    · rw [if_neg he, ← Finset.sum_filter]
      simp only [Finset.not_nonempty_iff_eq_empty] at he
      change 0 = w * ∑ _k ∈ levels X g A, f A
      simp [he]
  simp_rw [h, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The weighted depth `L^ω(x,y)` of Section 6.3 for a pair of signed labels. -/
def depth (X : α → ℂ) (g : Sample) (p q : α) : ℝ := (forest X ∅ g).M p q

/-- Section 6.3 expresses depth as the total weight of all admissible levels shared by a distinct pair. -/
theorem depth_levels (X : α → ℂ) (g : Sample) {p q : α} (hpq : p ≠ q) :
    depth X g p q = w * ∑ k ∈ window X,
      if Admissible g k (X p) ∧ lab g k (X p) = lab g k (X q) then 1 else 0 := by
  classical
  rw [depth, SignedForest.M, SignedForest.kernel_apply, sum_nodes]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  let A := members (lab g k ∘ X) p
  have hp : p ∈ A := by simp [A,members]
  have hq : q ∈ A ↔ lab g k (X p) = lab g k (X q) := by simp [A,members,eq_comm]
  rw [Finset.sum_eq_single A]
  · by_cases h : Admissible g k (X p) ∧ lab g k (X p) = lab g k (X q)
    · have hA : Occurs X g k A := ⟨Finset.one_lt_card.mpr ⟨p,hp,q,hq.mpr h.2,hpq⟩,p,rfl,h.1⟩
      simp [hA, SignedForest.ind, hp, hq.mpr h.2, h]
    · rw [if_neg h]
      by_cases hA : Occurs X g k A
      · have hq' : q ∉ A := fun hq' => h ⟨(occurs_cell hA hp).2,hq.mp hq'⟩
        simp [hA,SignedForest.ind,hq']
      · simp [hA]
  · intro B _ hB
    by_cases ho : Occurs X g k B
    · have hn : p ∉ B := fun hpB => hB (occurs_cell ho hpB).1
      simp [ho,SignedForest.ind,hn]
    · simp [ho]
  · simp

end
end AngularRank.Whitney
