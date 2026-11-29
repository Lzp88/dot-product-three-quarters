import AngularRank.GridShift
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Compatible offsets for the nested grids of Section 6.1 -/

namespace AngularRank.Grid

open MeasureTheory Measure Set
noncomputable section

/-- Section 6.1, normalized offsets modulo the side length at every integer scale. -/
def offsets : AddSubgroup (ℤ → UnitAddCircle) where
  carrier := {u | ∀ k, u k = u (k + 1) + u (k + 1)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy k
    change x k + y k = (x _ + y _) + (x _ + y _)
    rw [hx k, hy k]
    abel
  neg_mem' := by intro x hx k; change -(x k) = _; rw [hx k]; simp

instance : CompactSpace offsets := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {u : ℤ → UnitAddCircle | ∀ k, u k = u (k + 1) + u (k + 1)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun k => isClosed_eq (continuous_apply k)
    ((continuous_apply (k + 1)).add (continuous_apply (k + 1)))

instance : MeasurableSpace offsets := borel _
instance : BorelSpace offsets := ⟨rfl⟩

private def whole (G : Type*) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Section 6.1, the joint law of all the binary offsets of one coordinate. -/
def offsetLaw : Measure offsets := addHaarMeasure (whole offsets)

instance : IsProbabilityMeasure offsetLaw := ⟨addHaarMeasure_self (K₀ := whole offsets)⟩

private def eval (k : ℤ) : offsets →+ UnitAddCircle :=
  (Pi.evalAddMonoidHom _ k).comp offsets.subtype

/-- Section 6.1, continuity of the projection used to compute a single offset marginal. -/
private theorem continuous_eval (k : ℤ) : Continuous (eval k) :=
  (continuous_apply k).comp continuous_subtype_val

/-- Section 6.1, any prescribed offset extends to a compatible grid at every scale. -/
private theorem onto_eval (k : ℤ) : Function.Surjective (eval k) := by
  intro a
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  let u (j : ℤ) : ℝ := (2 : ℝ) ^ (k - j) * x
  have hu (j : ℤ) : u j = u (j + 1) + u (j + 1) := by
    dsimp [u]
    nth_rw 1 [show k - j = (k - (j + 1)) + 1 by omega]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  refine ⟨⟨fun j => (u j : UnitAddCircle), fun j => ?_⟩, ?_⟩
  · change ((u j : ℝ) : UnitAddCircle) = _
    rw [hu j, AddCircle.coe_add]
  · change ((u k : ℝ) : UnitAddCircle) = _
    simp [u]

/-- Section 6.1, evaluation of the joint offset law at any one scale is uniform. -/
theorem uniform_offset (k : ℤ) :
    MeasurePreserving (fun u : offsets => (u : ℤ → UnitAddCircle) k) offsetLaw volume := by
  have hm := (continuous_eval k).measurable
  refine ⟨hm, ?_⟩
  let ν := Measure.map (eval k) offsetLaw
  have : IsAddHaarMeasure offsetLaw := (inferInstance : IsAddHaarMeasure (addHaarMeasure _))
  have : IsAddHaarMeasure ν :=
    isAddHaarMeasure_map_of_isFiniteMeasure offsetLaw (eval k) (continuous_eval k) (onto_eval k)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map hm.aemeasurable
  have hvol : (volume : Measure UnitAddCircle) univ = 1 := by
    rw [← (UnitAddCircle.measurePreserving_mk 0).map_eq, Measure.map_apply
      (UnitAddCircle.measurePreserving_mk 0).measurable MeasurableSet.univ]
    simp
  change ν = volume
  rw [addHaarMeasure_unique ν (whole UnitAddCircle),
    addHaarMeasure_unique (volume : Measure UnitAddCircle) (whole UnitAddCircle)]
  change ν univ • _ = volume univ • _
  rw [measure_univ, hvol]

/-- Section 6.1, every finer normalized offset is determined by the offset at the coarse level. -/
theorem finer_offset (u : offsets) (k : ℤ) (j : ℕ) :
    u.val (k - j) = (2 ^ j : ℕ) • u.val k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [u.property (k - (j + 1 : ℕ)), show k - (j + 1 : ℕ) + 1 = k - j by omega, ih,
      pow_succ, Nat.mul_two, add_smul]

/-- Section 6.1, the joint law of every level below `k` is obtained by repeatedly doubling
one uniform circle coordinate. In particular this determines every finite window of the grid. -/
theorem joint_offsets_below (k : ℤ) :
    Measure.map (fun u : offsets => fun j : ℕ => u.val (k - j)) offsetLaw =
      Measure.map (fun x : UnitAddCircle => fun j : ℕ => (2 ^ j : ℕ) • x) volume := by
  have hm : Measurable (fun x : UnitAddCircle => fun j : ℕ => (2 ^ j : ℕ) • x) :=
    measurable_pi_lambda _ fun j => (continuous_id.nsmul (2 ^ j)).measurable
  rw [← (uniform_offset k).map_eq, Measure.map_map hm (uniform_offset k).measurable]
  congr 1
  funext u j
  exact finer_offset u k j

/-- Section 6.1, the representative of the normalized shift at scale `k`. -/
def shift (u : offsets) (k : ℤ) : ℝ := (AddCircle.equivIoc 1 0 (u.val k)).val

/-- Section 6.1, the side lengths for a fixed logarithmic phase. -/
def side (τ : ℝ) (k : ℤ) : ℝ := Real.exp τ * (2 : ℝ) ^ k

/-- Section 6.1, compatibility modulo one makes the increment an integer in fine-cell units. -/
private theorem shift_step (u : offsets) (k : ℤ) :
    ∃ b : ℤ, 2 * shift u (k + 1) - shift u k = b := by
  have h : (((shift u (k + 1) + shift u (k + 1) - shift u k : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add]
    simp only [shift, AddCircle.coe_equivIoc, ← u.property k, sub_self]
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  refine ⟨b, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hb
  linarith

/-- Section 6.1, the increment of physical offset in units of the fine side is a binary digit. -/
theorem binary_increment (u : offsets) (k : ℤ) :
    2 * shift u (k + 1) - shift u k = 0 ∨ 2 * shift u (k + 1) - shift u k = 1 := by
  obtain ⟨b, h⟩ := shift_step u k
  have bounds (j : ℤ) : 0 < shift u j ∧ shift u j ≤ 1 :=
    by simpa only [shift, mem_Ioc, zero_add] using (AddCircle.equivIoc 1 0 (u.val j)).property
  have h₁ : (-1 : ℝ) < b := by linarith [(bounds k).2, (bounds (k + 1)).1]
  have h₂ : (b:ℝ) < 2 := by linarith [(bounds k).1, (bounds (k + 1)).2]
  have h₃ : (-1 : ℤ) < b := by exact_mod_cast h₁
  have h₄ : b < 2 := by exact_mod_cast h₂
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp_all

/-- Section 6.1, doubling the side sends each fine interval to a unique parent.
The integer `b` accounts for the change of origin between the two levels. -/
theorem parent_cell (τ : ℝ) (u : offsets) (k : ℤ) :
    ∃ b : ℤ, ∀ x : ℝ, cell (side τ (k + 1)) (shift u (k + 1)) x =
      (cell (side τ k) (shift u k) x - b) / 2 := by
  obtain ⟨b, hb⟩ := shift_step u k
  refine ⟨b, fun x => ?_⟩
  have h : side τ (k + 1) = side τ k * 2 := by simp [side, zpow_add₀, mul_assoc]
  simp only [cell, h]
  rw [show x / (side τ k * 2) - shift u (k + 1) =
      (x / side τ k - shift u k - b) / 2 by rw [div_mul_eq_div_div]; linarith]
  rw [show (2 : ℝ) = ((2 : ℕ):ℝ) by rfl, Int.floor_div_natCast, Int.floor_sub_intCast]
  rfl

end
end AngularRank.Grid
