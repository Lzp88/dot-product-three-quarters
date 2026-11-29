import AngularRank.AssemblyDefs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The monomial relations in the proof of Theorem 1.2, Section 4.4

Choose a basis of the rational logarithmic span from the cosines. Clearing the
denominators of each expansion gives an equation between ordinary monomials.
-/

namespace AngularRank.Specialization

noncomputable section

/-- The exponents of a cleared monomial equation in the proof of Theorem 1.2. -/
structure Relation (r : ℕ) where
  degree : ℕ
  positive : 0 < degree
  left : Fin r → ℕ
  right : Fin r → ℕ

/-- The difference of the two monomials to be specialized in Section 4.4. -/
def Relation.difference {r : ℕ} (R : Relation r) {A : Type*} [CommRing A] (t : A)
    (g : Fin r → A) : A :=
  t ^ R.degree * ∏ k, g k ^ R.left k - ∏ k, g k ^ R.right k

/-- On positive cosines, the monomial equation in Section 4.4 is exactly a logarithmic relation. -/
theorem Relation.difference_eq_zero_iff {r : ℕ} (R : Relation r) {t : ℝ} {g : Fin r → ℝ}
    (ht : 0 < t) (hg : ∀ k, 0 < g k) :
    R.difference t g = 0 ↔ (R.degree : ℝ) * Real.log t =
      ∑ k, ((R.right k : ℝ) - (R.left k : ℝ)) * Real.log (g k) := by
  rw [Relation.difference, sub_eq_zero, ← Real.log_injOn_pos.eq_iff
    (mul_pos (pow_pos ht _) (Finset.prod_pos fun k _ => pow_pos (hg k) _))
    (Finset.prod_pos fun k _ => pow_pos (hg k) _)]
  rw [Real.log_mul (pow_ne_zero _ ht.ne') (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hg k).ne'),
    Real.log_prod (fun k _ => pow_ne_zero _ (hg k).ne'), Real.log_prod (fun k _ => pow_ne_zero _ (hg k).ne')]
  simp only [Real.log_pow, sub_mul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith only [h]

/-- Clear the denominators of the coefficients in one rational logarithmic expansion in Section 4.4. -/
private theorem clear_denominators {r : ℕ} (q : Fin r → ℚ) :
    ∃ (N : ℕ) (z : Fin r → ℤ), 0 < N ∧ ∀ k, (N : ℝ) * (q k : ℝ) = (z k : ℝ) := by
  let D (k : Fin r) := ∏ j ∈ Finset.univ.erase k, (q j).den
  refine ⟨∏ j, (q j).den, fun k => (D k : ℤ) * (q k).num,
    Finset.prod_pos (fun k _ => (q k).den_pos), ?_⟩
  intro k
  have h : D k * (q k).den = ∏ j, (q j).den := Finset.prod_erase_mul _ _ (Finset.mem_univ k)
  rw [← h, Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  field_simp [(q k).den_ne_zero]

/-- Select basis cosines and the finite list of equations that witness their original rank in Section 4.4. -/
theorem exists_relations {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ (p : Fin (mulRank (Set.range c)) → ι) (R : ι → Relation (mulRank (Set.range c))),
      ∀ i, (R i).difference (c i) (c ∘ p) = 0 := by
  classical
  let s := Real.log '' Set.range c
  let _ : Module.Finite ℚ (Submodule.span ℚ s) :=
    Module.Finite.span_of_finite ℚ ((Set.finite_range c).image Real.log)
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ s
  have hp k : ∃ i, Real.log (c i) = v k := by
    obtain ⟨_, ⟨i, rfl⟩, he⟩ := hv k
    exact ⟨i, he⟩
  choose p hp using hp
  have hrel (i : ι) : ∃ R : Relation (mulRank (Set.range c)), R.difference (c i) (c ∘ p) = 0 := by
    have hm : Real.log (c i) ∈ Submodule.span ℚ (Set.range v) := by
      rw [hspan]
      exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hm
    obtain ⟨N, z, hN, hz⟩ := clear_denominators q
    let R : Relation (mulRank (Set.range c)) :=
      ⟨N, hN, fun k => (-(z k)).toNat, fun k => (z k).toNat⟩
    refine ⟨R, (R.difference_eq_zero_iff (hc i) (fun k => hc (p k))).mpr ?_⟩
    change (N : ℝ) * Real.log (c i) = _
    rw [← hq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hsplit : ((z k).toNat : ℝ) - ((-(z k)).toNat : ℝ) = (z k : ℝ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (z k)
    change _ = (((z k).toNat : ℝ) - ((-(z k)).toNat : ℝ)) * Real.log (c (p k))
    rw [Rat.smul_def, ← mul_assoc, hz, hsplit, hp]
  choose R hR using hrel
  exact ⟨p, R, hR⟩

/-- The preserved equations bound the rank of the specialized positive cosines in Section 4.4. -/
theorem mulRank_le_of_relations {ι : Type*} [Fintype ι] {r : ℕ} (c : ι → ℝ)
    (hc : ∀ i, 0 < c i) (p : Fin r → ι) (R : ι → Relation r)
    (hR : ∀ i, (R i).difference (c i) (c ∘ p) = 0) : mulRank (Set.range c) ≤ r := by
  classical
  let b (k : Fin r) := Real.log (c (p k))
  let _ : Module.Finite ℚ (Submodule.span ℚ (Set.range b)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range b)
  have hle : Submodule.span ℚ (Real.log '' Set.range c) ≤ Submodule.span ℚ (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hlog := ((R i).difference_eq_zero_iff (hc i) (fun k => hc (p k))).mp (hR i)
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨fun k => (((R i).right k : ℚ) - (R i).left k) / (R i).degree, ?_⟩
    have hN : ((R i).degree : ℝ) ≠ 0 := by exact_mod_cast (R i).positive.ne'
    apply mul_left_cancel₀ hN
    rw [Finset.mul_sum, hlog]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Rat.smul_def, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, b]
    field_simp
  exact (Submodule.finrank_mono hle).trans (by
    simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℚ) b)

end

end AngularRank.Specialization
