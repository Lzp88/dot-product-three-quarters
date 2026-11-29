import AngularRank.RealDefs
import AngularRank.CosineRelations
import AngularRank.Places
import Mathlib.Tactic.FinCases

/-! # Exact specialization of the real configuration in Section 4.4

The two coordinates of each vector are the only polynomial variables.
All cosines and all basis cosines are dot-product polynomials in those variables.
The finite list below encodes both the closed lower endpoint and the strict upper endpoint.
-/

namespace AngularRank.Specialization

open MvPolynomial
noncomputable section

private abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

private def dot {n : ℕ} {A : Type*} [CommRing A] (x y : Fin n → A) (p : Pair n) : A :=
  x p.1.1 * x p.1.2 + y p.1.1 * y p.1.2

/-- The values indexed by distinct ordered pairs form the cosine set of Section 4.4. -/
private theorem range_dot {n : ℕ} (x y : Fin n → ℝ) :
    Set.range (dot x y) = cosineSet (RingHom.id ℝ) x y := by
  ext t
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.1, p.1.2, p.2, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨⟨(i, j), hij⟩, rfl⟩

private def SameSign (a b : ℝ) : Prop :=
  (a = 0 → b = 0) ∧ (0 < a → 0 < b) ∧ (a < 0 → b < 0)

/-- Lemma 4.3 applied in the whole space, with both finite index types enumerated by finite ordinals. -/
private theorem specialize {ι κ : Type} [Fintype ι] [Fintype κ] (hS : SpecializationLemma)
    (u : ι → ℝ) (P : κ → MvPolynomial ι ℚ) :
    ∃ v : ι → ℝ, (∀ i, IsAlgebraic ℚ (v i)) ∧
      ∀ k, SameSign (aeval u (P k)) (aeval v (P k)) := by
  let e := Fintype.equivFin ι
  let d := Fintype.equivFin κ
  obtain ⟨w, _, hw, hP⟩ := hS _ _ (u ∘ e.symm)
    (fun k => rename e (P (d.symm k))) Set.univ Filter.univ_mem
  refine ⟨w ∘ e, fun i => hw (e i), fun k => ?_⟩
  have he : (u ∘ e.symm) ∘ e = u := by ext i; simp
  simpa only [SameSign, d.symm_apply_apply, aeval_rename, he] using hP (d k)

private abbrev Tests (n : ℕ) := Fin n ⊕ (Pair n × Fin 4)

/-- The unit equations and the four polynomials per pair in the proof of Theorem 1.2. -/
private def tests {n r : ℕ} {A : Type*} [CommRing A] (x y : Fin n → A)
    (p : Fin r → Pair n) (R : Pair n → Relation r) : Tests n → A :=
  Sum.elim (fun i => x i ^ 2 + y i ^ 2 - 1) (fun ⟨i, k⟩ =>
    ![dot x y i, 1 - dot x y i, 4 * dot x y i ^ 2 - 3,
      (R i).difference (dot x y i) (dot x y ∘ p)] k)

/-- Evaluating the rational test polynomials gives precisely the expressions in Section 4.4. -/
private theorem eval_tests {n r : ℕ} (t : Fin n ⊕ Fin n → ℝ)
    (p : Fin r → Pair n) (R : Pair n → Relation r) (k : Tests n) :
    aeval t (tests (fun i => X (R := ℚ) (Sum.inl i)) (fun i => X (Sum.inr i)) p R k) =
      tests (fun i => t (.inl i)) (fun i => t (.inr i)) p R k := by
  rcases k with i | ⟨j, k⟩
  · simp [tests]
  · fin_cases k <;> simp [tests, dot, Relation.difference]

/-- The specialized unit vectors in the proof of Theorem 1.2 have algebraic coordinates,
satisfy the same band, and have cosine rank at most the original rank. -/
theorem algebraic_configuration {n : ℕ} (hS : SpecializationLemma) (x y : Fin n → ℝ)
    (h : BandConfiguration (RingHom.id ℝ) x y) :
    ∃ x' y' : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (x' i)) ∧ (∀ i, IsAlgebraic ℚ (y' i)) ∧
      BandConfiguration (RingHom.id ℝ) x' y' ∧
      mulRank (cosineSet (RingHom.id ℝ) x' y') ≤ mulRank (cosineSet (RingHom.id ℝ) x y) := by
  classical
  let c := dot x y
  have hc (i : Pair n) : 0 < c i := h.cos_pos i.2
  obtain ⟨p, R, hR⟩ := exists_relations c hc
  let u := Sum.elim x y
  obtain ⟨v, hv, hsign⟩ := specialize hS u
    (tests (fun i => X (R := ℚ) (Sum.inl i)) (fun i => X (Sum.inr i)) p R)
  let x' (i : Fin n) := v (.inl i)
  let y' (i : Fin n) := v (.inr i)
  let c' := dot x' y'
  have sign (k : Tests n) : SameSign (tests x y p R k) (tests x' y' p R k) := by
    simpa only [eval_tests, u, Sum.elim_inl, Sum.elim_inr, x', y'] using hsign k
  have hc' (i : Pair n) : 0 < c' i := (sign (.inr (i, 0))).2.1 (hc i)
  refine ⟨x', y', fun i => hv (.inl i), fun i => hv (.inr i), ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact sub_eq_zero.mp ((sign (.inl i)).1 (sub_eq_zero.mpr (h.unit i)))
  · intro i j hij
    let q : Pair n := ⟨(i, j), hij⟩
    obtain ⟨hlo, hhi⟩ := h.band i j hij
    change √3 / 2 ≤ c q at hlo
    change c q < 1 at hhi
    change √3 / 2 ≤ c' q ∧ c' q < 1
    have hstrict : 0 < 1 - c' q := (sign (.inr (q, 1))).2.1 (sub_pos.mpr hhi)
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ √3 / 2) (hc q).le).2 hlo
    have hfour : 0 ≤ 4 * (c q) ^ 2 - 3 := by nlinarith only [hsq, hsqrt]
    have hfour' : 0 ≤ 4 * (c' q) ^ 2 - 3 := by
      rcases hfour.eq_or_lt with he | hp
      · exact ((sign (.inr (q, 2))).1 he.symm).ge
      · exact ((sign (.inr (q, 2))).2.1 hp).le
    refine ⟨(sq_le_sq₀ (by positivity) (hc' q).le).1 ?_, sub_pos.mp hstrict⟩
    nlinarith only [hsqrt, hfour']
  · rw [← range_dot, ← range_dot x y]
    exact mulRank_le_of_relations c' hc' p R (fun i => (sign (.inr (i, 3))).1 (hR i))

/-- The algebraic coordinates obtained in Section 4.4 lie in the number field they generate,
and its inclusion into the reals preserves their band and their cosine set. -/
theorem coordinate_field {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, IsAlgebraic ℚ (x i))
    (hy : ∀ i, IsAlgebraic ℚ (y i)) (h : BandConfiguration (RingHom.id ℝ) x y) :
    ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ ∃ X Y : Fin n → K,
      BandConfiguration K.val.toRingHom X Y ∧ cosineSet K.val.toRingHom X Y = cosineSet (RingHom.id ℝ) x y := by
  let s := Set.range x ∪ Set.range y
  let K := IntermediateField.adjoin ℚ s
  let _ : Finite s := ((Set.finite_range x).union (Set.finite_range y)).to_subtype
  have hint (t : ℝ) (ht : t ∈ s) : IsIntegral ℚ t := by
    rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hx i).isIntegral
    · exact (hy i).isIntegral
  let _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hint
  let X (i : Fin n) : K := ⟨x i, IntermediateField.subset_adjoin ℚ s (Or.inl ⟨i, rfl⟩)⟩
  let Y (i : Fin n) : K := ⟨y i, IntermediateField.subset_adjoin ℚ s (Or.inr ⟨i, rfl⟩)⟩
  exact ⟨K, NumberField.of_module_finite ℚ K, X, Y, ⟨fun i => Subtype.ext (h.unit i), h.band⟩, rfl⟩

end

end AngularRank.Specialization
