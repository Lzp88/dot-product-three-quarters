import AngularRank.SpecializationModel
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.PrimitiveElement

/-! # The transcendence basis and primitive element of Lemma 4.3 -/

namespace AngularRank.FiniteSpecialization

noncomputable section

open Polynomial

/-- Present the coordinate field over a finite transcendence basis. The minimal polynomial
divides each substituted equation, and one denominator suffices for all the quotients. -/
theorem exists_local_model {m s : ℕ} (x : Fin m → ℝ) (H : Fin s → MvPolynomial (Fin m) ℚ) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → ℝ) (B : Params ι) (hb : MvPolynomial.aeval t B ≠ 0),
      Nonempty (Model x H (evalAt B t hb)) := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let _ : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  obtain ⟨I, ht⟩ := exists_finset_isTranscendenceBasis ℚ K
  let t : I → K := Subtype.val
  let F := IntermediateField.adjoin ℚ (Set.range t)
  let _ : Algebra.IsAlgebraic F K := ht.isAlgebraic_field
  let _ : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp ℚ F K
  let _ : Module.Finite F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  let P := minpoly F α
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have htop := (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mp hα
  rw [Algebra.adjoin_singleton_eq_range_aeval] at htop
  let X (i : Fin m) : K := ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have hrepr (i : Fin m) : ∃ R : Polynomial F, Polynomial.aeval α R = X i := by
    change X i ∈ (Polynomial.aeval (R := F) α).range
    rw [htop]
    trivial
  choose R hR using hrepr
  let f : F →ₐ[ℚ] ℝ := K.val.comp F.val
  have toReal (p : Polynomial F) : (p.map f.toRingHom).eval (α : ℝ) = K.val (Polynomial.aeval α p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.aeval_monomial,
        map_mul, map_pow]
      rfl
  have hdvd (k : Fin s) (hk : MvPolynomial.aeval x (H k) = 0) :
      P ∣ MvPolynomial.aeval R (H k) := by
    apply minpoly.dvd
    let ψ := (Polynomial.aeval (R := F) α).restrictScalars ℚ
    change ψ (MvPolynomial.aeval R (H k)) = 0
    rw [MvPolynomial.comp_aeval_apply]
    apply K.val.injective
    calc
      K.val (MvPolynomial.aeval (fun i => ψ (R i)) (H k)) =
          MvPolynomial.aeval (fun i => K.val (ψ (R i))) (H k) :=
        MvPolynomial.comp_aeval_apply _ K.val _
      _ = 0 := by
        have hx (i : Fin m) : K.val (ψ (R i)) = x i := congrArg K.val (hR i)
        simpa only [hx] using hk
      _ = K.val 0 := (map_zero _).symm
  have hquot k : ∃ U : Polynomial F, MvPolynomial.aeval x (H k) = 0 →
      MvPolynomial.aeval R (H k) = P * U := by
    by_cases hk : MvPolynomial.aeval x (H k) = 0
    · obtain ⟨u,hu⟩ := hdvd k hk
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose U hU using hquot
  have hsep : P.Separable := Algebra.IsSeparable.isSeparable F α
  let D : Model x H f := {
    α := α, P := P, R := R, U := U, monic := minpoly.monic hint, sep := hsep.map
    root := by rw [toReal]; simp [P]
    coord := fun i => (toReal _).trans (congrArg K.val (hR i))
    identity := hU }
  let tr := K.val ∘ t
  have htr : AlgebraicIndependent ℚ tr := ht.1.map K.val.injective.injOn
  have hfield (a : F) : f a ∈ IntermediateField.adjoin ℚ (Set.range tr) := by
    rw [show Set.range tr = K.val '' Set.range t from Set.range_comp ..,
      ← IntermediateField.adjoin_map]
    exact ⟨a.val, a.property, rfl⟩
  exact ⟨I, inferInstance, tr, localize_model D tr htr hfield⟩

end
end AngularRank.FiniteSpecialization
