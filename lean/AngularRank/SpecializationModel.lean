import AngularRank.SpecializationDenominators
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Separable

/-! # The polynomial identities over one localization in Lemma 4.3 -/

namespace AngularRank.FiniteSpecialization

noncomputable section

open Polynomial

/-- The minimal polynomial, coordinate polynomials, and exact quotients of Lemma 4.3.
The coefficient map evaluates the parameters at the original tuple. -/
structure Model {A : Type} [CommRing A] [Algebra ℚ A] {m s : ℕ}
    (x : Fin m → ℝ) (H : Fin s → MvPolynomial (Fin m) ℚ) (f : A →ₐ[ℚ] ℝ) where
  α : ℝ
  P : Polynomial A
  R : Fin m → Polynomial A
  U : Fin s → Polynomial A
  monic : P.Monic
  sep : (P.map f.toRingHom).Separable
  root : (P.map f.toRingHom).eval α = 0
  coord : ∀ i, ((R i).map f.toRingHom).eval α = x i
  identity : ∀ k, MvPolynomial.aeval x (H k) = 0 → MvPolynomial.aeval R (H k) = P * U k

/-- Substitution into a rational polynomial commutes with mapping univariate coefficients. -/
theorem map_subst {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ A] [Algebra ℚ L]
    (f : A →ₐ[ℚ] L) {m : ℕ} (R : Fin m → Polynomial A) (H : MvPolynomial (Fin m) ℚ) :
    (MvPolynomial.aeval R H).map f.toRingHom =
      MvPolynomial.aeval (fun i => (R i).map f.toRingHom) H :=
  MvPolynomial.comp_aeval_apply R (Polynomial.mapAlgHom f) H

/-- Descend all the data and quotient identities to ℚ[T,1/B] simultaneously. -/
theorem localize_model {A ι : Type} [Field A] [Algebra ℚ A] {m s : ℕ}
    {x : Fin m → ℝ} {H : Fin s → MvPolynomial (Fin m) ℚ} {f : A →ₐ[ℚ] ℝ}
    (D : Model x H f) (t : ι → ℝ) (ht : AlgebraicIndependent ℚ t)
    (hF : ∀ a, f a ∈ IntermediateField.adjoin ℚ (Set.range t)) :
    ∃ (B : Params ι) (hb : MvPolynomial.aeval t B ≠ 0), Nonempty (Model x H (evalAt B t hb)) := by
  classical
  let polys := insert D.P (Finset.univ.image D.R ∪ Finset.univ.image D.U)
  let S := (polys.biUnion Polynomial.coeffs).image f
  obtain ⟨B,hb,hB⟩ := common_denominator t S (by
    intro a ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    exact hF c)
  let e := evalAt B t hb
  have hinj := evalAt_injective ht B hb
  have lift (p : Polynomial A) (hp : p ∈ polys) :
      ∃ q : Polynomial (ParamLocalization B), q.map e.toRingHom = p.map f.toRingHom := by
    apply (Polynomial.mem_lifts _).mp
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    rw [Polynomial.coeff_map]
    by_cases hn : p.coeff n = 0
    · exact ⟨0, by simp [hn]⟩
    · exact hB _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
        ⟨p, hp, Polynomial.coeff_mem_coeffs hn⟩))
  obtain ⟨P,hP⟩ := lift D.P (Finset.mem_insert_self ..)
  have hR (i : Fin m) := lift (D.R i) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hU (k : Fin s) := lift (D.U k) (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  choose R hR using hR
  choose U hU using hU
  refine ⟨B,hb,⟨⟨D.α, P, R, U, ?_, hP ▸ D.sep, hP ▸ D.root, ?_, ?_⟩⟩⟩
  · apply Polynomial.monic_of_injective (f := e.toRingHom) hinj
    rw [hP]
    exact D.monic.map f.toRingHom
  · intro i
    rw [show evalAt B t hb = e from rfl, hR i]
    exact D.coord i
  · intro k hk
    apply Polynomial.map_injective e.toRingHom hinj
    rw [map_subst, Polynomial.map_mul, hP, hU, ← Polynomial.map_mul, ← D.identity k hk, map_subst]
    simp_rw [hR]

end
end AngularRank.FiniteSpecialization
