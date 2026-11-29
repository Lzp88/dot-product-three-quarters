import AngularRank.SpecializationModel
import AngularRank.SpecializationRoot
import Mathlib.RingTheory.Algebraic.Integral

/-! # Evaluation at the rational parameters and algebraic root in Lemma 4.3 -/

namespace AngularRank.FiniteSpecialization

noncomputable section

open Polynomial

/-- At rational parameters away from B = 0, evaluation of every localized
polynomial is evaluation of a polynomial over ℚ. -/
private theorem rational_fiber {ι : Type} {B : Params ι} {t : ι → ℝ}
    (hb : MvPolynomial.aeval t B ≠ 0) (q : ι → ℚ)
    (hq : MvPolynomial.aeval (fun i => (q i : ℝ)) B ≠ 0) :
    ∃ e : ParamLocalization B →ₐ[ℚ] ℚ, ∀ (p : Polynomial (ParamLocalization B)) (β : ℝ),
      value hb p (fun i => (q i : ℝ)) β = Polynomial.aeval β (p.map e.toRingHom) := by
  let z (i : ι) : ℝ := q i
  have cast_eval (a : Params ι) : MvPolynomial.aeval z a =
      (algebraMap ℚ ℝ) (MvPolynomial.aeval q a) :=
    (MvPolynomial.comp_aeval_apply q (Algebra.ofId ℚ ℝ) a).symm
  have hq' : MvPolynomial.aeval q B ≠ 0 := fun h => hq (by rw [cast_eval, h, map_zero])
  let e := evalAt B q hq'
  have he : (evalAt B z hq).toRingHom = (algebraMap ℚ ℝ).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers B)
    apply RingHom.ext
    intro p
    change evalAt B z hq (algebraMap _ _ p) =
      (algebraMap ℚ ℝ) (evalAt B q hq' (algebraMap _ _ p))
    rw [evalAt_poly, evalAt_poly, cast_eval]
  refine ⟨e, fun p β => ?_⟩
  change (p.map (coeffAt B t hb z).toRingHom).eval β = _
  rw [coeffAt_good B t hb z hq, he, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.aeval_def]

private theorem algebraic_eval {β : ℝ} (hβ : IsAlgebraic ℚ β) (p : Polynomial ℚ) :
    IsAlgebraic ℚ (Polynomial.aeval β p) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | monomial n a =>
    simpa only [Polynomial.aeval_monomial, Algebra.smul_def] using
      (isAlgebraic_algebraMap (A := ℝ) a).mul (hβ.pow n)

/-- Specializing the model at a zero of P gives algebraic coordinates and
preserves each vanishing test through its identity Hₖ(R) = P Uₖ. -/
theorem fiber_solution {ι : Type} {B : Params ι} {t : ι → ℝ} {m s : ℕ}
    {x : Fin m → ℝ} {H : Fin s → MvPolynomial (Fin m) ℚ} {hb : MvPolynomial.aeval t B ≠ 0}
    (D : Model x H (evalAt B t hb)) (q : ι → ℚ) (β : ℝ)
    (hq : MvPolynomial.aeval (fun i => (q i : ℝ)) B ≠ 0)
    (hroot : value hb D.P (fun i => (q i : ℝ)) β = 0) :
    let y := fun i => value hb (D.R i) (fun j => (q j : ℝ)) β
    (∀ i, IsAlgebraic ℚ (y i)) ∧
      ∀ k, MvPolynomial.aeval x (H k) = 0 → MvPolynomial.aeval y (H k) = 0 := by
  let z (j : ι) : ℝ := q j
  obtain ⟨e, he⟩ := rational_fiber hb q hq
  have hβ : IsAlgebraic ℚ β :=
    ⟨D.P.map e.toRingHom, (D.monic.map e.toRingHom).ne_zero, (he D.P β).symm.trans hroot⟩
  constructor
  · intro i
    change IsAlgebraic ℚ (value hb (D.R i) (fun j => (q j : ℝ)) β)
    rw [he]
    exact algebraic_eval hβ _
  · intro k hk
    let φ := Polynomial.eval₂AlgHom (coeffAt B t hb z) β (fun _ => Commute.all ..)
    have hφ (p : Polynomial (ParamLocalization B)) : φ p = value hb p z β :=
      Polynomial.eval₂_eq_eval_map _
    calc
      MvPolynomial.aeval (fun i => value hb (D.R i) z β) (H k) =
          MvPolynomial.aeval (fun i => φ (D.R i)) (H k) := by simp only [hφ]
      _ = φ (MvPolynomial.aeval D.R (H k)) := (MvPolynomial.comp_aeval_apply D.R φ _).symm
      _ = 0 := by rw [D.identity k hk, map_mul, hφ, hroot, zero_mul]

end
end AngularRank.FiniteSpecialization
