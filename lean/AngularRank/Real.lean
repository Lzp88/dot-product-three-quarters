import AngularRank.RealDefs
import AngularRank.Assembly
import AngularRank.Specialization

/-!
# The angular rank theorem

Section 4.4 of the paper: the passage from algebraic coordinates to arbitrary
real unit vectors, and Theorem 1.2 in its original form, with the angles of
the vectors.
-/

namespace AngularRank

noncomputable section

/-- **The angular rank theorem for real unit vectors in the band (Section
4.4).** Assume Theorems 4.1 and 4.2 of the paper, Auerbach's lemma and
Lemma 4.3. Let `(x_i, y_i)`, `i < n`, be `n ≥ 2` real unit vectors whose
pairwise cosines lie in `[√3/2, 1)`. Then `n ≤ 28 C₁ C₂ ρ²`, where `ρ` is the
multiplicative rank of the cosines. -/
theorem angular_rank_band {C : ℝ}
    (hAuerbach : AuerbachLemma)
    (hFinite : FinitePlaceCertificates)
    (hInfinite : InfinitePlaceCertificates C)
    (hSpecialization : SpecializationLemma)
    {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ)
    (hconf : BandConfiguration (RingHom.id ℝ) x y) :
    (n : ℝ) ≤ 28 * max (5 / 2) C * max 6 C *
      (mulRank (cosineSet (RingHom.id ℝ) x y) : ℝ) ^ 2 := by
  obtain ⟨x', y', hx', hy', hband, hrank⟩ :=
    Specialization.algebraic_configuration hSpecialization x y hconf
  obtain ⟨K, hK, X, Y, hconfK, hcos⟩ := Specialization.coordinate_field x' y' hx' hy' hband
  let _ : NumberField K := hK
  have h := angular_rank_algebraic hAuerbach hFinite hInfinite hn K.val.toRingHom X Y hconfK
  rw [hcos] at h
  have hr : (mulRank (cosineSet (RingHom.id ℝ) x' y') : ℝ) ≤
      mulRank (cosineSet (RingHom.id ℝ) x y) := by exact_mod_cast hrank
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2) (by positivity))

/-- **Theorem 1.2 (angular rank theorem).** Assume Theorems 4.1 and 4.2 of
the paper, Auerbach's lemma and Lemma 4.3. Let `u_i = (cos θ_i, sin θ_i)`,
`i < n`, be `n ≥ 2` distinct unit vectors whose angles lie in an interval of
width `π/6`, and let `ρ` be the multiplicative rank of the cosines
`u_i · u_j = cos (θ_i - θ_j)`, `i ≠ j`. Then `n ≤ 28 C₁ C₂ ρ²`, with
`C₁ = max (5/2) C` and `C₂ = max 6 C`. -/
theorem angular_rank {C : ℝ}
    (hAuerbach : AuerbachLemma)
    (hFinite : FinitePlaceCertificates)
    (hInfinite : InfinitePlaceCertificates C)
    (hSpecialization : SpecializationLemma)
    {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ) (a : ℝ)
    (hdistinct : Function.Injective θ)
    (harc : ∀ i, a ≤ θ i ∧ θ i ≤ a + Real.pi / 6) :
    (n : ℝ) ≤ 28 * max (5 / 2) C * max 6 C *
      (mulRank (angleCosineSet θ) : ℝ) ^ 2 := by
  let x (i : Fin n) := Real.cos (θ i)
  let y (i : Fin n) := Real.sin (θ i)
  have hcos (i j : Fin n) : cosL x y i j = Real.cos (θ i - θ j) := (Real.cos_sub _ _).symm
  have hband : BandConfiguration (RingHom.id ℝ) x y := by
    refine ⟨fun i => Real.cos_sq_add_sin_sq _, ?_⟩
    intro i j hij
    have hpos : 0 < |θ i - θ j| := abs_pos.mpr (sub_ne_zero.mpr (hdistinct.ne hij))
    have hwidth : |θ i - θ j| ≤ Real.pi / 6 := by
      apply abs_le.mpr
      constructor <;> linarith [(harc i).1, (harc i).2, (harc j).1, (harc j).2]
    have hπ : Real.pi / 6 ≤ Real.pi := by linarith [Real.pi_pos]
    change √3 / 2 ≤ cosL x y i j ∧ cosL x y i j < 1
    rw [hcos, ← Real.cos_abs, ← Real.cos_pi_div_six]
    refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi hpos.le hπ hwidth, ?_⟩
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (hwidth.trans hπ) hpos
  have hset : cosineSet (RingHom.id ℝ) x y = angleCosineSet θ := by
    ext t
    simp only [cosineSet, angleCosineSet, Set.mem_ofPred_eq, RingHom.id_apply, hcos]
  simpa only [hset] using angular_rank_band hAuerbach hFinite hInfinite hSpecialization hn x y hband

end

end AngularRank
