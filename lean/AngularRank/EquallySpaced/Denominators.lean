import AngularRank.EquallySpaced.PlaceTools
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Equally spaced directions: denominators and the discriminant

For `z` in a number field `K` of degree `d`, the product of `max(1, |z|_v)`
over the finite places is a positive integer `n`, and `z` is a root of an
integer polynomial of degree `d` with leading coefficient `± n`. With the
product formula this bounds from below the product of the differences of the
conjugates of `z`.
-/

namespace AngularRank
namespace EquallySpaced

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

/-! ### The finite part of the height -/

/-- If `n z = a` with `a` an algebraic integer and the ideal `(n, a)` has norm
`n ^ (d - 1)`, then the product of `max(1, |z|_v)` over the finite places is `n`. -/
theorem finprod_max_one_place_eq {z : K} (hz : z ≠ 0) {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K}
    (ha : (n : K) * z = a)
    (hN : (Ideal.span {(n : 𝓞 K), a}).absNorm = n ^ (Module.finrank ℚ K - 1)) :
    ∏ᶠ v : FinitePlace K, max 1 (v z) = n := by
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  -- the product over the finite places of `max (v a) (v n)`
  have h1 : (n : ℝ) ^ (Module.finrank ℚ K - 1) *
      ∏ᶠ v : FinitePlace K, max (v (a : K)) (v (n : K)) = 1 := by
    have h := absNorm_mul_finprod_finitePlace_eq_one (K := K) (x := ![a, (n : 𝓞 K)])
      (by simp [hn])
    have hI : Ideal.span (Set.range ![a, (n : 𝓞 K)]) = Ideal.span {(n : 𝓞 K), a} := by
      congr 1
      simp
    rw [hI, hN] at h
    have hsup : ∀ v : FinitePlace K,
        ⨆ i, v ((![a, (n : 𝓞 K)] i : 𝓞 K) : K) = max (v (a : K)) (v (n : K)) := by
      intro v
      refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
      · fin_cases i <;> simp
      · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
      · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp)
    simp only [hsup] at h
    exact_mod_cast h
  -- the product over the finite places of `v n`
  have h2 : ∏ᶠ v : FinitePlace K, v (n : K) = ((n : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
    rw [FinitePlace.prod_eq_inv_abs_norm hnK, Algebra.norm_natCast]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have hfac : ∀ v : FinitePlace K,
      max (v (a : K)) (v (n : K)) = v (n : K) * max 1 (v z) := by
    intro v
    rw [← ha, map_mul, mul_max_of_nonneg _ _ (apply_nonneg v _), mul_one, max_comm]
  have hfin1 : (fun v : FinitePlace K => v (n : K)).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hnK
  have hfin2 : (fun v : FinitePlace K => max 1 (v z)).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.max Function.hasFiniteMulSupport_fun_one
      (FinitePlace.hasFiniteMulSupport hz)
  simp only [hfac] at h1
  rw [finprod_mul_distrib hfin1 hfin2, h2] at h1
  have hpow : (n : ℝ) ^ Module.finrank ℚ K = (n : ℝ) ^ (Module.finrank ℚ K - 1) * n :=
    (pow_sub_one_mul hd.ne' (n : ℝ)).symm
  rw [hpow] at h1
  have hp : (0 : ℝ) < (n : ℝ) ^ (Module.finrank ℚ K - 1) := by positivity
  field_simp at h1
  linarith

/-- Under the hypotheses of `finprod_max_one_place_eq`, the finite part of the height of `z`
is `log n`. -/
theorem finHeight_eq_log {z : K} (hz : z ≠ 0) {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K}
    (ha : (n : K) * z = a)
    (hN : (Ideal.span {(n : 𝓞 K), a}).absNorm = n ^ (Module.finrank ℚ K - 1)) :
    finHeight z = Real.log n := by
  rw [← finprod_max_one_place_eq hz hn ha hN, Real.log_finprod]
  · unfold finHeight
    exact finsum_congr fun v => Real.posLog_eq_log_max_one (apply_nonneg v z)
  · intro v
    exact lt_of_lt_of_le one_pos (le_max_left _ _)

/-! ### The denominator polynomial -/

/-- Let `b` be a `ℤ`-basis of a ring `S` and `bI` a `ℤ`-basis of an ideal `I` containing the
integer `n` and the element `y`. Then the characteristic polynomial `χ` of the multiplication
by `y` satisfies `χ(nX) = det(bI over b) * h₀` for an integer polynomial `h₀`. -/
theorem exists_mul_eq_charpoly_comp {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    (b : Module.Basis ι ℤ S) (I : Ideal S) (bI : Module.Basis ι ℤ I) (n : ℤ) (y : S)
    (hn : (n : S) ∈ I) (hy : y ∈ I) :
    ∃ h₀ : ℤ[X], (LinearMap.toMatrix b b (Algebra.lmul ℤ S y)).charpoly.comp (C n * X) =
      C (b.det ((↑) ∘ bI)) * h₀ := by
  -- the inclusion of `I`, and the multiplication by an element of `I` as a map into `I`
  let incl : I →ₗ[ℤ] S := (Submodule.subtype I).restrictScalars ℤ
  let mulI : ∀ a : S, a ∈ I → (S →ₗ[ℤ] I) := fun a ha =>
    { toFun := fun x => ⟨a * x, I.mul_mem_right x ha⟩
      map_add' := fun x x' => Subtype.ext (mul_add a x x')
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c a x) }
  set Cm : Matrix ι ι ℤ := LinearMap.toMatrix bI b incl with hCm
  set Y : Matrix ι ι ℤ := LinearMap.toMatrix b bI (mulI y hy) with hY
  set A : Matrix ι ι ℤ := LinearMap.toMatrix b bI (mulI n hn) with hA
  set M : Matrix ι ι ℤ := LinearMap.toMatrix b b (Algebra.lmul ℤ S y) with hM
  have hCY : Cm * Y = M := by
    rw [hCm, hY, hM, ← LinearMap.toMatrix_comp]
    rfl
  have hCA : Cm * A = n • (1 : Matrix ι ι ℤ) := by
    rw [hCm, hA, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b, ← map_smul]
    congr 1
    ext x
    simp [incl, mulI]
  have hdet : b.det ((↑) ∘ bI) = Cm.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp [hCm, incl, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  refine ⟨((X : ℤ[X]) • A.map C - Y.map C).det, ?_⟩
  rw [hdet, RingHom.map_det, ← Matrix.det_mul, Matrix.charpoly, ← coe_compRingHom_apply,
    RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.mul_sub,
    Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, hCY, hCA]
  congr 1
  ext i j
  rw [Matrix.map_apply, coe_compRingHom_apply, Matrix.charmatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, sub_comp, C_comp]
  by_cases hij : i = j
  · simp [hij, mul_comm]
  · simp [hij]

/-- A nonzero element `z` of a number field of degree `d` has a positive integer denominator
`n` with `log n` equal to the finite part of the height of `z`: the number `n z` is an
algebraic integer, and `z` is a root of an integer polynomial of degree `d` with leading
coefficient `± n`. -/
theorem exists_denominator_polynomial {z : K} (hz : z ≠ 0) :
    ∃ (n : ℕ) (h : ℤ[X]), 0 < n ∧ finHeight z = Real.log n ∧
      IsIntegral ℤ ((n : K) * z) ∧ h.natDegree = Module.finrank ℚ K ∧
      h.leadingCoeff.natAbs = n ∧ aeval z h = 0 := by
  classical
  obtain ⟨n, hn, a, ha, hN⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow z
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  set I : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K), a} with hI
  have hnI : ((n : ℤ) : 𝓞 K) ∈ I := by
    rw [Int.cast_natCast]
    exact Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  have hI0 : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hnI
    exact hn (by exact_mod_cast hnI)
  -- integral bases of the ring of integers and of the ideal `(n, a)`
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let bI := Ideal.selfBasis b I hI0
  obtain ⟨h₀, hh₀⟩ := exists_mul_eq_charpoly_comp b I bI (n : ℤ) a hnI haI
  have hδ : (b.det ((↑) ∘ bI)).natAbs = n ^ (Module.finrank ℚ K - 1) := by
    rw [Ideal.natAbs_det_basis_change b I bI, hN]
  set δ := b.det ((↑) ∘ bI) with hδdef
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at hδ
    exact (pow_ne_zero _ hn) hδ.symm
  -- the characteristic polynomial of the multiplication by `a`
  set χ := (LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 K) a)).charpoly with hχ
  have hχmonic : χ.Monic := Matrix.charpoly_monic _
  have hχdeg : χ.natDegree = Module.finrank ℚ K := by
    rw [hχ, Matrix.charpoly_natDegree_eq_dim, ← Module.finrank_eq_card_chooseBasisIndex,
      RingOfIntegers.rank]
  have hχa : aeval a χ = 0 := Algebra.aeval_self_charpoly_lmul (R := ℤ) a
  have hq : (C (n : ℤ) * X : ℤ[X]).natDegree = 1 :=
    natDegree_C_mul_X _ (by exact_mod_cast hn)
  have hdeg : h₀.natDegree = Module.finrank ℚ K := by
    have h1 := congrArg natDegree hh₀
    rw [natDegree_comp, hq, mul_one, natDegree_C_mul hδ0, hχdeg] at h1
    exact h1.symm
  have hlead : h₀.leadingCoeff.natAbs = n := by
    have h1 := congrArg leadingCoeff hh₀
    rw [leadingCoeff_comp (by rw [hq]; exact one_ne_zero), hχmonic.leadingCoeff, one_mul,
      leadingCoeff_C_mul_X, hχdeg, leadingCoeff_mul, leadingCoeff_C] at h1
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, hδ,
      ← pow_sub_one_mul hd.ne' n] at h2
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hn) _) h2).symm
  have hroot : aeval z h₀ = 0 := by
    have h1 : aeval z (χ.comp (C (n : ℤ) * X)) = 0 := by
      have h2 : aeval z (C (n : ℤ) * X : ℤ[X]) = (a : K) := by simp [ha]
      rw [aeval_comp, h2, RingOfIntegers.coe_eq_algebraMap, aeval_algebraMap_apply, hχa, map_zero]
    rw [hh₀, map_mul, aeval_C] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (by simpa using h) hδ0
    · exact h
  exact ⟨n, h₀, Nat.pos_of_ne_zero hn, finHeight_eq_log hz hn ha hN, ha ▸ a.isIntegral_coe,
    hdeg, hlead, hroot⟩

/-! ### The differences of the conjugates -/

/-- A nonzero complex polynomial whose degree is the number of the pairwise distinct roots
`a i` is its leading coefficient times the product of the `X - a i`. -/
theorem eq_C_mul_prod_X_sub_C_of_roots {ι : Type*} [Fintype ι] {p : ℂ[X]} (hp : p ≠ 0)
    {a : ι → ℂ} (ha : Function.Injective a) (hroot : ∀ i, p.eval (a i) = 0)
    (hcard : Fintype.card ι = p.natDegree) :
    p = C p.leadingCoeff * ∏ i, (X - C (a i)) := by
  have hroots : Finset.univ.val.map a = p.roots := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Finset.univ.nodup.map ha)]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      exact (mem_roots hp).mpr (hroot i)
    · calc Multiset.card p.roots ≤ p.natDegree := card_roots' p
        _ = Fintype.card ι := hcard.symm
        _ = Multiset.card (Finset.univ.val.map a) := by simp
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
    (by rw [← hroots]; simpa using hcard)
  rw [← hroots, Multiset.map_map] at h
  exact h.symm

/-- The derivative of `ℓ ∏ (X - a i)` at the root `a j`. -/
theorem eval_derivative_C_mul_prod_X_sub_C {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ℂ)
    (a : ι → ℂ) (j : ι) :
    (derivative (C ℓ * ∏ i, (X - C (a i)))).eval (a j) =
      ℓ * ∏ i ∈ Finset.univ.erase j, (a j - a i) := by
  rw [derivative_C_mul, eval_mul, eval_C, derivative_prod_finset, eval_finsetSum]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [eval_prod]
  · intro i _ hij
    rw [eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by simp),
      zero_mul]
  · simp

/-- A lower bound for the product of the differences of the conjugates. The
diagonal terms of the double sum are `log 0 = 0`. -/
theorem sum_log_conjugate_differences_ge {z : K} (hz : z ≠ 0)
    (hinj : Function.Injective fun σ : K →+* ℂ => σ z) :
    -((2 * (Module.finrank ℚ K : ℝ) - 1) * finHeight z) ≤
      ∑ σ : K →+* ℂ, ∑ τ : K →+* ℂ, Real.log ‖σ z - τ z‖ := by
  classical
  obtain ⟨n, h, hn, hfin, -, hdeg, hlead, hroot⟩ := exists_denominator_polynomial hz
  have hd0 : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hdeg
    omega
  have hcast : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  set p : ℂ[X] := h.map (Int.castRingHom ℂ) with hp
  have hpdeg : p.natDegree = Module.finrank ℚ K := by
    rw [hp, natDegree_map_eq_of_injective hcast, hdeg]
  have hplead : p.leadingCoeff = (h.leadingCoeff : ℂ) := by
    rw [hp, leadingCoeff_map_of_injective hcast]
    rfl
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff hcast).mpr hh0
  -- an embedding commutes with integer polynomials
  have hσ : ∀ (σ : K →+* ℂ) (q : ℤ[X]),
      σ (aeval z q) = (q.map (Int.castRingHom ℂ)).eval (σ z) := by
    intro σ q
    rw [aeval_def, hom_eval₂, eval_map]
    congr 1
    exact RingHom.ext_int _ _
  have hrootσ : ∀ σ : K →+* ℂ, p.eval (σ z) = 0 := fun σ => by
    rw [hp, ← hσ, hroot, map_zero]
  -- the conjugates of `z` are all the roots of `h`
  have hfac : p = C (h.leadingCoeff : ℂ) * ∏ σ : K →+* ℂ, (X - C (σ z)) := by
    rw [← hplead]
    exact eq_C_mul_prod_X_sub_C_of_roots hp0 hinj hrootσ (by rw [Embeddings.card K ℂ, hpdeg])
  -- the value of the derivative of `h` at `z`
  set x : K := aeval z (derivative h) with hx
  have hσx : ∀ σ : K →+* ℂ,
      σ x = (h.leadingCoeff : ℂ) * ∏ τ ∈ Finset.univ.erase σ, (σ z - τ z) := by
    intro σ
    rw [hx, hσ, ← derivative_map, ← hp, hfac]
    exact eval_derivative_C_mul_prod_X_sub_C (h.leadingCoeff : ℂ) (fun τ : K →+* ℂ => τ z) σ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm : ‖(h.leadingCoeff : ℂ)‖ = n := by
    rw [Complex.norm_intCast, ← hlead, Nat.cast_natAbs, Int.cast_abs]
  have hne : ∀ σ τ : K →+* ℂ, τ ∈ Finset.univ.erase σ → ‖σ z - τ z‖ ≠ 0 := by
    intro σ τ hτ
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact fun h => (Finset.mem_erase.mp hτ).1 (hinj h).symm
  have hlog : ∀ σ : K →+* ℂ,
      Real.log ‖σ x‖ = Real.log n + ∑ τ : K →+* ℂ, Real.log ‖σ z - τ z‖ := by
    intro σ
    rw [hσx, norm_mul, norm_prod, hnorm,
      Real.log_mul hnR.ne' (Finset.prod_ne_zero_iff.mpr (hne σ)), Real.log_prod (hne σ),
      Finset.sum_erase _ (by simp)]
  have hx0 : x ≠ 0 := by
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have h1 : σ x ≠ 0 := by
      rw [hσx]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh0))
        (Finset.prod_ne_zero_iff.mpr fun τ hτ => norm_ne_zero_iff.mp (hne σ τ hτ))
    exact fun h0 => h1 (by rw [h0, map_zero])
  -- the product formula for `x`
  have hprod := sum_log_embedding_add_finsum_log_place hx0
  have hsum : ∑ σ : K →+* ℂ, Real.log ‖σ x‖ = (Module.finrank ℚ K : ℝ) * Real.log n +
      ∑ σ : K →+* ℂ, ∑ τ : K →+* ℂ, Real.log ‖σ z - τ z‖ := by
    simp only [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card K ℂ, nsmul_eq_mul]
  -- the finite places
  have hplace : ∀ v : FinitePlace K, Real.log (v x) ≤
      ((Module.finrank ℚ K : ℝ) - 1) * Real.posLog (v z) := by
    intro v
    have hvx : 0 < v x := FinitePlace.pos_iff.mpr hx0
    have h1 : v x ≤ max 1 (v z) ^ (Module.finrank ℚ K - 1) :=
      (place_aeval_le v z (derivative h)).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hdeg ▸ natDegree_derivative_le h))
    calc Real.log (v x) ≤ Real.log (max 1 (v z) ^ (Module.finrank ℚ K - 1)) :=
          Real.log_le_log hvx h1
      _ = ((Module.finrank ℚ K : ℝ) - 1) * Real.posLog (v z) := by
          rw [Real.log_pow, Real.posLog_eq_log_max_one (apply_nonneg v z), Nat.cast_pred hd0]
  have hfinsum : ∑ᶠ v : FinitePlace K, Real.log (v x) ≤
      ((Module.finrank ℚ K : ℝ) - 1) * finHeight z := by
    unfold finHeight
    rw [mul_finsum' _ _ (finite_support_posLog_place hz)]
    refine finsum_le_finsum' (finite_support_log_place hx0) ?_ hplace
    exact (finite_support_posLog_place hz).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      exact right_ne_zero_of_mul hv
  rw [hfin] at hfinsum ⊢
  nlinarith [hsum, hprod, hfinsum]

end EquallySpaced
end AngularRank
