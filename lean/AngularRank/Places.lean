import AngularRank.AssemblyDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The places in Sections 4.1 and 4.3

The band gives a lower bound on the logarithmic gap at the real embedding.
Display (16) identifies both local matrices at a complex embedding.
The logarithmic product formula sums the contributions away from the real embedding.
-/

namespace AngularRank

open NumberField

noncomputable section

variable {L : Type*} [Field L] {n : ℕ} {σ₀ : L →+* ℝ} {x y : Fin n → L}

namespace BandConfiguration

variable (h : BandConfiguration σ₀ x y) {i j : Fin n}
include h

/-- The angular band in Section 4 makes every off-diagonal cosine positive at the real embedding. -/
theorem cos_pos (hij : i ≠ j) : 0 < σ₀ (cosL x y i j) :=
  lt_of_lt_of_le (by positivity : 0 < Real.sqrt 3 / 2) (h.band i j hij).1

/-- The cosines used in the product formula (15) are nonzero in the field. -/
theorem cos_ne_zero (hij : i ≠ j) : cosL x y i j ≠ 0 := by
  intro hz
  simpa [hz] using h.cos_pos hij

/-- The unit-vector identity used to bound the real term in “The gap” in Section 4.3. -/
theorem det_sq (i j : Fin n) : σ₀ (detL x y i j) ^ 2 = 1 - σ₀ (cosL x y i j) ^ 2 := by
  have hc : detL x y i j ^ 2 + cosL x y i j ^ 2 = 1 := calc
    _ = (x i ^ 2 + y i ^ 2) * (x j ^ 2 + y j ^ 2) := by unfold detL cosL; ring
    _ = _ := by rw [h.unit, h.unit, one_mul]
  have := congrArg σ₀ hc
  simp only [map_add, map_pow, map_one] at this
  linarith

/-- The determinants in the denominators of Section 4.3, display (17), are nonzero. -/
theorem det_ne_zero (hij : i ≠ j) : detL x y i j ≠ 0 := by
  have hc := (sq_lt_sq₀ (h.cos_pos hij).le (by norm_num : (0 : ℝ) ≤ 1)).2 (h.band i j hij).2
  intro hz
  have hd := h.det_sq i j
  rw [hz, map_zero] at hd
  linarith

/-- The angular band bounds the entries of F in display (15). -/
theorem neg_log_cos_bounds (hij : i ≠ j) :
    0 ≤ -Real.log (σ₀ (cosL x y i j)) ∧ -Real.log (σ₀ (cosL x y i j)) ≤ Real.log (2 / √3) := by
  refine ⟨neg_nonneg.mpr (Real.log_nonpos (h.cos_pos hij).le (h.band i j hij).2.le), ?_⟩
  rw [← Real.log_inv, inv_eq_one_div]
  apply Real.log_le_log (one_div_pos.mpr (h.cos_pos hij))
  exact (div_le_div_iff₀ (h.cos_pos hij) (by positivity)).2 (by linarith [(h.band i j hij).1])

/-- The lower bound at the real embedding in “The gap” in Section 4.3. -/
theorem log_cos_div_abs_det_ge (hij : i ≠ j) :
    (1 / 2 : ℝ) * Real.log 3 ≤ Real.log (σ₀ (cosL x y i j) / |σ₀ (detL x y i j)|) := by
  have hlo := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt 3 / 2) (h.cos_pos hij).le).2
    (h.band i j hij).1
  have hd : |σ₀ (detL x y i j)| ≤ 1 / 2 := abs_le_of_sq_le_sq
    (by nlinarith only [h.det_sq i j, hlo, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) (by norm_num)
  calc
    _ = Real.log (√3) := by rw [Real.log_sqrt (by norm_num)]; ring
    _ ≤ _ := Real.log_le_log (by positivity) ((le_div_iff₀
      (abs_pos.mpr ((map_ne_zero σ₀).mpr (h.det_ne_zero hij)))).2 (by
        linarith only [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 3), (h.band i j hij).1]))

end BandConfiguration

/-- The constants in “The gap” of Section 4.3 permit the choice `b = 1`. -/
theorem band_gap_constants : 0 < (1 / 2 : ℝ) * Real.log 3 ∧
    Real.log (2 / √3) ≤ (1 / 2 : ℝ) * Real.log 3 := by
  have h₃ : (0 : ℝ) < √3 := by positivity
  constructor
  · exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · calc
      _ ≤ Real.log (√3) := Real.log_le_log (div_pos (by norm_num) h₃)
        ((div_le_iff₀ h₃).2 (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]))
      _ = _ := by rw [Real.log_sqrt (by norm_num)]; ring

/-- The complex coordinate and its square in display (16). -/
def embeddingZeta (φ : L →+* ℂ) (x y : Fin n → L) (i : Fin n) : ℂ :=
  φ (x i) + Complex.I * φ (y i)

def embeddingZ (φ : L →+* ℂ) (x y : Fin n → L) (i : Fin n) : ℂ :=
  embeddingZeta φ x y i ^ 2

namespace BandConfiguration

variable (h : BandConfiguration σ₀ x y) (φ : L →+* ℂ)
include h
local notation "u" => embeddingZeta φ x y
local notation "z" => embeddingZ φ x y

/-- The reciprocal identity for the complex coordinate preceding display (16). -/
private theorem zeta_mul (i : Fin n) : u i * (φ (x i) - Complex.I * φ (y i)) = 1 := by
  have hu := congrArg φ (h.unit i)
  simp only [map_add, map_pow, map_one] at hu
  unfold embeddingZeta
  linear_combination hu - φ (y i) ^ 2 * Complex.I_sq

/-- The nonzero squared coordinates used after display (16). -/
theorem embeddingZ_ne_zero (i : Fin n) : z i ≠ 0 := by
  apply pow_ne_zero
  exact left_ne_zero_of_mul_eq_one (h.zeta_mul φ i)

/-- Display (16) after clearing the common nonzero denominator. -/
theorem embeddingZ_sum_sub (i j : Fin n) :
    z i + z j = 2 * u i * u j * φ (cosL x y i j) ∧
    z i - z j = -Complex.I * (2 * u i * u j) * φ (detL x y i j) := by
  let t k := φ (x k) - Complex.I * φ (y k)
  have ht (k) : u k * t k = 1 := h.zeta_mul φ k
  have hp : u i * t j + u j * t i = 2 * φ (cosL x y i j) := by
    simp only [embeddingZeta, t, cosL, map_add, map_mul]
    linear_combination -2 * φ (y i) * φ (y j) * Complex.I_sq
  have hm : u i * t j - u j * t i = -Complex.I * 2 * φ (detL x y i j) := by
    simp only [embeddingZeta, t, detL, map_sub, map_mul]
    ring
  change u i ^ 2 + u j ^ 2 = _ ∧ u i ^ 2 - u j ^ 2 = _
  constructor
  · linear_combination u i * u j * hp - u i ^ 2 * ht j - u j ^ 2 * ht i
  · linear_combination u i * u j * hm - u i ^ 2 * ht j + u j ^ 2 * ht i

/-- The two quotient identities in display (16). -/
theorem embeddingZ_formulas (i j : Fin n) :
    φ (cosL x y i j) = (z i + z j) / (2 * u i * u j) ∧
    φ (detL x y i j) = Complex.I * (z i - z j) / (2 * u i * u j) := by
  have hu (k) : u k ≠ 0 := left_ne_zero_of_mul_eq_one (h.zeta_mul φ k)
  have hd := mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hu i)) (hu j)
  obtain ⟨hp, hm⟩ := h.embeddingZ_sum_sub φ i j
  constructor
  · rw [eq_div_iff hd, hp, mul_comm]
  · rw [eq_div_iff hd, hm]
    linear_combination (2 * u i * u j * φ (detL x y i j)) * Complex.I_sq

/-- The pairwise distinctness conditions after display (16), in the form required by Theorem 4.2. -/
theorem embeddingZ_distinct {i j : Fin n} (hij : i ≠ j) : z i ≠ z j ∧ z i ≠ -z j := by
  obtain ⟨hp, hm⟩ := h.embeddingZ_sum_sub φ i j
  have hu (k) : u k ≠ 0 := left_ne_zero_of_mul_eq_one (h.zeta_mul φ k)
  have hcos := (map_ne_zero φ).mpr (h.cos_ne_zero hij)
  have hdet := (map_ne_zero φ).mpr (h.det_ne_zero hij)
  constructor
  · intro he
    rw [he, sub_self] at hm
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (mul_ne_zero (mul_ne_zero (by norm_num) (hu i)) (hu j))) hdet) hm.symm
  · intro he
    rw [he, neg_add_cancel] at hp
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hu i)) (hu j)) hcos) hp.symm

/-- The distinctness of the entire family of signed points after display (16). -/
theorem embeddingZ_signed_injective :
    Function.Injective (Sum.elim z (fun i => -z i)) := by
  have hi : Function.Injective z := by
    intro i j he
    by_contra hij
    exact (h.embeddingZ_distinct φ hij).1 he
  have hc (i j : Fin n) : z i ≠ -z j := by
    by_cases hij : i = j
    · subst j
      intro he
      apply h.embeddingZ_ne_zero φ i
      linear_combination (1 / 2 : ℂ) * he
    · exact (h.embeddingZ_distinct φ hij).2
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (hi he)
  · exact (hc i j he).elim
  · exact (hc j i he.symm).elim
  · exact congrArg Sum.inr (hi (neg_inj.mp he))

/-- The formula for the local cosine matrix immediately following display (16). -/
theorem planarW_embeddingZ {i j : Fin n} (hij : i ≠ j) :
    planarW z i j = -Real.log ‖φ (cosL x y i j)‖ := by
  have hu (k) : ‖u k‖ ≠ 0 := norm_ne_zero_iff.mpr (left_ne_zero_of_mul_eq_one (h.zeta_mul φ k))
  have hc := norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr (h.cos_ne_zero hij))
  have hs : √(‖z i‖ * ‖z j‖) = ‖u i‖ * ‖u j‖ := by
    rw [embeddingZ, embeddingZ, norm_pow, norm_pow, ← mul_pow, Real.sqrt_sq]
    positivity
  rw [planarW, if_neg hij, hs, (h.embeddingZ_sum_sub φ i j).1, norm_mul, norm_mul, norm_mul,
    ← Real.log_inv]
  congr 1
  norm_num
  field_simp
  exact div_self (mul_ne_zero (hu i) (hu j))

/-- The last identity in display (16). -/
theorem norm_embeddingZ_ratio {i j : Fin n} (hij : i ≠ j) :
    ‖φ (cosL x y i j) / φ (detL x y i j)‖ = ‖z i + z j‖ / ‖z i - z j‖ := by
  have hu (k) : ‖u k‖ ≠ 0 := norm_ne_zero_iff.mpr (left_ne_zero_of_mul_eq_one (h.zeta_mul φ k))
  have hd := norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr (h.det_ne_zero hij))
  obtain ⟨hp, hm⟩ := h.embeddingZ_sum_sub φ i j
  rw [norm_div, hp, hm]
  symm
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
  norm_num
  field_simp
  exact (div_eq_iff (mul_ne_zero (hu i) (hu j))).2 (mul_comm _ _)

/-- Display (16) in the logarithmic form used for the infinite corrections in display (17). -/
theorem log_embeddingZ_ratio {i j : Fin n} (hij : i ≠ j) :
    Real.log (‖z i + z j‖ / ‖z i - z j‖) =
      Real.log ‖φ (cosL x y i j)‖ - Real.log ‖φ (detL x y i j)‖ := by
  rw [← h.norm_embeddingZ_ratio φ hij, norm_div, Real.log_div
    (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr (h.cos_ne_zero hij)))
    (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr (h.det_ne_zero hij)))]

end BandConfiguration

section ProductFormula

/-- The infinite place of the specified real embedding. -/
def distinguishedPlace (σ₀ : L →+* ℝ) : InfinitePlace L :=
  InfinitePlace.mk (Complex.ofRealHom.comp σ₀)

/-- The distinguished embedding in Section 4.1 defines a real infinite place. -/
theorem distinguishedPlace_isReal (σ₀ : L →+* ℝ) : (distinguishedPlace σ₀).IsReal := by
  apply InfinitePlace.isReal_mk_iff.mpr
  apply ComplexEmbedding.isReal_iff.mpr
  ext a
  simp [ComplexEmbedding.conjugate]

/-- The distinguished term in display (14) has multiplicity one. -/
theorem distinguishedPlace_mult (σ₀ : L →+* ℝ) : (distinguishedPlace σ₀).mult = 1 :=
  (distinguishedPlace_isReal σ₀).mult_eq_one

/-- The absolute value in the distinguished term of display (14). -/
theorem distinguishedPlace_apply (σ₀ : L →+* ℝ) (a : L) :
    distinguishedPlace σ₀ a = |σ₀ a| := by
  change ‖((σ₀ a : ℝ) : ℂ)‖ = _
  simp

variable [NumberField L]
open scoped Classical

/-- Only finitely many finite-place terms in display (14) have nonzero logarithm. -/
theorem finite_log_support {a : L} (ha : a ≠ 0) :
    (Function.support fun v : FinitePlace L => Real.log (v a)).Finite := by
  apply (FinitePlace.hasFiniteMulSupport ha).subset
  intro v hv hv₁
  exact hv (by simp [hv₁])

/-- Display (14) with the contribution of the specified real embedding moved to the right. -/
theorem log_product_formula_erase (σ₀ : L →+* ℝ) {a : L} (ha : a ≠ 0) :
    (∑ᶠ v : FinitePlace L, Real.log (v a)) +
      (∑ w ∈ Finset.univ.erase (distinguishedPlace σ₀), (w.mult : ℝ) * Real.log (w a)) =
      -Real.log |σ₀ a| := by
  classical
  let s := (FinitePlace.hasFiniteMulSupport ha).toFinset
  have hp := congrArg Real.log (NumberField.prod_abs_eq_one ha)
  rw [finprod_eq_prod_of_mulSupport_subset (s := s) _
    (fun _ hv => (FinitePlace.hasFiniteMulSupport ha).mem_toFinset.mpr hv)] at hp
  have hf (v : FinitePlace L) : v a ≠ 0 := by simpa using ha
  have hi (w : InfinitePlace L) : w a ≠ 0 := by simpa using ha
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hi w))
    (Finset.prod_ne_zero_iff.mpr fun v _ => hf v),
    Real.log_prod (fun w _ => pow_ne_zero _ (hi w)), Real.log_prod (fun v _ => hf v)] at hp
  simp only [Real.log_pow, Real.log_one] at hp
  rw [finsum_eq_sum_of_support_subset (s := s) _ (by
    intro v hv
    apply (FinitePlace.hasFiniteMulSupport ha).mem_toFinset.mpr
    intro hv₁
    exact hv (by simp [hv₁]))]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (distinguishedPlace σ₀))] at hp
  simp only [distinguishedPlace_mult, Nat.cast_one, one_mul, distinguishedPlace_apply] at hp
  linarith only [hp]

/-- Display (14) on a finite set containing the finite logarithmic support. -/
theorem log_product_formula_on (σ₀ : L →+* ℝ) {a : L} (ha : a ≠ 0)
    (s : Finset (FinitePlace L)) (hs : (Function.support fun v : FinitePlace L =>
      Real.log (v a)) ⊆ (s : Set (FinitePlace L))) :
    (∑ v ∈ s, Real.log (v a)) +
      (∑ w ∈ Finset.univ.erase (distinguishedPlace σ₀), (w.mult : ℝ) * Real.log (w a)) =
      -Real.log |σ₀ a| := by
  rw [← finsum_eq_sum_of_support_subset _ hs]
  exact log_product_formula_erase σ₀ ha

end ProductFormula
end

end AngularRank
