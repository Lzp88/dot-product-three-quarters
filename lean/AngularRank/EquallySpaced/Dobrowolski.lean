import AngularRank.EquallySpacedDefs
import AngularRank.EquallySpaced.Denominators
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Equally spaced directions: the height of a generator

Dobrowolski's bound, stated for monic integer polynomials, gives a lower
bound for the height sum of every nonzero generator of a number field which is
not a root of unity; for a generator which is not an algebraic integer the
finite places alone contribute at least `log 2`. A root of unity has height
zero and its degree is given by Euler's function.
-/

namespace AngularRank
namespace EquallySpaced

open NumberField Polynomial

section MinimalPolynomial

variable {K : Type} [Field K] [NumberField K]

/-- The minimal polynomial over `ℤ` of an algebraic integer of a number field
has degree at most the degree of the field. -/
theorem natDegree_minpoly_int_le {z : K} (hz : IsIntegral ℤ z) :
    (minpoly ℤ z).natDegree ≤ Module.finrank ℚ K := by
  have h : (minpoly ℚ z).natDegree = (minpoly ℤ z).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, (minpoly.monic hz).natDegree_map]
  rw [← h]
  exact minpoly.natDegree_le z

/-- If the conjugates `σ z` of an algebraic integer `z` are pairwise distinct,
they are the complex roots of its minimal polynomial over `ℤ`, each with
multiplicity one, and the degree of this polynomial is the degree of the
field. -/
theorem roots_map_minpoly_int {z : K} (hz : IsIntegral ℤ z)
    (hinj : Function.Injective fun σ : K →+* ℂ => σ z) :
    ((minpoly ℤ z).map (Int.castRingHom ℂ)).roots =
        (Finset.univ : Finset (K →+* ℂ)).val.map (fun σ => σ z) ∧
      (minpoly ℤ z).natDegree = Module.finrank ℚ K := by
  have hmonic : (minpoly ℤ z).Monic := minpoly.monic hz
  have hp0 : (minpoly ℤ z).map (Int.castRingHom ℂ) ≠ 0 := (hmonic.map _).ne_zero
  have hdegp : ((minpoly ℤ z).map (Int.castRingHom ℂ)).natDegree = (minpoly ℤ z).natDegree :=
    hmonic.natDegree_map _
  have hnodup : ((Finset.univ : Finset (K →+* ℂ)).val.map (fun σ => σ z)).Nodup :=
    Multiset.Nodup.map hinj Finset.univ.nodup
  have hcard : Multiset.card ((Finset.univ : Finset (K →+* ℂ)).val.map (fun σ => σ z)) =
      Module.finrank ℚ K := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, NumberField.Embeddings.card]
  have hsub : (Finset.univ : Finset (K →+* ℂ)).val.map (fun σ => σ z) ≤
      ((minpoly ℤ z).map (Int.castRingHom ℂ)).roots := by
    rw [Multiset.le_iff_subset hnodup]
    intro a ha
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp ha
    rw [mem_roots hp0, IsRoot.def, eval_map]
    have h1 : σ (eval₂ (Int.castRingHom K) z (minpoly ℤ z)) =
        eval₂ (Int.castRingHom ℂ) (σ z) (minpoly ℤ z) := by
      rw [hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    have h0 : eval₂ (Int.castRingHom K) z (minpoly ℤ z) = 0 := minpoly.aeval ℤ z
    rw [← h1, h0, map_zero]
  have hle : Multiset.card ((minpoly ℤ z).map (Int.castRingHom ℂ)).roots ≤
      Multiset.card ((Finset.univ : Finset (K →+* ℂ)).val.map (fun σ => σ z)) := by
    rw [hcard]
    exact (card_roots' _).trans (hdegp.le.trans (natDegree_minpoly_int_le hz))
  have heq := Multiset.eq_of_le_of_card_le hsub hle
  refine ⟨heq.symm, le_antisymm (natDegree_minpoly_int_le hz) ?_⟩
  calc Module.finrank ℚ K
      = Multiset.card ((minpoly ℤ z).map (Int.castRingHom ℂ)).roots := by rw [← heq, hcard]
    _ ≤ ((minpoly ℤ z).map (Int.castRingHom ℂ)).natDegree := card_roots' _
    _ = (minpoly ℤ z).natDegree := hdegp

/-- The logarithmic Mahler measure of the minimal polynomial of an algebraic
integer with pairwise distinct conjugates is the archimedean part of its
height. -/
theorem logMahlerMeasure_minpoly_int {z : K} (hz : IsIntegral ℤ z)
    (hinj : Function.Injective fun σ : K →+* ℂ => σ z) :
    ((minpoly ℤ z).map (Int.castRingHom ℂ)).logMahlerMeasure = archHeight z := by
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, (roots_map_minpoly_int hz hinj).1,
    ((minpoly.monic hz).map _).leadingCoeff, norm_one, Real.log_one, zero_add, Multiset.map_map]
  rfl

end MinimalPolynomial

/-- Dobrowolski's bound for the height sum: a nonzero generator `z` of a
number field of degree `d` which is not a root of unity satisfies
`b / log³ (2d) ≤ heightSum z` for an absolute constant `b > 0`. -/
theorem heightSum_ge_of_not_torsion (hDob : DobrowolskiBound) :
    ∃ b : ℝ, 0 < b ∧ ∀ (K : Type) [Field K] [NumberField K] (z : K), z ≠ 0 →
      Function.Injective (fun σ : K →+* ℂ => σ z) → (∀ n : ℕ, 0 < n → z ^ n ≠ 1) →
      b / Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ 3 ≤ heightSum z := by
  obtain ⟨b, hb, hD⟩ := hDob
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨min b (Real.log 2 ^ 4), lt_min hb (by positivity), ?_⟩
  intro K _ _ z hz hinj hnt
  obtain ⟨n, -, hn, hfin, hint, -, -, -⟩ := exists_denominator_polynomial hz
  have hd : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hL : Real.log 2 ≤ Real.log (2 * (Module.finrank ℚ K : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hLpos : 0 < Real.log (2 * (Module.finrank ℚ K : ℝ)) := hlog2.trans_le hL
  have hL3 : 0 < Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ 3 := by positivity
  rcases Nat.lt_or_ge 1 n with hn2 | hn1
  · -- the finite places contribute at least `log 2`
    have h1 : Real.log 2 ≤ heightSum z := by
      have h2 : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have h3 := archHeight_nonneg z
      unfold heightSum
      linarith
    refine le_trans ?_ h1
    rw [div_le_iff₀ hL3]
    calc min b (Real.log 2 ^ 4) ≤ Real.log 2 ^ 4 := min_le_right _ _
      _ = Real.log 2 * Real.log 2 ^ 3 := by ring
      _ ≤ Real.log 2 * Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ 3 := by gcongr
  · -- `z` is an algebraic integer
    obtain rfl : n = 1 := by omega
    have hint' : IsIntegral ℤ z := by simpa using hint
    have hf := hD (minpoly ℤ z) (minpoly.monic hint') (minpoly.irreducible hint') ?_ ?_
    · rw [(roots_map_minpoly_int hint' hinj).2, logMahlerMeasure_minpoly_int hint' hinj] at hf
      have h3 := finHeight_nonneg z
      calc min b (Real.log 2 ^ 4) / Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ 3
          ≤ b / Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ 3 := by
            gcongr
            exact min_le_left _ _
        _ ≤ archHeight z := hf
        _ ≤ heightSum z := by unfold heightSum; linarith
    · intro hX
      have h0 := minpoly.aeval ℤ z
      rw [hX, aeval_X] at h0
      exact hz h0
    · intro k hk hdvd
      obtain ⟨g, hg⟩ := hdvd
      have h0 := congrArg (aeval z) hg
      rw [map_mul, minpoly.aeval, zero_mul, map_sub, map_pow, aeval_X, map_one] at h0
      exact hnt k hk (sub_eq_zero.mp h0)

variable {K : Type} [Field K] [NumberField K]

/-- A root of unity has height zero. -/
theorem heightSum_eq_zero_of_pow_eq_one {z : K} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) :
    heightSum z = 0 := by
  have ha : archHeight z = 0 := by
    unfold archHeight
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h1 : ‖σ z‖ ^ n = 1 := by rw [← norm_pow, ← map_pow, h, map_one, norm_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h1, Real.posLog_one]
  have hf : finHeight z = 0 := by
    unfold finHeight
    have h0 : ∀ v : FinitePlace K, Real.posLog (v z) = 0 := by
      intro v
      have h1 : v z ^ n = 1 := by rw [← map_pow, h, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg v z) hn.ne').mp h1, Real.posLog_one]
    simp [h0]
  rw [heightSum, ha, hf, add_zero]

/-- A number field containing a primitive `N`-th root of unity has degree at
least `φ(N)`. -/
theorem totient_le_finrank_of_isPrimitiveRoot {z : K} {N : ℕ} (hN : 0 < N)
    (h : IsPrimitiveRoot z N) : N.totient ≤ Module.finrank ℚ K :=
  h.totient_le_degree_minpoly.trans (natDegree_minpoly_int_le (h.isIntegral hN))

end EquallySpaced
end AngularRank
