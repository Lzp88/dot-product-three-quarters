import AngularRank.EquallySpacedDefs
import AngularRank.EquallySpaced.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Localization.Module

/-!
# Equally spaced directions: a transcendental cosine

If `cos α` is transcendental, the cosines `cos (k α)`, `1 ≤ k < D`, are
multiplicatively independent. They are the values at `cos α` of the Chebyshev
polynomials `T_k`, and `T_k` vanishes at `cos (π / (2k))`, where no `T_j` with
`j < k` vanishes.
-/

namespace AngularRank
namespace EquallySpaced

open Polynomial

/-- A product of powers with a vanishing factor of positive exponent differs
from a product of powers whose factors with positive exponent do not vanish. -/
private theorem prod_pow_ne_prod_pow {ι : Type*} [Fintype ι] (e : ι → ℝ) (a b : ι → ℕ)
    (i₀ : ι) (h0 : e i₀ = 0) (ha : a i₀ ≠ 0) (hb : ∀ i, e i ≠ 0 ∨ b i = 0) :
    ∏ i, e i ^ a i ≠ ∏ i, e i ^ b i := by
  have hl : ∏ i, e i ^ a i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [h0, zero_pow ha])
  have hr : ∏ i, e i ^ b i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rcases hb i with h | h
    · exact pow_ne_zero _ h
    · simp [h]
  rw [hl]
  exact hr.symm

/-- A multiplicative relation between the values of Chebyshev polynomials at a
transcendental real number holds at every real number. -/
private theorem prod_T_eq_of_transcendental {ι : Type*} [Fintype ι] {x : ℝ}
    (hx : Transcendental ℚ x) (k : ι → ℤ) (a b : ι → ℕ)
    (h : ∏ i, (Chebyshev.T ℝ (k i)).eval x ^ a i = ∏ i, (Chebyshev.T ℝ (k i)).eval x ^ b i)
    (y : ℝ) :
    ∏ i, (Chebyshev.T ℝ (k i)).eval y ^ a i = ∏ i, (Chebyshev.T ℝ (k i)).eval y ^ b i := by
  have key (c : ι → ℕ) (t : ℝ) :
      aeval t (∏ i, Chebyshev.T ℚ (k i) ^ c i) = ∏ i, (Chebyshev.T ℝ (k i)).eval t ^ c i := by
    simp only [map_prod, map_pow, Chebyshev.aeval_T]
  have hQ : (∏ i, Chebyshev.T ℚ (k i) ^ a i) - ∏ i, Chebyshev.T ℚ (k i) ^ b i = 0 := by
    apply transcendental_iff.mp hx
    rw [map_sub, key, key, h, sub_self]
  rw [← key a y, ← key b y, sub_eq_zero.mp hQ]

/-- If `cos α` is transcendental, then the logarithms of the cosines
`cos (k α)`, `1 ≤ k ≤ n`, are linearly independent over `ℚ`, provided these
cosines are positive. -/
private theorem linearIndependent_log_cos {n : ℕ} {α : ℝ}
    (htr : Transcendental ℚ (Real.cos α))
    (hc : ∀ i : Fin n, 0 < Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * α)) :
    LinearIndependent ℚ fun i : Fin n => Real.log (Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * α)) := by
  classical
  set k : Fin n → ℕ := fun i => (i : ℕ) + 1 with hk
  set c : Fin n → ℝ := fun i => Real.cos ((k i : ℝ) * α) with hcdef
  change LinearIndependent ℚ fun i : Fin n => Real.log (c i)
  have hc' : ∀ i, 0 < c i := hc
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply Fintype.linearIndependent_iff.mpr
  intro d hd
  -- the relation between the logarithms is a relation between the cosines
  have hprod : ∏ i, c i ^ d i = 1 := by
    have hlog : Real.log (∏ i, c i ^ d i) = 0 := by
      rw [Real.log_prod (fun i _ => zpow_ne_zero _ (hc' i).ne')]
      simpa only [Real.log_zpow, zsmul_eq_mul] using hd
    have he := congrArg Real.exp hlog
    rwa [Real.exp_log (Finset.prod_pos fun i _ => zpow_pos (hc' i) _), Real.exp_zero] at he
  have hsplit : ∏ i, c i ^ (d i).toNat = ∏ i, c i ^ (-d i).toNat := by
    have h1 : ∀ i, c i ^ d i = c i ^ (d i).toNat / c i ^ (-d i).toNat := by
      intro i
      conv_lhs => rw [← Int.toNat_sub_toNat_neg (d i)]
      rw [zpow_sub₀ (hc' i).ne', zpow_natCast, zpow_natCast]
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_div_distrib] at hprod
    have hne : ∏ i, c i ^ (-d i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc' i).ne'
    exact (div_eq_one_iff_eq hne).mp hprod
  -- it is a relation between Chebyshev polynomials, valid at every real point
  have hT : ∀ i, c i = (Chebyshev.T ℝ (k i : ℤ)).eval (Real.cos α) := by
    intro i
    rw [Chebyshev.T_real_cos, Int.cast_natCast]
  have hall (y : ℝ) :
      ∏ i, (Chebyshev.T ℝ (k i : ℤ)).eval y ^ (d i).toNat =
        ∏ i, (Chebyshev.T ℝ (k i : ℤ)).eval y ^ (-d i).toNat :=
    prod_T_eq_of_transcendental htr (fun i => (k i : ℤ)) (fun i => (d i).toNat)
      (fun i => (-d i).toNat) (by simpa only [← hT] using hsplit) y
  -- evaluate at a zero of the Chebyshev polynomial of the largest index that occurs
  by_contra hne
  obtain ⟨j, hj⟩ := not_forall.mp hne
  let S : Finset (Fin n) := Finset.univ.filter fun i => d i ≠ 0
  have hS : S.Nonempty := ⟨j, by simp [S, hj]⟩
  let i₀ := S.max' hS
  have hi₀ : d i₀ ≠ 0 := by
    have := S.max'_mem hS
    simpa [S] using this
  have hgt : ∀ i, i₀ < i → d i = 0 := by
    intro i hi
    by_contra h
    have hmem : i ∈ S := by simp [S, h]
    exact absurd (S.le_max' i hmem) (not_le.mpr hi)
  have hk₀ : (0 : ℝ) < k i₀ := by
    have : 0 < k i₀ := Nat.succ_pos _
    exact_mod_cast this
  let x₀ := Real.cos (Real.pi / (2 * (k i₀ : ℝ)))
  let e : Fin n → ℝ := fun i => (Chebyshev.T ℝ (k i : ℤ)).eval x₀
  have he (i : Fin n) : e i = Real.cos ((k i : ℝ) * (Real.pi / (2 * (k i₀ : ℝ)))) := by
    simp only [e, x₀, Chebyshev.T_real_cos, Int.cast_natCast]
  have he0 : e i₀ = 0 := by
    rw [he]
    have : (k i₀ : ℝ) * (Real.pi / (2 * (k i₀ : ℝ))) = Real.pi / 2 := by
      field_simp
    rw [this, Real.cos_pi_div_two]
  have hene : ∀ i, i < i₀ → e i ≠ 0 := by
    intro i hi
    rw [he]
    apply ne_of_gt
    have h1 : (0 : ℝ) < k i := by
      have : 0 < k i := Nat.succ_pos _
      exact_mod_cast this
    have h2 : (k i : ℝ) < k i₀ := by
      have : k i < k i₀ := Nat.succ_lt_succ hi
      exact_mod_cast this
    have hpi := Real.pi_pos
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < (k i : ℝ) * (Real.pi / (2 * (k i₀ : ℝ))) := by positivity
      linarith
    · have : (k i : ℝ) * (Real.pi / (2 * (k i₀ : ℝ))) = (k i : ℝ) / k i₀ * (Real.pi / 2) := by
        field_simp
      rw [this]
      have h3 : (k i : ℝ) / k i₀ < 1 := (div_lt_one hk₀).mpr h2
      nlinarith
  have hx₀ := hall x₀
  rcases lt_or_gt_of_ne hi₀ with hneg | hpos
  · refine prod_pow_ne_prod_pow e (fun i => (-d i).toNat) (fun i => (d i).toNat) i₀ he0
      ?_ ?_ hx₀.symm
    · have : 0 < (-d i₀).toNat := by omega
      exact this.ne'
    · intro i
      rcases lt_trichotomy i i₀ with h | h | h
      · exact Or.inl (hene i h)
      · right
        rw [h]
        omega
      · right
        simp [hgt i h]
  · refine prod_pow_ne_prod_pow e (fun i => (d i).toNat) (fun i => (-d i).toNat) i₀ he0
      ?_ ?_ hx₀
    · have : 0 < (d i₀).toNat := by omega
      exact this.ne'
    · intro i
      rcases lt_trichotomy i i₀ with h | h | h
      · exact Or.inl (hene i h)
      · right
        rw [h]
        omega
      · right
        simp [hgt i h]

/-- If `0 < D α ≤ π / 6` and `cos α` is transcendental, then the `D - 1` cosines
`cos (k α)`, `1 ≤ k < D`, are multiplicatively independent: their
multiplicative rank is at least `D - 1`. -/
theorem mulRank_of_transcendental {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) (htr : Transcendental ℚ (Real.cos α)) :
    D - 1 ≤ mulRank (equallySpacedCosines D α) := by
  classical
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hα : 0 < α := by
    by_contra h
    have h' : α ≤ 0 := not_lt.mp h
    nlinarith
  have hk1 (i : Fin (D - 1)) : 1 ≤ (i : ℕ) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hkD (i : Fin (D - 1)) : (i : ℕ) + 1 < D := by
    have := i.2
    omega
  have hc : ∀ i : Fin (D - 1), 0 < Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * α) := by
    intro i
    have h1 : (0 : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have h2 : ((((i : ℕ) + 1 : ℕ) : ℝ)) < D := by exact_mod_cast hkD i
    have hpi := Real.pi_pos
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < (((i : ℕ) + 1 : ℕ) : ℝ) * α := mul_pos h1 hα
      linarith
    · have : (((i : ℕ) + 1 : ℕ) : ℝ) * α < D * α := mul_lt_mul_of_pos_right h2 hα
      linarith
  have hind := linearIndependent_log_cos htr hc
  have hfin : (Real.log '' equallySpacedCosines D α).Finite :=
    ((Set.finite_Ico 1 D).image _).image _
  let V := Submodule.span ℚ (Real.log '' equallySpacedCosines D α)
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ hfin
  have hsub : Submodule.span ℚ
      (Set.range fun i : Fin (D - 1) => Real.log (Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * α))) ≤
      V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨(i : ℕ) + 1, ⟨hk1 i, hkD i⟩, rfl⟩, rfl⟩
  have hle' := Submodule.finrank_mono hsub
  rwa [finrank_span_eq_card hind, Fintype.card_fin] at hle'

end EquallySpaced
end AngularRank
