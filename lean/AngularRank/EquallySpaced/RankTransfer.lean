import AngularRank.EquallySpacedDefs
import AngularRank.EquallySpaced.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Module
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Equally spaced directions: from the cosines to the field `ℚ(z)`

Write `z = e^{2iα}`. Then the squared cosine
`cos² (k α) = (1 + z ^ k)² / (4 z ^ k)` lies in `ℚ(z)`. In the band
`0 < D α ≤ π / 6` the cosines `cos (k α)`, `1 ≤ k < D`, are positive, and the
square of a multiplicative relation among them is a multiplicative relation
among the squared cosines, which holds in `ℚ(z)`. So every table of values of
logarithmic homomorphisms at the numbers `1 + z ^ p`, `1 ≤ p < D`, with a
constant and a multiple of `p` added in each row, has rank at most the
multiplicative rank of the cosines plus two.
-/

namespace AngularRank
namespace EquallySpaced

open IntermediateField

/-- The powers of `e^{2iα}`: `(e^{2iα})^k = e^{i (2kα)}`. -/
theorem zeta_pow_eq_exp (α : ℝ) (k : ℕ) :
    zeta α ^ k = Complex.exp (((2 * (k : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- With `z = e^{2iα}`, `cos² (k α) = (1 + z ^ k)² / (4 z ^ k)`. -/
theorem cos_sq_eq_zeta (α : ℝ) (k : ℕ) :
    ((Real.cos ((k : ℝ) * α) ^ 2 : ℝ) : ℂ) = (1 + zeta α ^ k) ^ 2 / (4 * zeta α ^ k) := by
  have hw : Complex.exp ((((k : ℝ) * α : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hz : zeta α ^ k = Complex.exp ((((k : ℝ) * α : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [zeta, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hz, Complex.ofReal_pow, Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  field_simp
  ring

/-- In the band the step `α` is positive. -/
private theorem step_pos {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α) : 0 < α := by
  by_contra hneg
  have : (D : ℝ) * α ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg D) (not_lt.mp hneg)
  linarith

/-- In the band the multiples `p α` with `p < D` lie in `[0, π/6)`. -/
private theorem mul_step_mem {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {p : ℕ} (hp : p < D) :
    0 ≤ (p : ℝ) * α ∧ (p : ℝ) * α < Real.pi / 6 := by
  have hα := step_pos hpos
  have hpD : (p : ℝ) < D := by exact_mod_cast hp
  exact ⟨by positivity, lt_of_lt_of_le (mul_lt_mul_of_pos_right hpD hα) hle⟩

/-- In the band the cosines `cos (p α)` with `p < D` are positive. -/
theorem cos_mul_step_pos {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {p : ℕ} (hp : p < D) :
    0 < Real.cos ((p : ℝ) * α) := by
  obtain ⟨h0, h1⟩ := mul_step_mem hpos hle hp
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- If `cos α` is algebraic, so is `e^{2iα}`. -/
theorem isAlgebraic_zeta {α : ℝ} (h : IsAlgebraic ℚ (Real.cos α)) :
    IsAlgebraic ℚ (zeta α) := by
  have hsin : IsAlgebraic ℚ (Real.sin α) := by
    apply IsAlgebraic.of_pow (n := 2) two_pos
    have hsq : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq α]
    rw [hsq]
    exact isAlgebraic_one.sub (h.pow 2)
  have hc : IsAlgebraic ℚ ((Real.cos α : ℝ) : ℂ) := h.algebraMap
  have hs : IsAlgebraic ℚ ((Real.sin α : ℝ) : ℂ) := hsin.algebraMap
  have hI : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) two_pos
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have hz : zeta α = (((Real.cos α : ℝ) : ℂ) + ((Real.sin α : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [zeta, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hz]
  exact (hc.add (hs.mul hI)).pow 2

/-- In the band `1 + z ^ p ≠ 0` for `z = e^{2iα}` and `p < D`; equivalently,
`cos (p α)` does not vanish. -/
theorem one_add_zeta_pow_ne_zero {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {p : ℕ} (hp : p < D) :
    1 + zeta α ^ p ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := mul_step_mem hpos hle hp
  have hre := congrArg Complex.re h0
  rw [zeta_pow_eq_exp] at hre
  simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hre
  have hcos : 0 < Real.cos (2 * (p : ℝ) * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

/-- If `e^{2iα}` is a root of unity, its order is at least `6 D`. -/
theorem le_of_zeta_pow_eq_one {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {n : ℕ} (hn : 0 < n) (h : zeta α ^ n = 1) :
    6 * D ≤ n := by
  have hα := step_pos hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [zeta_pow_eq_exp, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk' : 2 * (n : ℝ) * α = k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa using him
  have hkpos : (0 : ℝ) < k := by
    by_contra hc
    have h1 : 0 < 2 * (n : ℝ) * α := by positivity
    nlinarith [Real.pi_pos, not_lt.mp hc]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.mp hkpos : 0 < k)
  have hpi : Real.pi ≤ n * α := by nlinarith [Real.pi_pos]
  have h6 : 6 * (D : ℝ) * α ≤ n * α := by linarith
  have h6' : 6 * (D : ℝ) ≤ n := le_of_mul_le_mul_right h6 hα
  exact_mod_cast h6'

/-- A logarithmic homomorphism vanishes at `1`. -/
private theorem isLogHom_one {K : Type*} [Field K] {φ : K → ℝ} (h : IsLogHom φ) : φ 1 = 0 := by
  have h1 := h 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1
  linarith

/-- A logarithmic homomorphism maps powers to multiples. -/
private theorem isLogHom_pow {K : Type*} [Field K] {φ : K → ℝ} (h : IsLogHom φ) {a : K}
    (ha : a ≠ 0) (n : ℕ) : φ (a ^ n) = n * φ a := by
  induction n with
  | zero => simp [isLogHom_one h]
  | succ n ih =>
    rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

/-- A logarithmic homomorphism as a homomorphism on the group of units. -/
private def unitsHom {K : Type*} [Field K] (φ : K → ℝ) (h : IsLogHom φ) :
    Kˣ →* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (φ a)
  map_one' := by
    change φ 1 = 0
    exact isLogHom_one h
  map_mul' a b := congrArg Multiplicative.ofAdd (h a b a.ne_zero b.ne_zero)

/-- If the elements `a i` of a subfield of `ℂ` are the squares of positive
reals `c i`, and the vectors of values of a family of logarithmic
homomorphisms at the `a i` are linearly independent over `ℝ`, then the
logarithms of the `c i` are linearly independent over `ℚ`. -/
private theorem independent_logs_of_cols {K : Type*} [Field K] (σ : K →+* ℂ)
    {ι R : Type*} [Fintype ι] (a : ι → K) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (hac : ∀ i, σ (a i) = ((c i ^ 2 : ℝ) : ℂ)) (f : R → K → ℝ) (hf : ∀ r, IsLogHom (f r))
    (hr : LinearIndependent ℝ (fun i r => f r (a i))) :
    LinearIndependent ℚ (fun i => Real.log (c i)) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply Fintype.linearIndependent_iff.mpr
  intro d hd
  have hlog : Real.log (∏ i, c i ^ d i) = 0 := by
    rw [Real.log_prod (fun i _ => zpow_ne_zero _ (hc i).ne')]
    simpa only [Real.log_zpow, zsmul_eq_mul] using hd
  have he := congrArg Real.exp hlog
  rw [Real.exp_log (Finset.prod_pos fun i _ => zpow_pos (hc i) _), Real.exp_zero] at he
  have ha0 : ∀ i, a i ≠ 0 := by
    intro i h0
    have h1 := hac i
    rw [h0, map_zero] at h1
    have h2 : (c i ^ 2 : ℝ) = 0 := by exact_mod_cast h1.symm
    exact (pow_pos (hc i) 2).ne' h2
  let w (i : ι) : Kˣ := Units.mk0 (a i) (ha0 i)
  have hsq : ∏ i, (c i ^ 2) ^ d i = (1 : ℝ) := by
    have hcomm : ∀ i, (c i ^ 2) ^ d i = (c i ^ d i) ^ 2 := by
      intro i
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    simp only [hcomm]
    rw [Finset.prod_pow, he, one_pow]
  have hprod : ∏ i, w i ^ d i = 1 := by
    apply Units.ext
    apply σ.injective
    have hC := congrArg (fun x : ℝ => (x : ℂ)) hsq
    simp only [Complex.ofReal_prod, Complex.ofReal_zpow, Complex.ofReal_one] at hC
    simpa [Units.coe_prod, w, hac] using hC
  have hrows : (∑ i, (d i : ℝ) • (fun r => f r (a i))) = 0 := by
    ext r
    have heval := congrArg Multiplicative.toAdd (congrArg (unitsHom (f r) (hf r)) hprod)
    simp only [map_prod, map_zpow, map_one, toAdd_prod, toAdd_zpow, toAdd_one] at heval
    change ∑ i, d i • f r (a i) = 0 at heval
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zsmul_eq_mul]
      using heval
  intro i
  exact_mod_cast Fintype.linearIndependent_iff.mp hr (fun i => (d i : ℝ)) hrows i

/-- The element `(1 + z ^ k)² / (4 z ^ k)` of `ℚ(z)`, `z = e^{2iα}`, which is
`cos² (k α)`. -/
private noncomputable def cosSq (α : ℝ) (k : ℕ) : ℚ⟮zeta α⟯ :=
  (1 + AdjoinSimple.gen ℚ (zeta α) ^ k) ^ 2 / (4 * AdjoinSimple.gen ℚ (zeta α) ^ k)

private theorem coe_cosSq (α : ℝ) (k : ℕ) :
    algebraMap ℚ⟮zeta α⟯ ℂ (cosSq α k) = ((Real.cos ((k : ℝ) * α) ^ 2 : ℝ) : ℂ) := by
  rw [cos_sq_eq_zeta, cosSq, map_div₀, map_pow, map_add, map_one, map_mul, map_pow, map_ofNat,
    AdjoinSimple.algebraMap_gen]

/-- The table of the values of logarithmic homomorphisms of `ℚ(z)` at the
numbers `cos² (p α)` has rank at most the multiplicative rank of the cosines. -/
private theorem rank_cosSq_le {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {R : Type} [Fintype R] (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ p < D) (φ : R → ℚ⟮zeta α⟯ → ℝ)
    (hφ : ∀ r, IsLogHom (φ r)) :
    (Matrix.of fun (r : R) (p : P) => φ r (cosSq α p)).rank ≤
      mulRank (equallySpacedCosines D α) := by
  classical
  let G : Matrix R P ℝ := Matrix.of fun (r : R) (p : P) => φ r (cosSq α p)
  change G.rank ≤ _
  rw [G.rank_eq_finrank_span_cols]
  let V := Submodule.span ℚ (Real.log '' equallySpacedCosines D α)
  have hfin : (equallySpacedCosines D α).Finite := (Set.finite_Ico 1 D).image _
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (hfin.image Real.log)
  obtain ⟨b, hb, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range G.col)
  choose p hp using hb
  have hcols : (fun k r => φ r (cosSq α (p k))) = b := by
    funext k r
    rw [← hp k]
    rfl
  have hl := independent_logs_of_cols (algebraMap ℚ⟮zeta α⟯ ℂ) (fun k => cosSq α (p k))
    (fun k => Real.cos (((p k : ℕ) : ℝ) * α))
    (fun k => cos_mul_step_pos hpos hle (hP _ (p k).2).2)
    (fun k => coe_cosSq α _) φ hφ (hcols.symm ▸ hind)
  have hsub : Submodule.span ℚ
      (Set.range fun k => Real.log (Real.cos (((p k : ℕ) : ℝ) * α))) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨(p k : ℕ), hP _ (p k).2, rfl⟩, rfl⟩
  have hmono := Submodule.finrank_mono hsub
  rwa [finrank_span_eq_card hl, Fintype.card_fin] at hmono

/-- The rank of a table of logarithmic homomorphisms of `ℚ(z)` at the numbers
`1 + z ^ p`, corrected by a constant and a multiple of `p` in each row, is at
most the multiplicative rank of the cosines plus two. -/
theorem rank_placeMatrix_le {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {R : Type} [Fintype R] (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ p < D) (φ : R → ℚ⟮zeta α⟯ → ℝ)
    (hφ : ∀ r, IsLogHom (φ r)) (u v : R → ℝ) :
    (placeMatrix (AdjoinSimple.gen ℚ (zeta α)) P φ u v).rank ≤
      mulRank (equallySpacedCosines D α) + 2 := by
  classical
  let z : ℚ⟮zeta α⟯ := AdjoinSimple.gen ℚ (zeta α)
  let M : Matrix R P ℝ := placeMatrix z P φ u v
  let G : Matrix R P ℝ := Matrix.of fun (r : R) (p : P) => φ r (cosSq α p)
  let a : R → ℝ := fun r => φ r 4 / 2 + u r
  let b : R → ℝ := fun r => φ r z / 2 + v r
  let S : Submodule ℝ (R → ℝ) := Submodule.span ℝ (Set.range G.col)
  let T : Submodule ℝ (R → ℝ) := Submodule.span ℝ (Set.range ![a, b])
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap ℚ⟮zeta α⟯ ℂ) h0
    rw [map_zero] at h1
    exact Complex.exp_ne_zero _ h1
  have h4 : (4 : ℚ⟮zeta α⟯) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap ℚ⟮zeta α⟯ ℂ) h0
    rw [map_zero, map_ofNat] at h1
    exact (by norm_num : (4 : ℂ) ≠ 0) h1
  have h1z : ∀ p : P, 1 + z ^ (p : ℕ) ≠ 0 := by
    intro p h0
    have h1 := congrArg (algebraMap ℚ⟮zeta α⟯ ℂ) h0
    rw [map_zero, map_add, map_one, map_pow] at h1
    exact one_add_zeta_pow_ne_zero hpos hle (hP _ p.2).2 h1
  have hcol : ∀ p : P, M.col p = (1 / 2 : ℝ) • G.col p + (a + ((p : ℕ) : ℝ) • b) := by
    intro p
    funext r
    have hzp : z ^ (p : ℕ) ≠ 0 := pow_ne_zero _ hz0
    have hmul : cosSq α p * (4 * z ^ (p : ℕ)) = (1 + z ^ (p : ℕ)) * (1 + z ^ (p : ℕ)) := by
      change (1 + z ^ (p : ℕ)) ^ 2 / (4 * z ^ (p : ℕ)) * (4 * z ^ (p : ℕ)) = _
      rw [div_mul_cancel₀ _ (mul_ne_zero h4 hzp), sq]
    have hg0 : cosSq α p ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (h1z p)) (mul_ne_zero h4 hzp)
    have hφmul := congrArg (φ r) hmul
    rw [hφ r _ _ hg0 (mul_ne_zero h4 hzp), hφ r _ _ h4 hzp, hφ r _ _ (h1z p) (h1z p),
      isLogHom_pow (hφ r) hz0] at hφmul
    change φ r (1 + z ^ (p : ℕ)) + u r + ((p : ℕ) : ℝ) * v r =
      (1 / 2 : ℝ) * φ r (cosSq α p) + (φ r 4 / 2 + u r + ((p : ℕ) : ℝ) * (φ r z / 2 + v r))
    linarith
  have hsub : Submodule.span ℝ (Set.range M.col) ≤ S ⊔ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    rw [hcol p]
    have ha : a ∈ T := Submodule.subset_span ⟨0, rfl⟩
    have hb : b ∈ T := Submodule.subset_span ⟨1, rfl⟩
    exact Submodule.add_mem_sup (S.smul_mem _ (Submodule.subset_span ⟨p, rfl⟩))
      (T.add_mem ha (T.smul_mem _ hb))
  have hT : Module.finrank ℝ T ≤ 2 :=
    (finrank_range_le_card (R := ℝ) ![a, b]).trans_eq (Fintype.card_fin 2)
  have hS : Module.finrank ℝ S ≤ mulRank (equallySpacedCosines D α) := by
    have h := rank_cosSq_le hpos hle P hP φ hφ
    rwa [Matrix.rank_eq_finrank_span_cols] at h
  change M.rank ≤ _
  rw [M.rank_eq_finrank_span_cols]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range M.col))
      ≤ Module.finrank ℝ (S ⊔ T : Submodule ℝ (R → ℝ)) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ S + Module.finrank ℝ T :=
        Submodule.finrank_add_le_finrank_add_finrank S T
    _ ≤ mulRank (equallySpacedCosines D α) + 2 := Nat.add_le_add hS hT

end EquallySpaced
end AngularRank
