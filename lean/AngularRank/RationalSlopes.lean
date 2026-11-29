import AngularRank.AssemblyDefs
import AngularRank.FinitePlaces
import AngularRank.Auerbach
import AngularRank.TwoBudgets
import AngularRank.TotallyRealPlaces
import AngularRank.RationalCoordinates

/-!
# When the finite places suffice

Remark 4.4 of the paper: if the number field is totally real and the cosines
lie in the band at every embedding, the finite places alone give
`n ≤ 420 ρ²`. This covers all directions of rational slope. No hypothesis
remains: the statements below use neither Theorem 4.2 nor Lemma 4.3.
-/

namespace AngularRank

open NumberField

noncomputable section

/-- **Remark 4.4, totally real fields.** Let `L` be a totally real number
field and let `(x_i, y_i)`, `i < n`, be `n ≥ 2` unit vectors with coordinates
in `L`, in the band at the real embedding `σ₀`, such that
`√3/2 ≤ |σ(c_ij)| < 1` for every embedding `σ` and all `i ≠ j`. Then
`n ≤ 420 ρ²`, where `ρ` is the multiplicative rank of the cosines. -/
theorem angular_rank_totally_real {L : Type} [Field L] [NumberField L] {n : ℕ}
    (hn : 2 ≤ n) (σ₀ : L →+* ℝ) (x y : Fin n → L)
    (hconf : BandConfiguration σ₀ x y)
    (hreal : ∀ w : InfinitePlace L, w.IsReal)
    (hband : ∀ (w : InfinitePlace L) (i j : Fin n), i ≠ j →
      Real.sqrt 3 / 2 ≤ w (cosL x y i j) ∧ w (cosL x y i j) < 1) :
    (n : ℝ) ≤ 420 * (mulRank (cosineSet σ₀ x y) : ℝ) ^ 2 := by
  classical
  obtain ⟨Qv,cert,bound,active⟩ := finitePlaceCertificates L n σ₀ x y hn hconf
  obtain ⟨S,_,hs⟩ := Assembly.exists_place_support hconf active
  let m := Fintype.card ↥S
  let e : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
  let μ (_ : Fin m) : ℝ := 1
  let W (l : Fin m) := finiteW x y (e l).val
  let Q (l : Fin m) := Qv (e l).val
  let d : ℝ := Module.finrank ℚ L
  let g := (1/2 : ℝ)*Real.log 3
  let ρ : ℝ := mulRank (cosineSet σ₀ x y)
  have dpos : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have sum_eq (A : FinitePlace L → Mat n) (i j : Fin n) :
      weightedSum μ (fun l => A (e l).val) i j = ∑ v ∈ S, A v i j := by
    rw [weightedSum_apply]
    simp only [μ,one_mul]
    rw [e.sum_comp (fun p => A p.val i j)]
    exact Finset.sum_coe_sort S (fun v => A v i j)
  have bounds (i j : Fin n) (hij : i ≠ j) := TotallyReal.finite_budgets hconf hreal hband S hij
    (hs i j hij).1 (hs i j hij).2 Qv (fun v => bound v i j hij)
  have gap (i j) (hij : i ≠ j) : weightedSum μ Q i j ≤ -(d*g) := by
    rw [sum_eq Qv]
    exact (bounds i j hij).2
  have loss (i j) (hij : i ≠ j) :
      0 ≤ -(weightedSum μ W i j) ∧ -(weightedSum μ W i j) ≤ 1*(d*g) := by
    rw [sum_eq (finiteW x y)]
    simp only [finiteW,if_neg hij,Finset.sum_neg_distrib,neg_neg,one_mul]
    obtain ⟨hl,hu⟩ := (bounds i j hij).1
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_left band_gap_constants.2 dpos.le)⟩
  have hμ (l : Fin m) : 0 < μ l := zero_lt_one
  have hρ : 1 ≤ ρ := by dsimp only [ρ]; exact_mod_cast hconf.one_le_mulRank hn
  have rank : ((placeTable W).rank : ℝ) ≤ ρ := by
    dsimp only [W,finiteW,ρ]
    exact_mod_cast hconf.rank_place_evaluations (fun l a => -Real.log ((e l).val a))
      (fun l _ _ ha hb => neg_log_abv_mul (e l).val.val ha hb)
  have h := two_budgets hn μ (fun _ => 0) W Q (1/2) (5/2) 6 ρ (d*g) 1 hμ
    (fun l i j => by simp [W,finiteW,cosL,mul_comm,eq_comm]) (fun l i => by simp [W,finiteW])
    (by norm_num) (by norm_num) (by norm_num) (fun l => cert (e l).val)
    (mul_pos dpos band_gap_constants.1) (by norm_num) gap loss hρ rank
    (auerbachLemma m μ hμ (Submodule.span ℝ (Set.range (placeTable W).row)))
  dsimp only [ρ] at h
  linarith only [h]

/-- **Remark 4.4, directions of rational slope.** Let `(x_i, y_i)`, `i < n`,
be `n ≥ 2` real unit vectors in the band, each parallel to a nonzero integer
vector `(a, b)`. Then `n ≤ 420 ρ²`, where `ρ` is the multiplicative rank of
the cosines. -/
theorem angular_rank_rational_slope {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ)
    (hconf : BandConfiguration (RingHom.id ℝ) x y)
    (hslope : ∀ i, ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (b : ℝ) * x i = (a : ℝ) * y i) :
    (n : ℝ) ≤ 420 * (mulRank (cosineSet (RingHom.id ℝ) x y) : ℝ) ^ 2 := by
  obtain ⟨K,_,hK,X,Y,conf,sets,_,real,band⟩ := TotallyReal.rational_field x y hconf hslope
  let _ : NumberField K := hK
  rw [← sets]
  exact angular_rank_totally_real hn K.val.toRingHom X Y conf real band

end

end AngularRank
