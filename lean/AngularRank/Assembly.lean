import AngularRank.AssemblyDefs
import AngularRank.TwoBudgets
import AngularRank.AssemblyProof

/-!
# The angular rank theorem for algebraic coordinates

Section 4.3 of the paper: for a band configuration over a number field, the
two local theorems, the two-budget proposition and the product formula give
`n ≤ 28 C₁ C₂ ρ²`, where `ρ` is the multiplicative rank of the cosines,
`C₁ = max (5/2) C` and `C₂ = max 6 C`.
-/

namespace AngularRank

open NumberField
open Assembly

noncomputable section

/-- **The angular rank theorem for algebraic coordinates (Section 4.3).**
Assume Theorems 4.1 and 4.2 of the paper and Auerbach's lemma. Let `L` be a
number field with a real embedding `σ₀`, and let `(x_i, y_i)`, `i < n`, be
`n ≥ 2` unit vectors with coordinates in `L` whose pairwise cosines lie in
`[√3/2, 1)` at `σ₀`. Then `n ≤ 28 C₁ C₂ ρ²`, where `ρ` is the multiplicative
rank of the cosines. -/
theorem angular_rank_algebraic {C : ℝ}
    (hAuerbach : AuerbachLemma)
    (hFinite : FinitePlaceCertificates)
    (hInfinite : InfinitePlaceCertificates C)
    {L : Type} [Field L] [NumberField L] {n : ℕ} (hn : 2 ≤ n)
    (σ₀ : L →+* ℝ) (x y : Fin n → L) (hconf : BandConfiguration σ₀ x y) :
    (n : ℝ) ≤ 28 * max (5 / 2) C * max 6 C *
      (mulRank (cosineSet σ₀ x y) : ℝ) ^ 2 := by
  classical
  obtain ⟨Qv, hcert, hbound, hactive⟩ := hFinite L n σ₀ x y hn hconf
  obtain ⟨S, _, hs⟩ := exists_place_support hconf hactive
  let I := PlaceIndex σ₀ S
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let μ (l : Fin m) := weight (e l)
  let W (l : Fin m) := logMatrix (abv (e l)) x y
  choose Q hCQ hQ using fun l : Fin m => local_correction hconf hn hInfinite Qv hcert hbound (e l)
  let ρ : ℝ := mulRank (cosineSet σ₀ x y)
  let g : ℝ := (1 / 2) * Real.log 3
  have hμ (l : Fin m) : 0 < μ l := weight_pos (e l)
  have hsymm (l : Fin m) (i j : Fin n) : W l i j = W l j i := by
    simp [W, logMatrix, cosL, eq_comm, mul_comm]
  have hgap (i j : Fin n) (hij : i ≠ j) : weightedSum μ Q i j ≤ -g :=
    correction_gap hconf e Q hij (hs i j hij).2 (fun l => hQ l i j hij)
  have hF (i j : Fin n) (hij : i ≠ j) :
      0 ≤ -(weightedSum μ W i j) ∧ -(weightedSum μ W i j) ≤ 1 * g := by
    rw [neg_weighted_cosine hconf e hij (hs i j hij).1, one_mul]
    obtain ⟨hlo, hhi⟩ := hconf.neg_log_cos_bounds hij
    exact ⟨hlo, hhi.trans band_gap_constants.2⟩
  have hρ : 1 ≤ ρ := by
    dsimp only [ρ]
    exact_mod_cast hconf.one_le_mulRank hn
  have hrank : ((placeTable W).rank : ℝ) ≤ ρ := by
    dsimp only [ρ, W, logMatrix]
    exact_mod_cast hconf.rank_place_evaluations (fun l a => -Real.log (abv (e l) a))
      (fun l _ _ ha hb => neg_log_abv_mul (abv (e l)) ha hb)
  have h := two_budgets hn μ (fun l => defect (e l)) W Q (1 / 2) (max (5 / 2) C) (max 6 C)
    ρ g 1 hμ hsymm (fun l i => by simp [W, logMatrix]) (by norm_num)
    (le_trans (by norm_num) (le_max_left _ _)) (le_trans (by norm_num) (le_max_left _ _)) hCQ
    band_gap_constants.1 (by norm_num) hgap hF hρ hrank
    (hAuerbach m μ hμ (Submodule.span ℝ (Set.range (placeTable W).row)))
  dsimp only [ρ] at h
  linarith only [h]

end

end AngularRank
