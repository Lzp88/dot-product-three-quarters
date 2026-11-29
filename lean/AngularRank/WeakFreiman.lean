import AngularRank.MainDefs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The weak form of Freiman's lemma in Section 2 -/

namespace AngularRank.Reduction

noncomputable section

open scoped Pointwise

/-- The additive calculation of Lemma 2.2, in rational coordinates of the logarithms. -/
theorem weak_freiman_add (hFreiman : FreimanLemma) (X : Finset ℝ) (h0 : 0 ∈ X) :
    (1 + (Module.finrank ℚ (Submodule.span ℚ (X : Set ℝ)) : ℝ) / 2) * X.card ≤
      ((X + X).card : ℝ) := by
  classical
  let V := Submodule.span ℚ (X : Set ℝ)
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ X.finite_toSet
  let r := Module.finrank ℚ V
  obtain ⟨v, hv, heq, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (X : Set ℝ)
  let W := Submodule.span ℚ (Set.range v)
  let b := Module.Basis.span hind
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let π := W.projectionOnto U hU
  have hπ (x : W) : π x = x := Submodule.projectionOnto_apply_left hU x
  let f (x : ℝ) (i : Fin r) : ℝ := b.equivFun (π x) i
  let A := X.image f
  have hfx {x : ℝ} (hx : x ∈ X) : x ∈ W := by
    rw [show W = V from heq]
    exact Submodule.subset_span hx
  have hcard : A.card = X.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hcoords : b.equivFun (π x) = b.equivFun (π y) := by
      funext i
      have hh := congrFun he i
      dsimp only [f] at hh
      exact_mod_cast hh
    have he' := b.equivFun.injective hcoords
    rw [show π x = ⟨x, hfx hx⟩ from hπ ⟨x, hfx hx⟩,
      show π y = ⟨y, hfx hy⟩ from hπ ⟨y, hfx hy⟩] at he'
    exact congrArg Subtype.val he'
  have hsum : A + A ⊆ (X + X).image f := by
    intro z hz
    obtain ⟨_, hx, _, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add hx' hy', ?_⟩
    ext i
    simp [f]
  have hzero : (0 : Fin r → ℝ) ∈ A := by
    exact Finset.mem_image.mpr ⟨0, h0, by ext; simp [f]⟩
  have hstd (i : Fin r) : (Pi.basisFun ℝ (Fin r)) i ∈ A := by
    refine Finset.mem_image.mpr ⟨v i, hv i, ?_⟩
    funext j
    change (↑(b.equivFun (π (v i)) j) : ℝ) = _
    rw [show π (v i) = b i from by simpa only [b, Module.Basis.span_apply] using hπ (b i), b.equivFun_self, Pi.basisFun_apply]
    by_cases h : i = j <;> simp [h]
  let F := affineSpan ℝ (A : Set (Fin r → ℝ))
  have hF0 : (0 : Fin r → ℝ) ∈ F := subset_affineSpan ℝ _ hzero
  have hdir : F.direction = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin r)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa using F.vsub_mem_direction (subset_affineSpan ℝ _ (hstd i)) hF0
  have hfull : F = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ F.direction := hdir ▸ Submodule.mem_top
    simpa using F.vadd_mem_of_mem_direction hx hF0
  have hr : r ≤ (X.erase 0).card := by
    have hu := Finset.card_le_card_of_injOn v (s := Finset.univ) (t := X.erase 0)
      (fun i _ => Finset.mem_erase.mpr ⟨hind.ne_zero i, hv i⟩) hind.injective.injOn
    simpa using hu
  have hr' : (r : ℝ) + 1 ≤ X.card := by
    have hdel := Finset.card_erase_add_one h0
    exact_mod_cast (show r + 1 ≤ X.card by omega)
  have h := hFreiman r A hfull
  rw [hcard] at h
  have hle : ((A + A).card : ℝ) ≤ (X + X).card := by
    exact_mod_cast (Finset.card_le_card hsum).trans Finset.card_image_le
  change (1 + (r : ℝ) / 2) * X.card ≤ _
  nlinarith [mul_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℝ)) (sub_nonneg.mpr hr')]

/-- Lemma 2.2. A finite set of positive reals containing one pays for its
multiplicative rank in the cardinality of its product set. -/
theorem weak_freiman (hFreiman : FreimanLemma) (H : Finset ℝ)
    (hpos : ∀ x ∈ H, 0 < x) (h1 : 1 ∈ H) :
    (1 + (mulRank (H : Set ℝ) : ℝ) / 2) * H.card ≤ ((H * H).card : ℝ) := by
  classical
  let X := H.image Real.log
  have h0 : 0 ∈ X := by simpa [X] using Finset.mem_image_of_mem Real.log h1
  have hcard : X.card = H.card := Finset.card_image_of_injOn
    (Real.log_injOn_pos.mono (fun x hx => hpos x hx))
  have hsum : X + X ⊆ (H * H).image Real.log := by
    intro z hz
    obtain ⟨_, hx, _, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨x * y, Finset.mul_mem_mul hx' hy',
      Real.log_mul (hpos x hx').ne' (hpos y hy').ne'⟩
  have h := weak_freiman_add hFreiman X h0
  rw [hcard, show (X : Set ℝ) = Real.log '' (H : Set ℝ) from Finset.coe_image] at h
  exact h.trans (by exact_mod_cast (Finset.card_le_card hsum).trans Finset.card_image_le)

end
end AngularRank.Reduction
