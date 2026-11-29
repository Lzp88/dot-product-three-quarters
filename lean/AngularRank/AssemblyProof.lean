import AngularRank.CertificateMono
import AngularRank.RankBound

/-! # Local data for the proof of Theorem 1.2 in Section 4.3

The finite set of places contains the support of the correction matrices and of
the logarithms used in both product formulas. The sums in Proposition 3.4 use
one index per place and the multiplicity of each remaining infinite place.
-/

namespace AngularRank.Assembly

open NumberField
open scoped Classical

noncomputable section

variable {L : Type*} [Field L] [NumberField L] {n m : ℕ} {σ₀ : L →+* ℝ} {x y : Fin n → L}

/-- The family in the opening paragraph of Section 4.3, enlarged by the finite supports
in displays (15) and (17), including at places with zero correction. -/
theorem exists_place_support (h : BandConfiguration σ₀ x y)
    {active : Set (FinitePlace L)} (hactive : active.Finite) :
    ∃ S : Finset (FinitePlace L), active ⊆ ↑S ∧ ∀ i j, i ≠ j →
      (Function.support fun v : FinitePlace L => Real.log (v (cosL x y i j))) ⊆ ↑S ∧
      (Function.support fun v : FinitePlace L => Real.log (v (cosL x y i j / detL x y i j))) ⊆ ↑S := by
  let Pair := {p : Fin n × Fin n // p.1 ≠ p.2}
  let logs (p : Pair) := (Function.support fun v : FinitePlace L =>
    Real.log (v (cosL x y p.1.1 p.1.2))) ∪ (Function.support fun v : FinitePlace L =>
    Real.log (v (cosL x y p.1.1 p.1.2 / detL x y p.1.1 p.1.2)))
  have hlogs (p : Pair) : (logs p).Finite :=
    (finite_log_support (h.cos_ne_zero p.2)).union
      (finite_log_support (div_ne_zero (h.cos_ne_zero p.2) (h.det_ne_zero p.2)))
  let hs := hactive.union (Set.finite_iUnion hlogs)
  refine ⟨hs.toFinset, fun v hv => hs.mem_toFinset.mpr (Or.inl hv), ?_⟩
  intro i j hij
  let p : Pair := ⟨(i, j), hij⟩
  have hin : logs p ⊆ (hs.toFinset : Set (FinitePlace L)) :=
    fun v hv => hs.mem_toFinset.mpr (Or.inr (Set.mem_iUnion_of_mem p hv))
  exact ⟨fun _ hv => hin (Or.inl hv), fun _ hv => hin (Or.inr hv)⟩

/-- The places of Section 4.3 before enumeration by a finite ordinal. -/
abbrev PlaceIndex (σ₀ : L →+* ℝ) (S : Finset (FinitePlace L)) :=
  ↥S ⊕ ↥(Finset.univ.erase (distinguishedPlace σ₀))

variable {S : Finset (FinitePlace L)}

/-- The normalized absolute value used in Section 4.1 at either kind of place. -/
def abv : PlaceIndex σ₀ S → AbsoluteValue L ℝ :=
  Sum.elim (fun v => v.1.1) (fun w => w.1.1)

/-- The weights in the normalized form of Section 4.1. -/
def weight : PlaceIndex σ₀ S → ℝ := Sum.elim (fun _ => 1) (fun w => (w.1.mult : ℝ))

/-- The defects in the local certificates used in the first paragraph of Section 4.3. -/
def defect : PlaceIndex σ₀ S → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The uniform expression for the local matrices of Section 4.1. -/
def logMatrix (v : AbsoluteValue L ℝ) (x y : Fin n → L) : Mat n :=
  fun i j => if i = j then 0 else -Real.log (v (cosL x y i j))

/-- Positivity of the place weights in the first paragraph of Section 4.3. -/
theorem weight_pos (p : PlaceIndex σ₀ S) : 0 < weight p := by
  rcases p with v | w
  · exact zero_lt_one
  · change 0 < (w.1.mult : ℝ)
    exact_mod_cast (InfinitePlace.mult_pos (w := w.1))

/-- Display (14) after removing the real place and enumerating the other places as in Section 4.3. -/
theorem sum_place_log (e : Fin m ≃ PlaceIndex σ₀ S) {a : L} (ha : a ≠ 0)
    (hs : (Function.support fun v : FinitePlace L => Real.log (v a)) ⊆ ↑S) :
    ∑ l, weight (e l) * Real.log (abv (e l) a) = -Real.log |σ₀ a| := by
  rw [e.sum_comp (fun p => weight p * Real.log (abv p a)), Fintype.sum_sum_type]
  change (∑ v : ↥S, 1 * Real.log (v.1 a)) +
    (∑ w : ↥(Finset.univ.erase (distinguishedPlace σ₀)), (w.1.mult : ℝ) * Real.log (w.1 a)) = _
  simp only [one_mul]
  rw [Finset.sum_coe_sort S (fun v => Real.log (v a)),
    Finset.sum_coe_sort _ (fun w : InfinitePlace L => (w.mult : ℝ) * Real.log (w a))]
  exact log_product_formula_on σ₀ ha S hs

omit [NumberField L] in
/-- The local comparison for the quotient used in “The gap” in Section 4.3. -/
private theorem log_abv_div (v : AbsoluteValue L ℝ) {a d : L} (ha : a ≠ 0) (hd : d ≠ 0) :
    Real.log (v (a / d)) = Real.log (v a) - Real.log (v d) := by
  rw [map_div₀, Real.log_div (v.ne_zero_iff.mpr ha) (v.ne_zero_iff.mpr hd)]

/-- The common constants and the local entry bound in the first paragraph and “The gap”
of Section 4.3, using Theorem 4.1 at finite places and Theorem 4.2 at infinite places. -/
theorem local_correction {C : ℝ} (h : BandConfiguration σ₀ x y) (hn : 2 ≤ n)
    (hInfinite : InfinitePlaceCertificates C) (Qv : FinitePlace L → Mat n)
    (hcert : ∀ v, Certificate (finiteW x y v) (Qv v) 0 (1 / 2) (5 / 2) 6)
    (hbound : ∀ v i j, i ≠ j → Qv v i j ≤
      Real.log (v (cosL x y i j)) - Real.log (v (detL x y i j))) (p : PlaceIndex σ₀ S) :
    ∃ Q : Mat n, Certificate (logMatrix (abv p) x y) Q (defect p) (1 / 2)
        (max (5 / 2) C) (max 6 C) ∧
      ∀ i j, i ≠ j → Q i j ≤ Real.log (abv p (cosL x y i j / detL x y i j)) := by
  rcases p with v | w
  · refine ⟨Qv v.1, (hcert v.1).mono (le_max_left ..) (le_max_left ..), ?_⟩
    intro i j hij
    rw [log_abv_div _ (h.cos_ne_zero hij) (h.det_ne_zero hij)]
    exact hbound v.1 i j hij
  · let φ := w.1.embedding
    let z := embeddingZ φ x y
    obtain ⟨Q, hQ, hCQ⟩ := hInfinite n z hn (h.embeddingZ_ne_zero φ) (fun _ _ => h.embeddingZ_distinct φ)
    have hW : logMatrix w.1.1 x y = planarW z := by
      ext i j
      by_cases hij : i = j
      · simp [logMatrix, planarW, hij]
      · rw [h.planarW_embeddingZ φ hij, InfinitePlace.norm_embedding_eq]
        simp [logMatrix, hij, InfinitePlace.coe_apply]
    refine ⟨Q, ?_, ?_⟩
    · change Certificate (logMatrix w.1.1 x y) Q 1 _ _ _
      rw [hW]
      exact hCQ.mono (le_max_right ..) (le_max_right ..)
    · intro i j hij
      rw [hQ i j hij, h.log_embeddingZ_ratio φ hij, log_abv_div _ (h.cos_ne_zero hij) (h.det_ne_zero hij)]
      simp only [φ, InfinitePlace.norm_embedding_eq]
      exact le_rfl

/-- Display (15) entrywise, with the sign of the matrix F in Section 4.1. -/
theorem neg_weighted_cosine (h : BandConfiguration σ₀ x y) (e : Fin m ≃ PlaceIndex σ₀ S)
    {i j : Fin n} (hij : i ≠ j)
    (hs : (Function.support fun v : FinitePlace L => Real.log (v (cosL x y i j))) ⊆ ↑S) :
    -(weightedSum (fun l => weight (e l)) (fun l => logMatrix (abv (e l)) x y) i j) =
      -Real.log (σ₀ (cosL x y i j)) := by
  rw [weightedSum_apply]
  simp only [logMatrix, if_neg hij, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [sum_place_log e (h.cos_ne_zero hij) hs, abs_of_pos (h.cos_pos hij)]

/-- Display (17) in “The gap”. The product formula is applied to the quotient itself
over its entire support, even at places where the correction is zero. -/
theorem correction_gap (h : BandConfiguration σ₀ x y) (e : Fin m ≃ PlaceIndex σ₀ S)
    (Q : Fin m → Mat n) {i j : Fin n} (hij : i ≠ j)
    (hs : (Function.support fun v : FinitePlace L => Real.log (v (cosL x y i j / detL x y i j))) ⊆ ↑S)
    (hQ : ∀ l, Q l i j ≤ Real.log (abv (e l) (cosL x y i j / detL x y i j))) :
    weightedSum (fun l => weight (e l)) Q i j ≤ -((1 / 2 : ℝ) * Real.log 3) := by
  calc
    _ ≤ ∑ l, weight (e l) * Real.log (abv (e l) (cosL x y i j / detL x y i j)) := by
      rw [weightedSum_apply]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hQ l) (weight_pos (e l)).le
    _ = _ := sum_place_log e (div_ne_zero (h.cos_ne_zero hij) (h.det_ne_zero hij)) hs
    _ ≤ _ := by
      rw [map_div₀, abs_div, abs_of_pos (h.cos_pos hij)]
      exact neg_le_neg (h.log_cos_div_abs_det_ge hij)

end

end AngularRank.Assembly
