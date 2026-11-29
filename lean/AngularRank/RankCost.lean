import AngularRank.WeakFreiman

/-! # The two coset counts of Lemma 2.3 -/

namespace AngularRank.Reduction

noncomputable section

open scoped Pointwise
open Classical

private abbrev groupOf (X : Finset ℝ) := AddSubgroup.closure (X : Set ℝ)
private abbrev rankOf (X : Finset ℝ) := Module.finrank ℚ (Submodule.span ℚ (X : Set ℝ))

/-- Adjoin one representative from each new coset. The blocks in the new
cosets are disjoint from the block already counted in the identity coset. -/
private theorem count_cosets (X G B T : Finset ℝ) (h : ℕ)
    (hBT : B ⊆ T) (hBX : ∀ b ∈ B, b ∈ groupOf X)
    (blocks : ∀ g ∈ G, ∃ F : Finset ℝ, F ⊆ T ∧ h ≤ F.card ∧ ∀ z ∈ F, z - g ∈ groupOf X) :
    ∃ (Y : Finset ℝ) (k : ℕ), groupOf X ≤ groupOf Y ∧
      (∀ g ∈ G, g ∈ groupOf Y) ∧ rankOf Y ≤ rankOf X + k ∧ B.card + k * h ≤ T.card := by
  classical
  let Γ := groupOf X
  let π := QuotientAddGroup.mk' Γ
  let Q := (G.image π).erase 0
  have hex (q : ℝ ⧸ Γ) (hq : q ∈ Q) : ∃ g ∈ G, π g = q :=
    Finset.mem_image.mp (Finset.mem_erase.mp hq).2
  let rep (q : ℝ ⧸ Γ) := if hq : q ∈ Q then (hex q hq).choose else 0
  have hrep q (hq : q ∈ Q) : rep q ∈ G ∧ π (rep q) = q := by
    simpa [rep, hq] using (hex q hq).choose_spec
  let Z := Q.image rep
  let Y := X ∪ Z
  have hXY : groupOf X ≤ groupOf Y := AddSubgroup.closure_mono (Finset.subset_union_left)
  refine ⟨Y, Q.card, hXY, ?_, ?_, ?_⟩
  · intro g hg
    by_cases h0 : π g = 0
    · exact hXY ((QuotientAddGroup.eq_zero_iff ..).mp h0)
    · have hq : π g ∈ Q := Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ hg⟩
      have hz : rep (π g) ∈ groupOf Y := AddSubgroup.subset_closure
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
      have he : π (g - rep (π g)) = 0 := by rw [map_sub, (hrep _ hq).2, sub_self]
      have hdiff := hXY ((QuotientAddGroup.eq_zero_iff ..).mp he)
      simpa using (groupOf Y).add_mem hdiff hz
  · let U := Submodule.span ℚ (X : Set ℝ)
    let V := Submodule.span ℚ (Z : Set ℝ)
    let _ : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ X.finite_toSet
    let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ Z.finite_toSet
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hZ : Module.finrank ℚ V ≤ Q.card :=
      (finrank_span_finset_le_card (R := ℚ) Z).trans Finset.card_image_le
    change Module.finrank ℚ (Submodule.span ℚ ((X ∪ Z : Finset ℝ) : Set ℝ)) ≤ _
    rw [Finset.coe_union, Submodule.span_union]
    change Module.finrank ℚ (U ⊔ V : Submodule ℚ ℝ) ≤ Module.finrank ℚ U + Q.card
    omega
  · let fiber (q : ℝ ⧸ Γ) := T.filter (fun z => π z = q)
    have h0 : B.card ≤ (fiber 0).card := by
      apply Finset.card_le_card
      intro z hz
      exact Finset.mem_filter.mpr ⟨hBT hz, (QuotientAddGroup.eq_zero_iff ..).mpr (hBX z hz)⟩
    have hq q (hq : q ∈ Q) : h ≤ (fiber q).card := by
      obtain ⟨F, hF, hsize, hgroup⟩ := blocks (rep q) (hrep q hq).1
      apply hsize.trans (Finset.card_le_card _)
      intro z hz
      have hd : π (z - rep q) = 0 := (QuotientAddGroup.eq_zero_iff ..).mpr (hgroup z hz)
      rw [map_sub, sub_eq_zero, (hrep _ hq).2] at hd
      exact Finset.mem_filter.mpr ⟨hF hz, hd⟩
    have hs : Q.card * h ≤ ∑ q ∈ Q, (fiber q).card := by
      simpa using Finset.sum_le_sum hq
    have hle : ∑ q ∈ insert 0 Q, (fiber q).card ≤ T.card :=
      (Finset.sum_card_fiberwise_eq_card_filter T (insert 0 Q) π).le.trans
        (Finset.card_filter_le ..)
    rw [Finset.sum_insert (show (0 : ℝ ⧸ Γ) ∉ Q from Finset.notMem_erase _ _)] at hle
    omega

private theorem translate_card (a : ℝ) (F : Finset ℝ) :
    (F.image (fun z => a + z)).card = F.card :=
  Finset.card_image_of_injective _ (add_right_injective a)

/-- The normalized additive coset argument of Lemma 2.3. The rows B contain
zero, the entry wₒₒ is zero, and all translates wᵢⱼ + Bᵢ + Bⱼ lie in T. -/
private theorem rank_cost_add (hFreiman : FreimanLemma) {d h : ℕ} (o : Fin d)
    (w : Fin d → Fin d → ℝ) (B : Fin d → Finset ℝ) (T : Finset ℝ)
    (hw : w o o = 0) (h0 : ∀ i, 0 ∈ B i) (hc : ∀ i, (B i).card = h)
    (hT : ∀ i j a, a ∈ B i → ∀ b ∈ B j, w i j + a + b ∈ T) :
    ∃ Y : Finset ℝ, (∀ i j, w i j ∈ Submodule.span ℚ (Y : Set ℝ)) ∧
      ((rankOf Y : ℝ) + 2) * h ≤ 2 * T.card := by
  classical
  let H := B o
  let V := Finset.univ.biUnion (fun i => (B i).image (fun b => w o i + b))
  let HV := H + V
  have memV i {b : ℝ} (hb : b ∈ B i) : w o i + b ∈ V :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hb⟩
  have hHV : HV ⊆ T := by
    intro z hz
    obtain ⟨a, ha, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
    simpa [add_comm, add_assoc, add_left_comm] using hT o i a ha b hb
  have hh : H + H ⊆ HV := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    exact Finset.add_mem_add ha (by simpa [hw] using memV o hb)
  have hH {a : ℝ} (ha : a ∈ H) : a ∈ groupOf H := AddSubgroup.subset_closure ha
  obtain ⟨Y₁, k₁, hHY, hVY, hr₁, hn₁⟩ := count_cosets H V (H+H) HV h hh (by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    exact (groupOf H).add_mem (hH ha) (hH hb)) (by
      intro v hv
      refine ⟨H.image (fun a => v+a), ?_, (translate_card v H ▸ (hc o).ge), ?_⟩
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        simpa [add_comm] using Finset.add_mem_add ha hv
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        simpa using hH ha)
  have hBY i {b : ℝ} (hb : b ∈ B i) : b ∈ groupOf Y₁ := by
    have hg : w o i ∈ groupOf Y₁ := hVY _ (by simpa using memV i (h0 i))
    simpa using (groupOf Y₁).sub_mem (hVY _ (memV i hb)) hg
  let G := Finset.univ.image (fun ij : Fin d × Fin d => w ij.1 ij.2)
  obtain ⟨Y₂, k₂, _, hGY, hr₂, hn₂⟩ := count_cosets Y₁ G HV T h hHV (by
    intro z hz
    obtain ⟨a, ha, v, hv, rfl⟩ := Finset.mem_add.mp hz
    exact (groupOf Y₁).add_mem (hHY (hH ha)) (hVY _ hv)) (by
      intro g hg
      obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hg
      refine ⟨(B i).image (fun a => w i j + a), ?_, (by rw [translate_card, hc]), ?_⟩
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        simpa using hT i j a ha 0 (h0 j)
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        simpa using hBY i ha)
  refine ⟨Y₂, ?_, ?_⟩
  · have hle : groupOf Y₂ ≤ (Submodule.span ℚ (Y₂ : Set ℝ)).toAddSubgroup :=
      (AddSubgroup.closure_le _).mpr (fun _ hy => Submodule.subset_span hy)
    exact fun i j => hle (hGY _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩))
  · have hF := weak_freiman_add hFreiman H (h0 o)
    rw [show H.card = h from hc o] at hF
    have hdim : (rankOf Y₂ : ℝ) ≤ rankOf H + (k₁ : ℝ) + k₂ := by
      exact_mod_cast (show rankOf Y₂ ≤ rankOf H + k₁ + k₂ by omega)
    have hcount : ((H+H).card : ℝ) + k₁ * (h : ℝ) + k₂ * (h : ℝ) ≤ T.card := by
      exact_mod_cast (show (H+H).card + k₁*h + k₂*h ≤ T.card by omega)
    nlinarith only [hF, hcount, mul_le_mul_of_nonneg_right hdim (Nat.cast_nonneg h),
      mul_nonneg (Nat.cast_nonneg k₁ : 0 ≤ (k₁ : ℝ)) (Nat.cast_nonneg h : 0 ≤ (h : ℝ)),
      mul_nonneg (Nat.cast_nonneg k₂ : 0 ≤ (k₂ : ℝ)) (Nat.cast_nonneg h : 0 ≤ (h : ℝ))]

/-- Lemma 2.3 (dot products pay for rank). A palette containing every
gᵢⱼ Aᵢ Aⱼ bounds the rank of the normalized entries, with the denominator cleared. -/
theorem dot_products_pay_for_rank (hFreiman : FreimanLemma) {d h : ℕ}
    (hd : 0 < d) (hh : 0 < h) (g : Fin d → Fin d → ℝ) (hg : ∀ i j, 0 < g i j)
    (A : Fin d → Finset ℝ) (hA : ∀ i a, a ∈ A i → 0 < a) (hc : ∀ i, (A i).card = h)
    (T : Finset ℝ) (hT : ∀ i j a, a ∈ A i → ∀ b ∈ A j, g i j * a * b ∈ T) :
    ((mulRank (Set.range (fun ij : Fin d × Fin d =>
      g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2))) : ℝ) + 2) * h ≤ 2 * T.card := by
  classical
  let o : Fin d := ⟨0, hd⟩
  have hn i : (A i).Nonempty := Finset.card_pos.mp (hc i ▸ hh)
  choose a ha using hn
  let u i := Real.log (a i)
  let v i j := Real.log (g i j) + u i + u j
  let w i j := v i j - v o o
  let B i := (A i).image (fun x => Real.log x - u i)
  let T' := T.image (fun x => Real.log x - v o o)
  have hzero i : 0 ∈ B i := Finset.mem_image.mpr ⟨a i, ha i, sub_self _⟩
  have hcard i : (B i).card = h := by
    rw [← hc i]
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact Real.log_injOn_pos (hA i x hx) (hA i y hy) (sub_left_inj.mp he)
  obtain ⟨Y, hY, hbound⟩ := rank_cost_add hFreiman o w B T' (sub_self _) hzero hcard (by
    intro i j x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨_, hT i j p hp q hq, ?_⟩
    rw [Real.log_mul (mul_pos (hg i j) (hA i p hp)).ne' (hA j q hq).ne',
      Real.log_mul (hg i j).ne' (hA i p hp).ne']
    dsimp [w, v]
    ring)
  let V := Submodule.span ℚ (Y : Set ℝ)
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ Y.finite_toSet
  let c (ij : Fin d × Fin d) := g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2)
  have hle : Submodule.span ℚ (Real.log '' Set.range c) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨⟨i,j⟩, rfl⟩, rfl⟩
    have he : Real.log (c (i,j)) = w i j - (1/2 : ℚ) • w i i - (1/2 : ℚ) • w j j := by
      dsimp [c, w, v]
      rw [Real.log_div (hg i j).ne' (Real.sqrt_pos.mpr (mul_pos (hg i i) (hg j j))).ne',
        Real.log_sqrt (mul_nonneg (hg i i).le (hg j j).le), Real.log_mul (hg i i).ne' (hg j j).ne']
      simp [Rat.smul_def]
      ring
    rw [he]
    exact V.sub_mem (V.sub_mem (hY _ _) (V.smul_mem _ (hY _ _))) (V.smul_mem _ (hY _ _))
  have hr : (mulRank (Set.range c) : ℝ) ≤ rankOf Y := by exact_mod_cast Submodule.finrank_mono hle
  have ht : (T'.card : ℝ) ≤ T.card := by exact_mod_cast (Finset.card_image_le : T'.card ≤ T.card)
  change ((mulRank (Set.range c) : ℝ) + 2) * h ≤ _
  linarith only [mul_le_mul_of_nonneg_right (add_le_add_right hr 2) (Nat.cast_nonneg h : 0 ≤ (h : ℝ)),
    hbound, ht]

end
end AngularRank.Reduction
