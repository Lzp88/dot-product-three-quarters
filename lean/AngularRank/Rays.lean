import AngularRank.MainDefs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort

/-! # The twelve sectors and the ray decomposition of Section 2 -/

namespace AngularRank

noncomputable section

open scoped Pointwise

namespace Reduction

abbrev Point := ℝ × ℝ

def dot (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2

theorem mem_dotSet {P : Finset Point} {t : ℝ} :
    t ∈ dotSet P ↔ ∃ p ∈ P, ∃ q ∈ P, dot p q = t := by
  classical
  simp [dotSet, Finset.mem_image, Finset.mem_product, dot, and_assoc]

theorem dotSet_mono {P Q : Finset Point} (h : P ⊆ Q) : dotSet P ⊆ dotSet Q := by
  intro t ht
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_dotSet.mp ht
  exact mem_dotSet.mpr ⟨p, h hp, q, h hq, rfl⟩

/-- Removing the origin in Section 2 can remove only the dot product zero. -/
theorem dotSet_erase_origin {P : Finset Point} (h0 : 0 ∈ P) :
    dotSet P = insert 0 (dotSet (P.erase 0)) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_dotSet.mp ht
    by_cases hp0 : p = 0
    · simp [hp0, dot]
    by_cases hq0 : q = 0
    · simp [hq0, dot]
    exact Finset.mem_insert_of_mem (mem_dotSet.mpr
      ⟨p, Finset.mem_erase.mpr ⟨hp0, hp⟩, q, Finset.mem_erase.mpr ⟨hq0, hq⟩, rfl⟩)
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact mem_dotSet.mpr ⟨0, h0, 0, h0, by simp [dot]⟩
    · exact dotSet_mono (Finset.erase_subset ..) ht

def angle (p : Point) := (Complex.mk p.1 p.2).arg

def radius (p : Point) := ‖Complex.mk p.1 p.2‖

def unitAt (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

theorem polar (p : Point) : radius p • unitAt (angle p) = p :=
  Prod.ext (Complex.norm_mul_cos_arg _) (Complex.norm_mul_sin_arg _)

theorem radius_pos {p : Point} (hp : p ≠ 0) : 0 < radius p := by
  apply norm_pos_iff.mpr
  intro h
  exact hp (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

/-- The half-open sector indexed by the distance clockwise from angle π. -/
private def sector (p : Point) : Fin 12 :=
  ⟨⌊(Real.pi - angle p) / (Real.pi / 6)⌋₊, by
    apply (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (Complex.arg_le_pi _)) (by positivity))).mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    have := Complex.neg_pi_lt_arg (Complex.mk p.1 p.2)
    change -Real.pi < angle p at this
    change Real.pi - angle p < (12 : ℝ) * (Real.pi / 6)
    linarith⟩

private theorem sector_bounds (p : Point) :
    let k : ℝ := (sector p).val
    Real.pi - (k + 1) * (Real.pi / 6) < angle p ∧
      angle p ≤ Real.pi - k * (Real.pi / 6) := by
  dsimp only [sector]
  let z := (Real.pi - angle p) / (Real.pi / 6)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (Complex.arg_le_pi _)) (by positivity)
  have h₁ := (le_div_iff₀ (by positivity : 0 < Real.pi / 6)).mp (Nat.floor_le hz)
  have h₂ := (div_lt_iff₀ (by positivity : 0 < Real.pi / 6)).mp (Nat.lt_floor_add_one z)
  dsimp [z] at h₂
  constructor <;> linarith only [h₁, h₂]

/-- Removal of the origin and the twelve-sector pigeonhole argument of Sections 2 and 7. -/
theorem exists_sector (P : Finset Point) (hP : 2 ≤ P.card) :
    ∃ (Q : Finset Point) (a : ℝ), Q ⊆ P ∧ 0 ∉ Q ∧ Q.Nonempty ∧
      P.card ≤ 24 * Q.card ∧ ∀ p ∈ Q, a ≤ angle p ∧ angle p ≤ a + Real.pi / 6 := by
  classical
  let E := P.erase 0
  let F (k : Fin 12) := E.filter (fun p => sector p = k)
  have hsum : E.card = ∑ k, (F k).card :=
    Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun k => (F k).card)
    Finset.univ_nonempty
  have hE : E.card ≤ 12 * (F k).card := by
    rw [hsum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i hi => hk i hi)
  have hdel : P.card ≤ E.card + 1 := by
    by_cases hz : 0 ∈ P
    · exact (Finset.card_erase_add_one hz).ge
    · simp [E, Finset.erase_eq_of_notMem hz]
  have hsize : P.card ≤ 24 * (F k).card := by omega
  refine ⟨F k, Real.pi - ((k.val : ℝ) + 1) * (Real.pi / 6),
    (Finset.filter_subset ..).trans (Finset.erase_subset ..), ?_,
    Finset.card_pos.mp (by omega), hsize, ?_⟩
  · exact fun h => Finset.notMem_erase _ _ (Finset.mem_filter.mp h).1
  · intro p hp
    have h := sector_bounds p
    rw [(Finset.mem_filter.mp hp).2] at h
    exact ⟨h.1.le, by linarith [h.2]⟩

/-- Ray data of display (5), indexed in decreasing order of occupancy as in Lemma 2.4.
The pin on ray i has radius s i, and A i consists of the radii relative to that pin. -/
structure Rays (P : Finset Point) (d : ℕ) where
  θ : Fin d → ℝ
  s : Fin d → ℝ
  A : Fin d → Finset ℝ
  pos : ∀ i, 0 < s i
  apos : ∀ i a, a ∈ A i → 0 < a
  one : ∀ i, 1 ∈ A i
  mem : ∀ p, p ∈ P ↔ ∃ i, ∃ a ∈ A i, p = (a * s i) • unitAt (θ i)
  total : P.card = ∑ i, (A i).card
  ordered : Antitone (fun i => (A i).card)
  band : BandConfiguration (RingHom.id ℝ) (fun i => Real.cos (θ i)) (fun i => Real.sin (θ i))

private theorem band_of_arc {d : ℕ} {θ : Fin d → ℝ} (hinj : Function.Injective θ)
    {a : ℝ} (ha : ∀ i, a ≤ θ i ∧ θ i ≤ a + Real.pi / 6) :
    BandConfiguration (RingHom.id ℝ) (fun i => Real.cos (θ i)) (fun i => Real.sin (θ i)) := by
  refine ⟨fun i => Real.cos_sq_add_sin_sq _, ?_⟩
  intro i j hij
  have hpos := abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hij))
  have hw : |θ i - θ j| ≤ Real.pi / 6 := by
    apply abs_le.mpr
    constructor <;> linarith [(ha i).1, (ha i).2, (ha j).1, (ha j).2]
  have hπ : Real.pi / 6 ≤ Real.pi := by linarith [Real.pi_pos]
  change _ ≤ Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) ∧
    Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) < 1
  rw [← Real.cos_sub, ← Real.cos_abs, ← Real.cos_pi_div_six]
  exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ hw,
    by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (hw.trans hπ) hpos⟩

/-- Decompose a nonempty sector into rays and choose a pin on every ray (Section 2). -/
theorem exists_rays {P : Finset Point} (hne : P.Nonempty) (hz : 0 ∉ P) {a : ℝ}
    (ha : ∀ p ∈ P, a ≤ angle p ∧ angle p ≤ a + Real.pi / 6) :
    ∃ d, 0 < d ∧ Nonempty (Rays P d) := by
  classical
  let U := P.image angle
  let F (u : ℝ) := P.filter (fun p => angle p = u)
  have hneF (u : U) : (F u).Nonempty := by
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp u.property
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, he⟩⟩
  choose pin hpin using hneF
  let e₀ := (Fintype.equivFin U).symm
  let perm := Tuple.sort (fun i => OrderDual.toDual (F (e₀ i)).card)
  let e := perm.trans e₀
  let θ (i : Fin (Fintype.card U)) : ℝ := e i
  let s (i : Fin (Fintype.card U)) := radius (pin (e i))
  let A (i : Fin (Fintype.card U)) := (F (θ i)).image (fun p => radius p / s i)
  have hs i : 0 < s i := radius_pos (fun he =>
    hz (he ▸ (Finset.mem_filter.mp (hpin (e i))).1))
  have hc i : (A i).card = (F (θ i)).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have hr : radius p = radius q := (div_left_inj' (hs i).ne').mp he
    rw [← polar p, ← polar q, hr, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2]
  have hθ i : θ i ∈ U := (e i).property
  have htot : P.card = ∑ i, (A i).card := by
    simp_rw [hc]
    have hf : P.card = ∑ u ∈ U, (F u).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem angle hp)
    rw [hf, ← Finset.sum_attach]
    exact (e.sum_comp (fun u => (F u).card)).symm
  refine ⟨_, ?_, ⟨θ, s, A, hs, ?_, ?_, ?_, htot, ?_, ?_⟩⟩
  · simpa [U] using Finset.card_pos.mpr (hne.image angle)
  · intro i b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact div_pos (radius_pos (fun he => hz (he ▸ (Finset.mem_filter.mp hp).1))) (hs i)
  · intro i
    exact Finset.mem_image.mpr ⟨pin (e i), hpin _, div_self (hs i).ne'⟩
  · intro p
    constructor
    · intro hp
      let u : U := ⟨angle p, Finset.mem_image_of_mem _ hp⟩
      let i := e.symm u
      have hi : θ i = angle p := congrArg Subtype.val (e.apply_symm_apply u)
      refine ⟨i, radius p / s i, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hi.symm⟩), ?_⟩
      rw [div_mul_cancel₀ _ (hs i).ne', hi, polar]
    · rintro ⟨i, b, hb, rfl⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      rw [div_mul_cancel₀ _ (hs i).ne', ← (Finset.mem_filter.mp hq).2, polar]
      exact (Finset.mem_filter.mp hq).1
  · intro i j hij
    change (A j).card ≤ (A i).card
    rw [hc, hc]
    exact Tuple.monotone_sort (fun i => OrderDual.toDual (F (e₀ i)).card) hij
  · apply band_of_arc (fun _ _ h => e.injective (Subtype.ext h))
    intro i
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (hθ i)
    exact he ▸ ha p hp

namespace Rays

variable {P : Finset Point} {d : ℕ} (R : Rays P d)

def pin (i : Fin d) : Point := R.s i • unitAt (R.θ i)

def g (i j : Fin d) := dot (R.pin i) (R.pin j)

theorem pin_mem (i : Fin d) : R.pin i ∈ P :=
  (R.mem _).mpr ⟨i, 1, R.one i, by simp [pin]⟩

theorem dot_scaled (i j : Fin d) (a b : ℝ) :
    dot ((a * R.s i) • unitAt (R.θ i)) ((b * R.s j) • unitAt (R.θ j)) = R.g i j * a * b := by
  dsimp [dot, g, pin, unitAt]
  ring

/-- Display (5). The palette is the union of the products gᵢⱼ Aᵢ Aⱼ. -/
theorem products {t : ℝ} :
    t ∈ dotSet P ↔ ∃ i j, ∃ a ∈ R.A i, ∃ b ∈ R.A j, t = R.g i j * a * b := by
  constructor
  · intro ht
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_dotSet.mp ht
    obtain ⟨i, a, ha, rfl⟩ := (R.mem _).mp hp
    obtain ⟨j, b, hb, rfl⟩ := (R.mem _).mp hq
    exact ⟨i, j, a, ha, b, hb, R.dot_scaled ..⟩
  · rintro ⟨i, j, a, ha, b, hb, rfl⟩
    exact mem_dotSet.mpr ⟨_, (R.mem _).mpr ⟨i, a, ha, rfl⟩,
      _, (R.mem _).mpr ⟨j, b, hb, rfl⟩, R.dot_scaled ..⟩

theorem g_eq (i j : Fin d) : R.g i j = R.s i * R.s j *
    cosL (fun k => Real.cos (R.θ k)) (fun k => Real.sin (R.θ k)) i j := by
  dsimp [g, dot, pin, unitAt, cosL]
  ring

theorem g_self (i : Fin d) : R.g i i = R.s i ^ 2 := by
  rw [R.g_eq]
  simp only [cosL, ← sq, Real.cos_sq_add_sin_sq, mul_one]

theorem g_pos (i j : Fin d) : 0 < R.g i j := by
  by_cases h : i = j
  · subst j
    rw [R.g_self]
    positivity [R.pos i]
  · rw [R.g_eq]
    exact mul_pos (mul_pos (R.pos _) (R.pos _)) (lt_of_lt_of_le (by positivity : 0 < Real.sqrt 3 / 2)
      (R.band.band i j h).1)

theorem occupancy_le (i : Fin d) : (R.A i).card ≤ (dotSet P).card := by
  apply Finset.card_le_card_of_injOn (fun a => R.g i i * a)
  · intro a ha
    exact (R.products).mpr ⟨i, i, a, ha, 1, R.one i, (mul_one _).symm⟩
  · intro a _ b _ hab
    exact mul_left_cancel₀ (R.g_pos i i).ne' hab

end Rays
end Reduction
end
end AngularRank
