import AngularRank.EquallySpaced.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Equally spaced directions: a rank bound from private entries

A real matrix whose column sums are very negative has large rank if the
negative mass of each column sits in entries that are private to the column.
-/

namespace AngularRank
namespace EquallySpaced

/-- If the only vector supported on a set `S` of columns which is killed by the
matrix `B` is the zero vector, then the rank of `B` is at least `|S|`. -/
theorem card_le_rank_of_forall_eq_zero {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (B : Matrix R C ℝ) (S : Finset C)
    (h : ∀ x : C → ℝ, (∀ q, q ∉ S → x q = 0) → (∀ i, ∑ q, B i q * x q = 0) → ∀ q, x q = 0) :
    S.card ≤ B.rank := by
  have hinj : Function.Injective (B.submatrix id (Subtype.val : S → C)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hx0 : ∀ q, q ∉ S → (if hq : q ∈ S then g ⟨q, hq⟩ else 0) = 0 := fun q hq => dif_neg hq
    have hxg : ∀ p : S, (if hq : (p : C) ∈ S then g ⟨p, hq⟩ else 0) = g p := fun p => by
      rw [dif_pos p.2]
    have hrow : ∀ i, ∑ q, B i q * (if hq : q ∈ S then g ⟨q, hq⟩ else 0) = 0 := by
      intro i
      have h1 : ∑ q, B i q * (if hq : q ∈ S then g ⟨q, hq⟩ else 0)
          = ∑ q ∈ S, B i q * (if hq : q ∈ S then g ⟨q, hq⟩ else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hq
        rw [hx0 q hq, mul_zero]
      rw [h1, ← Finset.sum_coe_sort]
      have h2 := congrFun hg i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id,
        Pi.zero_apply] at h2
      exact (Finset.sum_congr rfl fun p _ => by rw [hxg p]).trans h2
    have h3 := h _ hx0 hrow
    ext p
    rw [← hxg p]
    exact h3 p
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = Module.finrank ℝ (S → ℝ) := (Module.finrank_fintype_fun_eq_card ℝ).symm
    _ = Module.finrank ℝ
          (LinearMap.range (B.submatrix id (Subtype.val : S → C)).mulVecLin) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ = (B.submatrix id (Subtype.val : S → C)).rank := rfl
    _ ≤ B.rank := Matrix.rank_submatrix_le B id _

/-- Among `n = |J|` columns with pairwise disjoint sets `X p` inside a set of
size `d`, at least half have `|X p| · n ≤ 2 d`. -/
theorem card_le_two_mul_card_filter {A C : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    (J : Finset C) (X : C → Finset A)
    (hdisj : ∀ p ∈ J, ∀ q ∈ J, p ≠ q → Disjoint (X p) (X q)) :
    J.card ≤ 2 * (J.filter fun p => (X p).card * J.card ≤ 2 * Fintype.card A).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := J)
    (fun p => (X p).card * J.card ≤ 2 * Fintype.card A)
  have hsumJ : ∑ p ∈ J, (X p).card ≤ Fintype.card A := by
    rw [← Finset.card_biUnion (fun p hp q hq hpq => hdisj p hp q hq hpq)]
    exact Finset.card_le_univ _
  have hsub : ∑ p ∈ J.filter (fun p => ¬ (X p).card * J.card ≤ 2 * Fintype.card A), (X p).card
      ≤ ∑ p ∈ J, (X p).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbig : (J.filter fun p => ¬ (X p).card * J.card ≤ 2 * Fintype.card A).card
        * (2 * Fintype.card A + 1)
      ≤ (∑ p ∈ J.filter (fun p => ¬ (X p).card * J.card ≤ 2 * Fintype.card A), (X p).card)
        * J.card := by
    rw [Finset.sum_mul, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega
  have hmul : (∑ p ∈ J.filter (fun p => ¬ (X p).card * J.card ≤ 2 * Fintype.card A), (X p).card)
      * J.card ≤ Fintype.card A * J.card :=
    Nat.mul_le_mul_right _ (hsub.trans hsumJ)
  have hkey : 2 * (J.filter fun p => ¬ (X p).card * J.card ≤ 2 * Fintype.card A).card
      ≤ J.card := by
    by_contra hcon
    have h1 : J.card + 1
        ≤ 2 * (J.filter fun p => ¬ (X p).card * J.card ≤ 2 * Fintype.card A).card := by omega
    have h2 := Nat.mul_le_mul_left (Fintype.card A) h1
    nlinarith
  omega

/-- A column with sum at most `-M`, where `M ≥ 5 d E`, whose set `X` of entries
below `-E` satisfies `|X| · n ≤ 2 d`, has an entry which is at most `-2 n E`. -/
theorem exists_entry_le {A C : Type} [Fintype A] [DecidableEq A] (Ha : Matrix A C ℝ) (E M : ℝ)
    (hE : 0 < E) (hM0 : 0 < M) (hM : 5 * (Fintype.card A : ℝ) * E ≤ M) (p : C) (n : ℕ)
    (hsum : ∑ a, Ha a p ≤ -M)
    (hn : (Finset.univ.filter fun a => Ha a p < -E).card * n ≤ 2 * Fintype.card A) :
    ∃ a, Ha a p ≤ -2 * n * E := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => Ha a p < -E)
    (fun a => Ha a p)
  have hrest : -((Fintype.card A : ℝ) * E)
      ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ Ha a p < -E), Ha a p := by
    have h1 : (Finset.univ.filter fun a => ¬ Ha a p < -E).card • (-E)
        ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ Ha a p < -E), Ha a p := by
      apply Finset.card_nsmul_le_sum
      intro a ha
      exact not_lt.mp (Finset.mem_filter.mp ha).2
    have h2 : ((Finset.univ.filter fun a => ¬ Ha a p < -E).card : ℝ) ≤ Fintype.card A := by
      exact_mod_cast Finset.card_le_univ _
    rw [nsmul_eq_mul] at h1
    nlinarith
  have hX : ∑ a ∈ Finset.univ.filter (fun a => Ha a p < -E), Ha a p
      ≤ -(4 * (Fintype.card A : ℝ) * E) := by linarith
  have hne : (Finset.univ.filter fun a => Ha a p < -E).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.sum_empty] at hsplit
    linarith
  obtain ⟨a0, -, hmin⟩ := Finset.exists_min_image _ (fun a => Ha a p) hne
  refine ⟨a0, ?_⟩
  have h1 : (Finset.univ.filter fun a => Ha a p < -E).card • Ha a0 p
      ≤ ∑ a ∈ Finset.univ.filter (fun a => Ha a p < -E), Ha a p :=
    Finset.card_nsmul_le_sum _ _ _ hmin
  rw [nsmul_eq_mul] at h1
  have hk : (0 : ℝ) < (Finset.univ.filter fun a => Ha a p < -E).card := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hn' : ((Finset.univ.filter fun a => Ha a p < -E).card : ℝ) * n
      ≤ 2 * Fintype.card A := by exact_mod_cast hn
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon hk, mul_le_mul_of_nonneg_right hn' hE.le]

set_option linter.unusedVariables false in
/-- Rows of two kinds. In a row of the first kind all entries are at most `E`
and at most one is below `-E`. In a row of the second kind all entries are
nonpositive and at most one is nonzero. If every column sum is at most `-M`
with `M ≥ 5 |A| E`, the rank is at least half the number of columns. (The
proof does not use that the entries of the second kind are nonpositive.) -/
theorem rank_fromRows_ge_half {A F C : Type} [Fintype A] [Fintype F] [Fintype C]
    (Ha : Matrix A C ℝ) (Hf : Matrix F C ℝ) (E M : ℝ) (hE : 0 < E) (hM0 : 0 < M)
    (hM : 5 * (Fintype.card A : ℝ) * E ≤ M)
    (ha_le : ∀ a p, Ha a p ≤ E)
    (ha_exc : ∀ a p q, Ha a p < -E → Ha a q < -E → p = q)
    (hf_le : ∀ f p, Hf f p ≤ 0)
    (hf_exc : ∀ f p q, Hf f p ≠ 0 → Hf f q ≠ 0 → p = q)
    (hsum : ∀ p, ∑ a, Ha a p + ∑ f, Hf f p ≤ -M) :
    (Fintype.card C : ℝ) / 2 ≤ ((Matrix.fromRows Ha Hf).rank : ℝ) := by
  classical
  -- the columns meeting the second block, the other columns, and the good ones among them
  obtain ⟨Cf, hCf⟩ : ∃ Cf : Finset C, Cf = Finset.univ.filter fun p => ∃ f, Hf f p ≠ 0 :=
    ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset C, J = Finset.univ.filter fun p => ¬ ∃ f, Hf f p ≠ 0 :=
    ⟨_, rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : Finset C, J' = J.filter fun p =>
      (Finset.univ.filter fun a => Ha a p < -E).card * J.card ≤ 2 * Fintype.card A := ⟨_, rfl⟩
  have memCf : ∀ p, p ∈ Cf ↔ ∃ f, Hf f p ≠ 0 := fun p => by rw [hCf]; simp
  have memJ : ∀ p, p ∈ J ↔ ∀ f, Hf f p = 0 := fun p => by rw [hJ]; simp
  have memJ' : ∀ p, p ∈ J' ↔ p ∈ J ∧
      (Finset.univ.filter fun a => Ha a p < -E).card * J.card ≤ 2 * Fintype.card A :=
    fun p => by rw [hJ', Finset.mem_filter]
  have hJJ' : J.card ≤ 2 * J'.card := by
    rw [hJ']
    apply card_le_two_mul_card_filter J (fun p => Finset.univ.filter fun a => Ha a p < -E)
    intro p _ q _ hpq
    rw [Finset.disjoint_left]
    intro a hap haq
    exact hpq (ha_exc a p q (Finset.mem_filter.mp hap).2 (Finset.mem_filter.mp haq).2)
  have hCJ : Cf.card + J.card = Fintype.card C := by
    rw [hCf, hJ, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hS : (Cf ∪ J').card = Cf.card + J'.card := by
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨f, hf⟩ := (memCf p).mp hp
    exact hf ((memJ p).mp ((memJ' p).mp hp').1 f)
  have hpiv : ∀ p ∈ J', ∃ a, Ha a p ≤ -2 * J.card * E := by
    intro p hp
    have hf0 : ∀ f, Hf f p = 0 := (memJ p).mp ((memJ' p).mp hp).1
    have hs : ∑ a, Ha a p ≤ -M := by
      have h1 := hsum p
      simp only [hf0, Finset.sum_const_zero, add_zero] at h1
      exact h1
    exact exists_entry_le Ha E M hE hM0 hM p J.card hs ((memJ' p).mp hp).2
  have hrank : (Cf ∪ J').card ≤ (Matrix.fromRows Ha Hf).rank := by
    apply card_le_rank_of_forall_eq_zero
    intro x hx0 hrow
    -- the rows of the second block kill the coefficients on `Cf`
    have hxCf : ∀ p ∈ Cf, x p = 0 := by
      intro p hp
      obtain ⟨f, hf⟩ := (memCf p).mp hp
      have h1 := hrow (Sum.inr f)
      simp only [Matrix.fromRows_apply_inr] at h1
      rw [Finset.sum_eq_single p] at h1
      · exact (mul_eq_zero.mp h1).resolve_left hf
      · intro q _ hqp
        have hq0 : Hf f q = 0 := by
          by_contra hq
          exact hqp (hf_exc f q p hq hf)
        rw [hq0, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ p) h
    have hxJ' : ∀ q, q ∉ J' → x q = 0 := by
      intro q hq
      by_cases hqC : q ∈ Cf
      · exact hxCf q hqC
      · exact hx0 q (by simp [hqC, hq])
    -- diagonal dominance on the good columns
    by_contra hne
    obtain ⟨q0, hq0⟩ := not_forall.mp hne
    obtain ⟨p, -, hpmax⟩ := Finset.exists_max_image Finset.univ (fun q => |x q|)
      ⟨q0, Finset.mem_univ q0⟩
    have hxp : 0 < |x p| := lt_of_lt_of_le (abs_pos.mpr hq0) (hpmax q0 (Finset.mem_univ q0))
    have hpJ' : p ∈ J' := by
      by_contra h
      rw [hxJ' p h, abs_zero] at hxp
      exact lt_irrefl _ hxp
    obtain ⟨a, ha⟩ := hpiv p hpJ'
    have hJpos : (1 : ℝ) ≤ J.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨p, ((memJ' p).mp hpJ').1⟩
    have hap : Ha a p < -E := by nlinarith
    have hoff : ∀ q, q ≠ p → |Ha a q| ≤ E := by
      intro q hq
      rw [abs_le]
      refine ⟨?_, ha_le a q⟩
      by_contra h
      rw [not_le] at h
      exact hq (ha_exc a q p h hap)
    have h1 := hrow (Sum.inl a)
    simp only [Matrix.fromRows_apply_inl] at h1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)] at h1
    have h2 : |Ha a p * x p| = |∑ q ∈ Finset.univ.erase p, Ha a q * x q| := by
      rw [eq_neg_of_add_eq_zero_left h1, abs_neg]
    have h3 : |∑ q ∈ Finset.univ.erase p, Ha a q * x q| ≤ ∑ q ∈ J'.erase p, E * |x p| := by
      calc |∑ q ∈ Finset.univ.erase p, Ha a q * x q|
          ≤ ∑ q ∈ Finset.univ.erase p, |Ha a q * x q| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ q ∈ J'.erase p, |Ha a q * x q| := by
            symm
            apply Finset.sum_subset (Finset.erase_subset_erase p (Finset.subset_univ J'))
            intro q hq hq'
            have hqJ' : q ∉ J' := fun h =>
              hq' (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, h⟩)
            rw [hxJ' q hqJ', mul_zero, abs_zero]
        _ ≤ ∑ q ∈ J'.erase p, E * |x p| := by
            apply Finset.sum_le_sum
            intro q hq
            rw [abs_mul]
            exact mul_le_mul (hoff q (Finset.mem_erase.mp hq).1) (hpmax q (Finset.mem_univ q))
              (abs_nonneg _) hE.le
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : ((J'.erase p).card : ℝ) + 1 ≤ J.card := by
      have h5 := Finset.card_erase_lt_of_mem hpJ'
      have h6 : J'.card ≤ J.card := by
        rw [hJ']
        exact Finset.card_filter_le _ _
      have h7 : (J'.erase p).card + 1 ≤ J.card := by omega
      exact_mod_cast h7
    have h8 : |Ha a p * x p| = -Ha a p * |x p| := by
      rw [abs_mul, abs_of_neg (by linarith)]
    have hEt : 0 < E * |x p| := mul_pos hE hxp
    have h9 := mul_le_mul_of_nonneg_right ha hxp.le
    have h10 := mul_le_mul_of_nonneg_right h4 hEt.le
    have h11 : (0 : ℝ) ≤ (J.card : ℝ) * (E * |x p|) := by positivity
    rw [h2] at h8
    rw [h8] at h3
    nlinarith
  have e1 : (Fintype.card C : ℝ) = Cf.card + J.card := by exact_mod_cast hCJ.symm
  have e2 : (J.card : ℝ) ≤ 2 * J'.card := by exact_mod_cast hJJ'
  have e3 : (Cf.card : ℝ) + J'.card ≤ (Matrix.fromRows Ha Hf).rank := by
    rw [hS] at hrank
    exact_mod_cast hrank
  have e4 : (0 : ℝ) ≤ Cf.card := Nat.cast_nonneg _
  linarith

end EquallySpaced
end AngularRank
